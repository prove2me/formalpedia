-- Prove2me | solution 1 for ConicBlackwell.Supplement.theorem_3_6
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:57:02.446558+00:00
-- url     : https://prove2.me/submissions/aca6d5a3-f8e7-4c1f-8889-6c49193cdded

import Mathlib
import Definitions.hex_3b.hex_55.Def_ApproachRegret_ToOLO_AlgorithmOne
import Definitions.hex_cd.hex_92.Def_PerspEpi_projC
import Definitions.hex_fb.hex_fa.Def_ConicBlackwell_cbaPlusU
import Definitions.hex_e7.hex_ef.Def_ConicBlackwell_cbaPlusX
import Definitions.hex_0d.hex_0b.Def_ConicBlackwell_Supplement_cbaU
import Definitions.hex_5e.hex_67.Def_ConicBlackwell_Supplement_cbaX
open scoped RealInnerProductSpace
open ApproachRegret.ToOLO

open ConicBlackwell
open ConicBlackwell.Supplement

/-- **Theorem 3.6**, Grand-Clément & Kroer, arXiv:2202.12277v1, p.11 (proof in Appendix D,
pp.25–26).  Assume that `(x, y) ↦ F(x, y)` is linear in `x`.  In the repeated game framework with
alternation (p.11), with `f_t = ∂_xF(x_t, y_t)` the gradient of `F(·, y_t)`:
1. if the first player runs CBA+ with weights `(ω_t)` on the payoffs, then for `t ≥ 1`
   `F(x_{t+1}, y_t) − F(x_t, y_t) ≤ −κ/(ω_t ‖u^x_t‖_∞) · ‖u^x_t − u^x_{t−1}‖₂²`;
2. if the first player runs CBA with weights `(ω_t)` on the payoffs, then for `t ≥ 1`
   `F(x_{t+1}, y_t) − F(x_t, y_t) ≤ −κ/(ω_t ‖π_C(u^x_t)‖_∞) · ‖π_C(u^x_t) − π_C(u^x_{t−1})‖₂²`.

Formalization Note: in the alternating framework `x_t = CHOOSEDECISION(u^x_{t−1})` for every
`t ≥ 1` with `u^x_0 = 0`, so `x₁ = CHOOSEDECISION(0) = x₀`: the first player's CBA+ run is the
published `cbaPlusX X x₀ x₀ ω f` / `cbaPlusU X x₀ x₀ ω f` and its CBA run is
`cbaX X x₀ x₀ ω f` / `cbaU X x₀ x₀ ω f`.  The second player's decisions are an arbitrary sequence
`y_t ∈ Y` (any algorithm; CBA/CBA+ runs are special cases), and nothing else about `Y` or about
`F(x, ·)` is used.  "Linear in `x`" is `IsLinearMap ℝ (F · y)` for `y ∈ Y`; `f_t` is its gradient
on `X`: `F(x, y_t) = ⟨f_t, x⟩` for `x ∈ X`.  `‖u‖_∞ = max_i |u_i|` is written out
(`Finset.univ.sup'`), since `‖·‖` on `E (n+1)` is Euclidean.  When `‖·‖_∞ = 0` the right side is
`0`, the paper's convention `0/0 = 0` (p.26), which is Lean's `a/0 = 0`.  Weights are positive. -/
theorem solution {n m : ℕ} (X : Set (E n)) (hXne : X.Nonempty) (hXc : IsCompact X)
    (hXcv : Convex ℝ X) (x₀ : E n) (hx₀ : x₀ ∈ X)
    (Y : Set (E m)) (F : E n → E m → ℝ)
    (hlin : ∀ y' ∈ Y, IsLinearMap ℝ (fun x' => F x' y'))
    (ω : ℕ → ℝ) (hω : ∀ t, 1 ≤ t → 0 < ω t)
    (y : ℕ → E m) (hy : ∀ t, 1 ≤ t → y t ∈ Y)
    (f : ℕ → E n) (hf : ∀ t, 1 ≤ t → ∀ x' ∈ X, F x' (y t) = ⟪f t, x'⟫) :
    (∀ t, 1 ≤ t →
        F (ConicBlackwell.cbaPlusX X x₀ x₀ ω f (t + 1)) (y t)
            - F (ConicBlackwell.cbaPlusX X x₀ x₀ ω f t) (y t) ≤
          -(kappa X / (ω t * Finset.univ.sup' Finset.univ_nonempty
              (fun i => |ConicBlackwell.cbaPlusU X x₀ x₀ ω f t i|))) *
            ‖ConicBlackwell.cbaPlusU X x₀ x₀ ω f t
              - ConicBlackwell.cbaPlusU X x₀ x₀ ω f (t - 1)‖ ^ 2) ∧
      (∀ t, 1 ≤ t →
        F (cbaX X x₀ x₀ ω f (t + 1)) (y t) - F (cbaX X x₀ x₀ ω f t) (y t) ≤
          -(kappa X / (ω t * Finset.univ.sup' Finset.univ_nonempty
              (fun i => |PerspEpi.projC (cone (lift (kappa X) '' X)) (cbaU X x₀ x₀ ω f t) i|))) *
            ‖PerspEpi.projC (cone (lift (kappa X) '' X)) (cbaU X x₀ x₀ ω f t)
              - PerspEpi.projC (cone (lift (kappa X) '' X)) (cbaU X x₀ x₀ ω f (t - 1))‖ ^ 2) := by
                classical
                have l0 : ∀ (a : ℝ) (x : E n), (lift a x) 0 = a := by intro a x; simp [lift]
                have ls : ∀ (a : ℝ) (x : E n) (j : Fin n), (lift a x) j.succ = x j := by
                  intro a x j; simp [lift]
                have lt : ∀ (a : ℝ) (x : E n), ConicBlackwell.tail (lift a x) = x := by
                  intro a x; ext j; simp [ConicBlackwell.tail, lift]
                have lsm : ∀ (c a : ℝ) (x : E n), c • lift a x = lift (c * a) (c • x) := by
                  intro c a x; ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [lift]
                have ladd : ∀ (a b : ℝ) (x y : E n), lift a x + lift b y = lift (a + b) (x + y) := by
                  intro a b x y; ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [lift]
                have lz : lift (0 : ℝ) (0 : E n) = 0 := by
                  ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [lift]
                have linner : ∀ (a b : ℝ) (x y : E n), ⟪lift a x, lift b y⟫ = a * b + ⟪x, y⟫ := by
                  intro a b x y
                  simp only [PiLp.inner_apply, Fin.sum_univ_succ, l0, ls]
                  simp [mul_comm]
                have lcont : ∀ a : ℝ, Continuous (fun x : E n => lift a x) := by
                  intro a
                  unfold lift
                  refine (EuclideanSpace.equiv (Fin (n+1)) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
                  refine Fin.cases ?_ (fun j => ?_) i
                  · simpa using continuous_const
                  · simpa using (EuclideanSpace.proj j).continuous
                have hbdd : ∀ x ∈ X, ‖x‖ ≤ kappa X := fun x hx =>
                  le_csSup (hXc.image continuous_norm).bddAbove ⟨x, hx, rfl⟩
                have hκ0 : 0 ≤ kappa X := le_trans (norm_nonneg _) (hbdd x₀ hx₀)
                rcases hκ0.lt_or_eq with hκpos | hκz
                swap
                · -- degenerate case κ = 0
                  have hX0 : ∀ x ∈ X, x = 0 := fun x hx =>
                    norm_le_zero_iff.mp (by rw [hκz]; exact hbdd x hx)
                  have hcd0 : ∀ u, ConicBlackwell.chooseDecision X x₀ u = 0 := by
                    intro u; unfold ConicBlackwell.chooseDecision
                    split_ifs
                    · exact hX0 x₀ hx₀
                    · rw [← hκz]; simp
                  have hs1 : ∀ k, (ConicBlackwell.cbaPlusState X x₀ x₀ ω f k).1 = 0 := by
                    intro k; cases k with
                    | zero => simp [ConicBlackwell.cbaPlusState, hX0 x₀ hx₀]
                    | succ k => simp only [ConicBlackwell.cbaPlusState]; exact hcd0 _
                  have hs2 : ∀ k, (cbaState X x₀ x₀ ω f k).1 = 0 := by
                    intro k; cases k with
                    | zero => simp [cbaState, hX0 x₀ hx₀]
                    | succ k => simp only [cbaState]; exact hcd0 _
                  have hR : ∀ (a b : ℝ), -(kappa X / a) * b = 0 := by intro a b; rw [← hκz]; simp
                  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
                  · simp only [ConicBlackwell.cbaPlusX, hs1, hR]; simp
                  · simp only [cbaX, hs2, hR]; simp
                -- main case κ > 0
                have hC0 : (0 : E (n+1)) ∈ cone (lift (kappa X) '' X) :=
                  ⟨0, le_rfl, _, ⟨x₀, hx₀, rfl⟩, (zero_smul _ _).symm⟩
                have hCmem : ∀ c ∈ cone (lift (kappa X) '' X), ∃ α : ℝ, 0 ≤ α ∧ ∃ x ∈ X,
                    c = lift (α * kappa X) (α • x) := by
                  rintro c ⟨α, hα, _, ⟨x, hx, rfl⟩, rfl⟩
                  exact ⟨α, hα, x, hx, lsm _ _ _⟩
                have hCfacts : ∀ c ∈ cone (lift (kappa X) '' X),
                    ConicBlackwell.chooseDecision X x₀ c ∈ X ∧ 0 ≤ c 0 ∧
                    Finset.univ.sup' Finset.univ_nonempty (fun i => |c i|) = c 0 ∧
                    ∀ x g, ⟪payoff X x g, c⟫ =
                      c 0 / kappa X * (⟪g, x⟫ - ⟪g, ConicBlackwell.chooseDecision X x₀ c⟫) := by
                  intro c hc
                  obtain ⟨α, hα, x, hx, rfl⟩ := hCmem c hc
                  rcases hα.lt_or_eq with hαp | hαz
                  · have hcdx : ConicBlackwell.chooseDecision X x₀ (lift (α * kappa X) (α • x)) = x := by
                      unfold ConicBlackwell.chooseDecision
                      rw [l0, if_neg (mul_pos hαp hκpos).ne', lt, smul_smul]
                      rw [show kappa X / (α * kappa X) * α = 1 by field_simp]; simp
                    rw [hcdx, l0]
                    refine ⟨hx, (mul_pos hαp hκpos).le, ?_, ?_⟩
                    · apply le_antisymm
                      · apply Finset.sup'_le
                        intro i _
                        refine Fin.cases ?_ (fun j => ?_) i
                        · rw [l0, abs_of_pos (mul_pos hαp hκpos)]
                        · rw [ls]
                          have h1 := PiLp.norm_apply_le (α • x) j
                          rw [Real.norm_eq_abs, norm_smul, Real.norm_eq_abs, abs_of_pos hαp] at h1
                          nlinarith [hbdd x hx]
                      · refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ 0))
                        simp only [l0]; exact le_abs_self _
                    · intro y g
                      unfold payoff
                      rw [linner, inner_neg_left, real_inner_smul_right]
                      field_simp
                      ring
                  · subst hαz
                    have hz : lift (0 * kappa X) ((0:ℝ) • x) = 0 := by rw [zero_mul, zero_smul, lz]
                    rw [hz]
                    simp [ConicBlackwell.chooseDecision, hx₀]
                have hCcvx : Convex ℝ (cone (lift (kappa X) '' X)) := by
                  intro c1 hc1 c2 hc2 a b ha hb hab
                  obtain ⟨α, hα, x1, hx1, rfl⟩ := hCmem c1 hc1
                  obtain ⟨β, hβ, x2, hx2, rfl⟩ := hCmem c2 hc2
                  rw [lsm, lsm, ladd]
                  rcases (add_nonneg (mul_nonneg ha hα) (mul_nonneg hb hβ)).lt_or_eq with hγ | hγ
                  · refine ⟨a*α + b*β, hγ.le,
                      lift (kappa X) ((a*α/(a*α+b*β)) • x1 + (b*β/(a*α+b*β)) • x2),
                      ⟨_, hXcv hx1 hx2 (div_nonneg (mul_nonneg ha hα) hγ.le)
                        (div_nonneg (mul_nonneg hb hβ) hγ.le) (by field_simp), rfl⟩, ?_⟩
                    rw [lsm]
                    have e1 : (a*α+b*β) * (a*α/(a*α+b*β)) = a*α := by field_simp
                    have e2 : (a*α+b*β) * (b*β/(a*α+b*β)) = b*β := by field_simp
                    rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul, e1, e2]
                    congr 1
                    ring
                  · have h1 : a * α = 0 := by linarith [mul_nonneg ha hα, mul_nonneg hb hβ]
                    have h2 : b * β = 0 := by linarith [mul_nonneg ha hα, mul_nonneg hb hβ]
                    refine ⟨0, le_rfl, lift (kappa X) x₀, ⟨x₀, hx₀, rfl⟩, ?_⟩
                    rw [zero_smul, ← mul_assoc, ← mul_assoc, h1, h2, smul_smul, smul_smul, h1, h2]
                    simp [lz]
                have hmin : ∀ z : E (n+1), ∃ u ∈ cone (lift (kappa X) '' X),
                    ∀ w ∈ cone (lift (kappa X) '' X), ‖z - u‖ ≤ ‖z - w‖ := by
                  intro z
                  let M := 2 * ‖z‖ / kappa X
                  have hM : 0 ≤ M := by positivity
                  let g : ℝ × E n → E (n+1) := fun p => p.1 • lift (kappa X) p.2
                  have hgc : Continuous g := continuous_fst.smul ((lcont _).comp continuous_snd)
                  have hK : IsCompact (g '' (Set.Icc 0 M ×ˢ X)) := (isCompact_Icc.prod hXc).image hgc
                  have h0K : (0:E (n+1)) ∈ g '' (Set.Icc 0 M ×ˢ X) :=
                    ⟨(0, x₀), ⟨⟨le_rfl, hM⟩, hx₀⟩, by simp [g]⟩
                  obtain ⟨u, hu, humin⟩ := hK.exists_isMinOn ⟨_, h0K⟩
                    (continuous_const.sub continuous_id).norm.continuousOn
                  obtain ⟨⟨α, x⟩, ⟨hαM, hx⟩, rfl⟩ := hu
                  refine ⟨g (α, x), ⟨α, hαM.1, _, ⟨x, hx, rfl⟩, rfl⟩, ?_⟩
                  have hle0 : ‖z - g (α, x)‖ ≤ ‖z‖ := by simpa using isMinOn_iff.mp humin _ h0K
                  rintro w ⟨β, hβ, _, ⟨x', hx', rfl⟩, rfl⟩
                  by_cases hβM : β ≤ M
                  · exact isMinOn_iff.mp humin _ ⟨(β, x'), ⟨⟨hβ, hβM⟩, hx'⟩, rfl⟩
                  · push_neg at hβM
                    have hw : β * kappa X ≤ ‖β • lift (kappa X) x'‖ := by
                      have := PiLp.norm_apply_le (β • lift (kappa X) x') 0
                      rw [PiLp.smul_apply, l0, Real.norm_eq_abs, smul_eq_mul] at this
                      exact le_trans (le_abs_self _) this
                    have hβk : 2 * ‖z‖ < β * kappa X := (div_lt_iff₀ hκpos).mp hβM
                    have := norm_sub_norm_le (β • lift (kappa X) x') z
                    rw [norm_sub_rev] at this
                    show ‖z - g (α, x)‖ ≤ _
                    linarith
                have hVI : ∀ z u, u ∈ cone (lift (kappa X) '' X) →
                    (∀ w ∈ cone (lift (kappa X) '' X), ‖z - u‖ ≤ ‖z - w‖) →
                    ∀ c ∈ cone (lift (kappa X) '' X), ⟪z - u, c - u⟫ ≤ 0 := by
                  intro z u hu hm
                  have : Nonempty (cone (lift (kappa X) '' X)) := ⟨⟨u, hu⟩⟩
                  refine (norm_eq_iInf_iff_real_inner_le_zero hCcvx hu).mp ?_
                  apply le_antisymm
                  · exact le_ciInf fun w => hm w w.2
                  · have hB : BddBelow (Set.range fun w : cone (lift (kappa X) '' X) => ‖z - (w : E (n+1))‖) := by
                      refine ⟨0, ?_⟩
                      rintro _ ⟨w, rfl⟩
                      exact norm_nonneg _
                    exact ciInf_le hB ⟨u, hu⟩
                have hproj : ∀ z, PerspEpi.projC (cone (lift (kappa X) '' X)) z ∈ cone (lift (kappa X) '' X) ∧
                    ∀ c ∈ cone (lift (kappa X) '' X),
                      ⟪z - PerspEpi.projC (cone (lift (kappa X) '' X)) z,
                        c - PerspEpi.projC (cone (lift (kappa X) '' X)) z⟫ ≤ 0 := by
                  intro z
                  have hex : ∃! u, u ∈ cone (lift (kappa X) '' X) ∧
                      ∀ v ∈ cone (lift (kappa X) '' X), ‖z - u‖ ≤ ‖z - v‖ := by
                    obtain ⟨u, hu, hm⟩ := hmin z
                    refine ⟨u, ⟨hu, hm⟩, ?_⟩
                    rintro v ⟨hv, hmv⟩
                    have h1 := hVI z u hu hm v hv
                    have h2 := hVI z v hv hmv u hu
                    have e : ⟪(z - u) - (z - v), v - u⟫ = ⟪v - u, v - u⟫ := by congr 1; abel
                    rw [inner_sub_left] at e
                    rw [← neg_sub v u, inner_neg_right] at h2
                    have h3 : ⟪v - u, v - u⟫ ≤ 0 := by linarith
                    exact sub_eq_zero.mp (real_inner_self_nonpos.mp h3)
                  have hp : PerspEpi.projC (cone (lift (kappa X) '' X)) z = hex.exists.choose := by
                    unfold PerspEpi.projC; rw [dif_pos hex]
                  rw [hp]
                  obtain ⟨h1, h2⟩ := hex.exists.choose_spec
                  exact ⟨h1, hVI z _ h1 h2⟩
                have hp0 : PerspEpi.projC (cone (lift (kappa X) '' X)) 0 = 0 := by
                  obtain ⟨h1, h2⟩ := hproj 0
                  have h3 := h2 0 hC0
                  rw [zero_sub] at h3
                  have h4 : ⟪PerspEpi.projC (cone (lift (kappa X) '' X)) 0,
                      PerspEpi.projC (cone (lift (kappa X) '' X)) 0⟫ ≤ 0 := by
                    rw [inner_neg_left, inner_neg_right, neg_neg] at h3; exact h3
                  exact real_inner_self_nonpos.mp h4
                have key : ∀ (a b : E (n+1)) (w : ℝ) (g : E n), a ∈ cone (lift (kappa X) '' X) →
                    b ∈ cone (lift (kappa X) '' X) → 0 < w →
                    ‖b - a‖ ^ 2 ≤ w * ⟪payoff X (ConicBlackwell.chooseDecision X x₀ a) g, b - a⟫ →
                    ⟪g, ConicBlackwell.chooseDecision X x₀ b⟫ - ⟪g, ConicBlackwell.chooseDecision X x₀ a⟫ ≤
                      -(kappa X / (w * Finset.univ.sup' Finset.univ_nonempty (fun i => |b i|))) *
                        ‖b - a‖ ^ 2 := by
                  intro a b w g ha hb hw h
                  obtain ⟨-, -, -, hpa⟩ := hCfacts a ha
                  obtain ⟨-, hb0, hsup, hpb⟩ := hCfacts b hb
                  rw [inner_sub_right, hpa, hpb] at h
                  simp only [sub_self, mul_zero, sub_zero] at h
                  rw [hsup]
                  rcases hb0.lt_or_eq with hbp | hbz
                  · have h' : ‖b - a‖ ^ 2 * kappa X ≤ w * b 0 *
                        (⟪g, ConicBlackwell.chooseDecision X x₀ a⟫ - ⟪g, ConicBlackwell.chooseDecision X x₀ b⟫) := by
                      have e : w * (b 0 / kappa X * (⟪g, ConicBlackwell.chooseDecision X x₀ a⟫ -
                          ⟪g, ConicBlackwell.chooseDecision X x₀ b⟫)) = (w * b 0 *
                          (⟪g, ConicBlackwell.chooseDecision X x₀ a⟫ -
                            ⟪g, ConicBlackwell.chooseDecision X x₀ b⟫)) / kappa X := by ring
                      rw [e, le_div_iff₀ hκpos] at h
                      exact h
                    have h'' : kappa X * ‖b - a‖ ^ 2 / (w * b 0) ≤
                        ⟪g, ConicBlackwell.chooseDecision X x₀ a⟫ - ⟪g, ConicBlackwell.chooseDecision X x₀ b⟫ := by
                      rw [div_le_iff₀ (mul_pos hw hbp)]; linarith
                    have e2 : -(kappa X / (w * b 0)) * ‖b - a‖ ^ 2 = -(kappa X * ‖b - a‖ ^ 2 / (w * b 0)) := by
                      ring
                    rw [e2]; linarith
                  · rw [← hbz] at h ⊢
                    have hN : ‖b - a‖ ^ 2 ≤ 0 := by simpa using h
                    have hba : b = a := by
                      have : ‖b - a‖ = 0 := by nlinarith [norm_nonneg (b - a)]
                      exact sub_eq_zero.mp (norm_eq_zero.mp this)
                    subst hba; simp
                have alg1 : ∀ (a b v : E (n+1)) (w : ℝ), ⟪a + w • v - b, a - b⟫ ≤ 0 →
                    ‖b - a‖ ^ 2 ≤ w * ⟪v, b - a⟫ := by
                  intro a b v w h
                  have e1 : a + w • v - b = w • v - (b - a) := by abel
                  rw [e1, ← neg_sub b a, inner_neg_right, inner_sub_left, real_inner_smul_left,
                    real_inner_self_eq_norm_sq] at h
                  linarith
                have alg2 : ∀ (U U' a b v : E (n+1)) (w : ℝ), U' = U + w • v → ⟪U' - b, a - b⟫ ≤ 0 →
                    ⟪U - a, b - a⟫ ≤ 0 → ‖b - a‖ ^ 2 ≤ w * ⟪v, b - a⟫ := by
                  intro U U' a b v w hU h1 h2
                  subst hU
                  have e1 : U + w • v - b = (U - a) + w • v - (b - a) := by abel
                  rw [e1, ← neg_sub b a, inner_neg_right, inner_sub_left, inner_add_left, real_inner_smul_left,
                    real_inner_self_eq_norm_sq] at h1
                  linarith
                have hsP : ∀ k, (ConicBlackwell.cbaPlusState X x₀ x₀ ω f k).2 ∈ cone (lift (kappa X) '' X) ∧
                    (ConicBlackwell.cbaPlusState X x₀ x₀ ω f k).1 =
                      ConicBlackwell.chooseDecision X x₀ (ConicBlackwell.cbaPlusState X x₀ x₀ ω f k).2 := by
                  intro k; cases k with
                  | zero => exact ⟨hC0, by simp [ConicBlackwell.cbaPlusState, ConicBlackwell.chooseDecision]⟩
                  | succ k => exact ⟨(hproj _).1, rfl⟩
                have hsC : ∀ k, (cbaState X x₀ x₀ ω f k).1 =
                    ConicBlackwell.chooseDecision X x₀
                      (PerspEpi.projC (cone (lift (kappa X) '' X)) (cbaState X x₀ x₀ ω f k).2) := by
                  intro k; cases k with
                  | zero => simp [cbaState, hp0, ConicBlackwell.chooseDecision]
                  | succ k => rfl
                refine ⟨fun t ht => ?_, fun t ht => ?_⟩
                · obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
                  simp only [ConicBlackwell.cbaPlusX, ConicBlackwell.cbaPlusU, Nat.add_sub_cancel]
                  have ha := (hsP k).1
                  have hb := (hsP (k+1)).1
                  rw [(hsP (k+1)).2, (hsP k).2, hf (k+1) (by omega) _ (hCfacts _ hb).1,
                    hf (k+1) (by omega) _ (hCfacts _ ha).1]
                  apply key _ _ _ _ ha hb (hω _ (by omega))
                  apply alg1
                  have hb' : (ConicBlackwell.cbaPlusState X x₀ x₀ ω f (k+1)).2 =
                      PerspEpi.projC (cone (lift (kappa X) '' X))
                        ((ConicBlackwell.cbaPlusState X x₀ x₀ ω f k).2 +
                          ω (k+1) • payoff X (ConicBlackwell.cbaPlusState X x₀ x₀ ω f k).1 (f (k+1))) := rfl
                  rw [(hsP k).2] at hb'
                  rw [hb']
                  exact (hproj _).2 _ ha
                · obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
                  simp only [cbaX, cbaU, Nat.add_sub_cancel]
                  have ha := (hproj (cbaState X x₀ x₀ ω f k).2).1
                  have hb := (hproj (cbaState X x₀ x₀ ω f (k+1)).2).1
                  rw [hsC (k+1), hsC k, hf (k+1) (by omega) _ (hCfacts _ hb).1,
                    hf (k+1) (by omega) _ (hCfacts _ ha).1]
                  apply key _ _ _ _ ha hb (hω _ (by omega))
                  have hU : (cbaState X x₀ x₀ ω f (k+1)).2 = (cbaState X x₀ x₀ ω f k).2 +
                      ω (k+1) • payoff X (cbaState X x₀ x₀ ω f k).1 (f (k+1)) := rfl
                  rw [hsC k] at hU
                  exact alg2 _ _ _ _ _ _ hU ((hproj _).2 _ ha) ((hproj _).2 _ hb)
