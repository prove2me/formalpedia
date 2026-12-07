-- Prove2me | solution 1 for IncentiveFinNet.Supplement.theorem_6
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T02:12:29.093455+00:00
-- url     : https://prove2.me/submissions/a09093fd-18cf-4ee7-8cfa-17f66bb43c69

import Mathlib
import Definitions.hex_8b.hex_e0.Def_IncentiveFinNet_NetworkSetting
import Definitions.hex_32.hex_39.Def_IncentiveFinNet_Stable
import Definitions.hex_fd.hex_ea.Def_IncentiveFinNet_Supplement_StableF

open Matrix

open IncentiveFinNet
open IncentiveFinNet.Supplement

/-- **Theorem 6**, Jalan, Chakrabarti, Sarkar, arXiv:2212.06808v3, §3.1, p.19 (restated in A.12,
p.46): "Consider a network setting where `Σ_i = Σ` and all edges are allowed. Suppose that for each
firm `i ∈ [n]`, the function `F_i : ℝⁿ → ℝ` is twice differentiable, and there exist strictly
increasing functions `f_ji : ℝ → ℝ` such that for all `x ∈ ℝⁿ`,
`∇F_i(x) = [f_1i(x_1), …, f_ni(x_n)]ᵀ`. Then, there exists a unique stable point."

The stable point is for the utilities (2) with friction `F_i` (`StableF`, p.18), and it is unique
as a pair `(W, P)`.

**Formalization Note**
* `Σ_i = Σ` is `∀ i, S.Sig i = Sig`; "all edges are allowed" is `J_i = [n]` (`Ψ_i = I_n`).
* "Twice differentiable" is `Differentiable ℝ (F i)` and `Differentiable ℝ (fderiv ℝ (F i))`
  (not `C²`); the gradient condition says that the `j`-th partial derivative of `F_i` at `x` is
  `f_ji(x_j)`. -/
theorem solution {n : ℕ} (S : NetworkSetting n) (Sig : Matrix (Fin n) (Fin n) ℝ)
    (hSig : ∀ i, S.Sig i = Sig) (hJ : ∀ i, S.J i = Finset.univ)
    (F : Fin n → (Fin n → ℝ) → ℝ) (f : Fin n → Fin n → ℝ → ℝ)
    (hF1 : ∀ i, Differentiable ℝ (F i)) (hF2 : ∀ i, Differentiable ℝ (fderiv ℝ (F i)))
    (hgrad : ∀ i x j, fderiv ℝ (F i) x (Pi.single j 1) = f j i (x j))
    (hf : ∀ j i, StrictMono (f j i)) :
    ∃! WP : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ, StableF S F WP.1 WP.2 := by
      classical
      have hSigT : ∀ a b, Sig a b = Sig b a := by
        intro a b
        have h := (S.Sig_posDef a).isHermitian.apply a b
        rw [hSig a] at h
        simpa using h.symm
      have hSigTm : Sigᵀ = Sig := by
        ext a b; simp [transpose_apply, hSigT a b]
      obtain ⟨q, hq⟩ : ∃ q : (Fin n → ℝ) → ℝ, q = fun v => v ⬝ᵥ (Sig *ᵥ v) := ⟨_, rfl⟩
      have hPD : ∀ x : Fin n → ℝ, x ≠ 0 → 0 < q x := by
        intro x hx
        obtain ⟨i, -⟩ := Function.ne_iff.mp hx
        have := (S.Sig_posDef i).dotProduct_mulVec_pos hx
        rw [hSig i] at this
        simpa [hq] using this
      have hq0 : ∀ x, 0 ≤ q x := by
        intro x
        by_cases hx : x = 0
        · subst hx; simp [hq]
        · exact (hPD x hx).le
      have hswap : ∀ w d : Fin n → ℝ, w ⬝ᵥ (Sig *ᵥ d) = d ⬝ᵥ (Sig *ᵥ w) := by
        intro w d
        rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, hSigTm]
      have QI : ∀ w d, q (w + d) = q w + 2 * (d ⬝ᵥ (Sig *ᵥ w)) + q d := by
        intro w d
        simp only [hq, mulVec_add, dotProduct_add, add_dotProduct]
        rw [hswap w d]; ring
      have hqsmul : ∀ (a : ℝ) v, q (a • v) = a ^ 2 * q v := by
        intro a v
        simp only [hq, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]; ring
      have hqcont : Continuous q := by
        rw [hq]; simp only [dotProduct, mulVec]; fun_prop
      have hFd : ∀ i x (d : Fin n → ℝ), fderiv ℝ (F i) x d = ∑ j, d j * f j i (x j) := by
        intro i x d
        have hd : d = ∑ j, d j • Pi.single j (1:ℝ) := by
          ext k; simp [Finset.sum_apply, Pi.single_apply]
        conv_lhs => rw [hd]
        rw [map_sum]; simp [map_smul, hgrad]
      have hline : ∀ i (w d : Fin n → ℝ) (t : ℝ),
          HasDerivAt (fun t : ℝ => F i (w + t • d)) (∑ j, d j * f j i (w j + t * d j)) t := by
        intro i w d t
        have h1 : HasDerivAt (fun t : ℝ => w + t • d) d t := by
          simpa using ((hasDerivAt_id t).smul_const d).const_add w
        have h2 := ((hF1 i) (w + t • d)).hasFDerivAt.comp_hasDerivAt t h1
        rw [hFd] at h2
        refine h2.congr_deriv ?_
        simp
      have FC : ∀ i (w v : Fin n → ℝ), F i w + ∑ j, f j i (w j) * (v j - w j) ≤ F i v := by
        intro i w v
        obtain ⟨ξ, hξ, hξe⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => F i (w + t • (v - w)))
          (fun t => ∑ j, (v - w) j * f j i (w j + t * (v - w) j)) (zero_lt_one)
          (fun t _ => (hline i w (v - w) t).continuousAt.continuousWithinAt)
          (fun t _ => hline i w (v - w) t)
        simp only [one_smul, zero_smul, add_zero, add_sub_cancel, sub_zero, div_one] at hξe
        have key : ∀ j, f j i (w j) * (v j - w j) ≤ (v - w) j * f j i (w j + ξ * (v - w) j) := by
          intro j
          simp only [Pi.sub_apply]
          rcases le_or_gt 0 (v j - w j) with h | h
          · have : f j i (w j) ≤ f j i (w j + ξ * (v j - w j)) :=
              (hf j i).monotone (by nlinarith [hξ.1])
            nlinarith
          · have : f j i (w j + ξ * (v j - w j)) ≤ f j i (w j) :=
              (hf j i).monotone (by nlinarith [hξ.1])
            nlinarith
        have := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => key j
        linarith
      obtain ⟨A, hA⟩ : ∃ A : Fin n → (Fin n → ℝ) → ℝ,
          A = fun i v => (∑ j, v j * S.M j i) - S.γ i * q v - F i v := ⟨_, rfl⟩
      obtain ⟨g, hg⟩ : ∃ g : Fin n → (Fin n → ℝ) → Fin n → ℝ,
          g = fun i w j => S.M j i - 2 * S.γ i * (Sig *ᵥ w) j - f j i (w j) := ⟨_, rfl⟩
      have hgsum : ∀ i (w d : Fin n → ℝ), ∑ j, g i w j * d j =
          ∑ j, d j * S.M j i - S.γ i * (2 * (d ⬝ᵥ (Sig *ᵥ w))) - ∑ j, d j * f j i (w j) := by
        intro i w d
        simp only [hg, dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      have KL : ∀ i (w v : Fin n → ℝ),
          A i v ≤ A i w + ∑ j, g i w j * (v j - w j) - S.γ i * q (v - w) := by
        intro i w v
        have h1 := FC i w v
        have h2 := QI w (v - w)
        rw [add_sub_cancel] at h2
        have h3 := hgsum i w (v - w)
        simp only [Pi.sub_apply] at h3
        have h4 : ∑ j, v j * S.M j i = ∑ j, w j * S.M j i + ∑ j, (v j - w j) * S.M j i := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
        have h5 : ∑ j, f j i (w j) * (v j - w j) = ∑ j, (v j - w j) * f j i (w j) :=
          Finset.sum_congr rfl fun j _ => by ring
        rw [hA]; simp only []
        rw [h3, h4, h2]
        have hγ := (S.γ_pos i).le
        nlinarith [hq0 (v - w)]
      have DL : ∀ i (w d : Fin n → ℝ),
          HasDerivAt (fun t : ℝ => A i (w + t • d)) (∑ j, g i w j * d j) 0 := by
        intro i w d
        have e : (fun t : ℝ => A i (w + t • d)) = fun t =>
            ((∑ j, w j * S.M j i) + t * (∑ j, d j * S.M j i))
              - S.γ i * (q w + t * (2 * (d ⬝ᵥ (Sig *ᵥ w))) + t ^ 2 * q d) - F i (w + t • d) := by
          funext t
          rw [hA]; simp only []
          rw [QI w (t • d), hqsmul t d, smul_dotProduct, smul_eq_mul, Finset.mul_sum,
            ← Finset.sum_add_distrib]
          congr 2
          · exact Finset.sum_congr rfl fun j _ => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
          · ring
        rw [e]
        have h1 : HasDerivAt (fun t : ℝ => (∑ j, w j * S.M j i) + t * (∑ j, d j * S.M j i))
            (∑ j, d j * S.M j i) 0 := by
          simpa using ((hasDerivAt_id (0:ℝ)).mul_const (∑ j, d j * S.M j i)).const_add
            (∑ j, w j * S.M j i)
        have h2 : HasDerivAt (fun t : ℝ => q w + t * (2 * (d ⬝ᵥ (Sig *ᵥ w))) + t ^ 2 * q d)
            (2 * (d ⬝ᵥ (Sig *ᵥ w))) 0 := by
          have := (((hasDerivAt_id (0:ℝ)).mul_const (2 * (d ⬝ᵥ (Sig *ᵥ w)))).const_add (q w)).add
            ((hasDerivAt_pow 2 (0:ℝ)).mul_const (q d))
          refine this.congr_deriv ?_
          simp
        have h3 := hline i w d 0
        refine ((h1.sub (h2.const_mul (S.γ i))).sub h3).congr_deriv ?_
        rw [hgsum]; simp
      have hU : ∀ i (W P : Matrix (Fin n) (Fin n) ℝ),
          utilityF S F i W P = A i (fun j => W j i) - ∑ j, W j i * P j i := by
        intro i W P
        unfold utilityF NetworkSetting.utility
        rw [hSig i, hA, hq]
        simp only [mul_sub, Finset.sum_sub_distrib]
        ring
      have hFOC : ∀ (W P : Matrix (Fin n) (Fin n) ℝ), StableF S F W P →
          ∀ i j, P j i = g i (fun l => W l i) j := by
        intro W P hst i j
        obtain ⟨⟨hWT, hPT, -⟩, hmax⟩ := hst
        let D : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun a b =>
          (if a = j ∧ b = i then (1:ℝ) else 0) + (if a = i ∧ b = j then 1 else 0)
        have hDT : Dᵀ = D := by
          ext a b; simp only [D, transpose_apply, of_apply]; rw [add_comm]
          congr 1 <;> simp only [and_comm]
        have hfeas : ∀ t : ℝ, Feasible S (W + t • D) P := by
          intro t
          refine ⟨?_, hPT, fun a k hk => absurd (hJ a ▸ Finset.mem_univ k) hk⟩
          rw [transpose_add, transpose_smul, hWT, hDT]
        let φ : ℝ → ℝ := fun t => utilityF S F i (W + t • D) P
        have hloc : IsLocalMax φ 0 := by
          have : IsMaxOn φ Set.univ 0 := isMaxOn_iff.mpr fun t _ => by
            simpa [φ] using hmax i (W + t • D) (hfeas t)
          exact this.isLocalMax Filter.univ_mem
        let dcol : Fin n → ℝ := fun l => D l i
        have hφ : φ = fun t => A i ((fun l => W l i) + t • dcol)
            - ((∑ l, W l i * P l i) + t * ∑ l, dcol l * P l i) := by
          funext t; simp only [φ]; rw [hU]
          congr 1
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun l _ => by
            simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, dcol]; ring
        have hd : HasDerivAt φ (∑ l, g i (fun l => W l i) l * dcol l - ∑ l, dcol l * P l i) 0 := by
          rw [hφ]
          have := (DL i (fun l => W l i) dcol).sub
            (((hasDerivAt_id (0:ℝ)).mul_const (∑ l, dcol l * P l i)).const_add (∑ l, W l i * P l i))
          refine this.congr_deriv ?_
          simp
        have h0 := hloc.hasDerivAt_eq_zero hd
        have hsumD : ∀ x : Fin n → ℝ, ∑ l, x l * dcol l = x j + if i = j then x i else 0 := by
          intro x
          by_cases hij : i = j
          · subst hij
            simp [dcol, D, mul_add, Finset.sum_add_distrib]
          · simp [dcol, D, mul_add, Finset.sum_add_distrib, hij]
        have hsumD' : ∑ l, dcol l * P l i = P j i + if i = j then P i i else 0 := by
          calc ∑ l, dcol l * P l i = ∑ l, (fun l => P l i) l * dcol l :=
                Finset.sum_congr rfl fun l _ => by simp only []; ring
            _ = _ := hsumD _
        rw [hsumD, hsumD'] at h0
        by_cases hij : i = j
        · subst hij
          simp only [if_true] at h0
          linarith
        · simp only [hij, if_false] at h0
          linarith
      have huniq : ∀ W P W' P', StableF S F W P → StableF S F W' P' → W = W' ∧ P = P' := by
        intro W P W' P' h h'
        have e := hFOC W P h
        have e' := hFOC W' P' h'
        obtain ⟨⟨hWT, hPT, -⟩, -⟩ := h
        obtain ⟨⟨hWT', hPT', -⟩, -⟩ := h'
        have hpair : ∀ i, S.γ i * (q ((fun l => W' l i) - fun l => W l i)
            + q ((fun l => W l i) - fun l => W' l i))
            ≤ ∑ l, (P l i - P' l i) * (W' l i - W l i) := by
          intro i
          have k1 := KL i (fun l => W l i) (fun l => W' l i)
          have k2 := KL i (fun l => W' l i) (fun l => W l i)
          have s : ∑ l, (P l i - P' l i) * (W' l i - W l i)
              = ∑ l, g i (fun l => W l i) l * (W' l i - W l i)
                + ∑ l, g i (fun l => W' l i) l * (W l i - W' l i) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun l _ => by
              linear_combination (W' l i - W l i) * (e i l) - (W' l i - W l i) * e' i l
          rw [s]; linarith
        have hPa : ∀ a b, P a b = - P b a := fun a b => by
          have := congrFun (congrFun hPT b) a; simp at this; linarith
        have hPa' : ∀ a b, P' a b = - P' b a := fun a b => by
          have := congrFun (congrFun hPT' b) a; simp at this; linarith
        have hWs : ∀ a b, W a b = W b a := fun a b => by
          have := congrFun (congrFun hWT b) a; simpa using this
        have hWs' : ∀ a b, W' a b = W' b a := fun a b => by
          have := congrFun (congrFun hWT' b) a; simpa using this
        have hzero : ∑ i, ∑ l, (P l i - P' l i) * (W' l i - W l i) = 0 := by
          have hX : ∑ i, ∑ l, (P l i - P' l i) * (W' l i - W l i)
              = - ∑ i, ∑ l, (P l i - P' l i) * (W' l i - W l i) := by
            conv_lhs => rw [Finset.sum_comm]
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [hPa a b, hPa' a b, hWs a b, hWs' a b]; ring
          linarith
        have hnn : ∀ i, 0 ≤ S.γ i * (q ((fun l => W' l i) - fun l => W l i)
            + q ((fun l => W l i) - fun l => W' l i)) :=
          fun i => mul_nonneg (S.γ_pos i).le (add_nonneg (hq0 _) (hq0 _))
        have hs : ∑ i, S.γ i * (q ((fun l => W' l i) - fun l => W l i)
            + q ((fun l => W l i) - fun l => W' l i)) = 0 :=
          le_antisymm ((Finset.sum_le_sum fun i _ => hpair i).trans hzero.le)
            (Finset.sum_nonneg fun i _ => hnn i)
        have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hnn i).mp hs
        have hcolEq : ∀ i, (fun l => W' l i) = fun l => W l i := by
          intro i
          have h1 := hall i (Finset.mem_univ i)
          have hq1 : q ((fun l => W' l i) - fun l => W l i) = 0 := by
            have := (S.γ_pos i).ne'
            have := hq0 ((fun l => W' l i) - fun l => W l i)
            have := hq0 ((fun l => W l i) - fun l => W' l i)
            rcases mul_eq_zero.mp h1 with h | h
            · contradiction
            · linarith
          by_contra hne
          exact absurd hq1 (hPD _ (sub_ne_zero.mpr hne)).ne'
        have hWW : W = W' := by ext a b; exact (congrFun (hcolEq b) a).symm
        refine ⟨hWW, ?_⟩
        ext a b; rw [e b a, e' b a, hWW]
      -- existence
      obtain ⟨c, hc, hcq⟩ : ∃ c > 0, ∀ v : Fin n → ℝ, c * ‖v‖ ^ 2 ≤ q v := by
        by_cases hex : ∃ v : Fin n → ℝ, v ≠ 0
        · obtain ⟨v1, hv1⟩ := hex
          have hne : (Metric.sphere (0 : Fin n → ℝ) 1).Nonempty :=
            ⟨‖v1‖⁻¹ • v1, by simp [norm_smul, hv1]⟩
          obtain ⟨x0, hx0, hmin⟩ :=
            (isCompact_sphere (0 : Fin n → ℝ) 1).exists_isMinOn hne hqcont.continuousOn
          have hx0ne : x0 ≠ 0 := by rintro rfl; simp at hx0
          refine ⟨q x0, hPD x0 hx0ne, fun v => ?_⟩
          by_cases hv : v = 0
          · subst hv; simp [hq]
          · have hmem : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : Fin n → ℝ) 1 := by simp [norm_smul, hv]
            have h1 := isMinOn_iff.mp hmin _ hmem
            rw [hqsmul] at h1
            have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
            have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖v‖)
            have h3 : (‖v‖⁻¹) ^ 2 * q v * ‖v‖ ^ 2 = q v := by field_simp
            linarith
        · push Not at hex
          exact ⟨1, one_pos, fun v => by rw [hex v]; simp [hq]⟩
      obtain ⟨γm, hγm, hγmle⟩ : ∃ γm > 0, ∀ i, γm ≤ S.γ i := by
        have hs0 : 0 ≤ ∑ j, (S.γ j)⁻¹ := Finset.sum_nonneg fun j _ => (inv_pos.mpr (S.γ_pos j)).le
        refine ⟨(1 + ∑ j, (S.γ j)⁻¹)⁻¹, inv_pos.mpr (by linarith), fun i => ?_⟩
        have h1 : (S.γ i)⁻¹ ≤ 1 + ∑ j, (S.γ j)⁻¹ := by
          have := Finset.single_le_sum (f := fun j => (S.γ j)⁻¹)
            (fun j _ => (inv_pos.mpr (S.γ_pos j)).le) (Finset.mem_univ i)
          linarith
        calc (1 + ∑ j, (S.γ j)⁻¹)⁻¹ ≤ ((S.γ i)⁻¹)⁻¹ := inv_anti₀ (inv_pos.mpr (S.γ_pos i)) h1
          _ = S.γ i := inv_inv _
      set κ : ℝ := γm * c with hκdef
      have hκ : 0 < κ := mul_pos hγm hc
      have hκq : ∀ i v, κ * ‖v‖ ^ 2 ≤ S.γ i * q v := by
        intro i v
        have := hcq v
        have := hγmle i
        have := hq0 v
        calc κ * ‖v‖ ^ 2 = γm * (c * ‖v‖ ^ 2) := by rw [hκdef]; ring
          _ ≤ γm * q v := mul_le_mul_of_nonneg_left (hcq v) hγm.le
          _ ≤ S.γ i * q v := mul_le_mul_of_nonneg_right (hγmle i) (hq0 v)
      let G : (Fin n → Fin n → ℝ) → ℝ := fun W => ∑ i, A i (fun j => W j i)
      have hAcont : ∀ i, Continuous (A i) := by
        intro i; rw [hA]; beta_reduce
        exact ((continuous_finsetSum _ fun j _ => (continuous_apply j).mul continuous_const).sub
          (continuous_const.mul hqcont)).sub (hF1 i).continuous
      have hGcont : Continuous G :=
        continuous_finsetSum _ fun i _ => (hAcont i).comp (by fun_prop)
      set L : ℝ := ∑ i, ∑ j, |g i 0 j| with hLdef
      have hL0 : 0 ≤ L := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
      have hbound : ∀ i (v : Fin n → ℝ), A i v ≤ A i 0 + L * ‖v‖ - κ * ‖v‖ ^ 2 := by
        intro i v
        have h1 := KL i 0 v
        simp only [Pi.zero_apply, sub_zero] at h1
        have h2 : ∑ j, g i 0 j * v j ≤ L * ‖v‖ := by
          calc ∑ j, g i 0 j * v j ≤ ∑ j, |g i 0 j| * ‖v‖ := Finset.sum_le_sum fun j _ => by
                  have := norm_le_pi_norm v j
                  rw [Real.norm_eq_abs] at this
                  calc g i 0 j * v j ≤ |g i 0 j * v j| := le_abs_self _
                    _ = |g i 0 j| * |v j| := abs_mul _ _
                    _ ≤ |g i 0 j| * ‖v‖ := mul_le_mul_of_nonneg_left this (abs_nonneg _)
            _ = (∑ j, |g i 0 j|) * ‖v‖ := by rw [Finset.sum_mul]
            _ ≤ L * ‖v‖ := mul_le_mul_of_nonneg_right
                  (Finset.single_le_sum (f := fun i => ∑ j, |g i 0 j|)
                    (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ i))
                  (norm_nonneg _)
        have h3 := hκq i v
        linarith
      set B : ℝ := L ^ 2 / κ with hBdef
      have hB0 : 0 ≤ B := by positivity
      have hterm : ∀ t : ℝ, L * t - κ * t ^ 2 ≤ B := by
        intro t; rw [hBdef, le_div_iff₀ hκ]
        nlinarith [sq_nonneg (κ * t - L), sq_nonneg L, sq_nonneg (κ * t)]
      set R : ℝ := (L + n * B) / κ + 1 with hRdef
      have hLnB : 0 ≤ L + n * B := by positivity
      have hR1 : 1 ≤ R := by have := div_nonneg hLnB hκ.le; linarith
      have hR0 : 0 ≤ R := by linarith
      let Sym : Set (Fin n → Fin n → ℝ) := {W | ∀ a b, W a b = W b a}
      have hcol : ∀ W ∈ Sym, ∀ i, (fun j => W j i) = W i := fun W hW i => funext fun j => hW j i
      have hfar : ∀ W ∈ Sym, R < ‖W‖ → G W < G 0 := by
        intro W hW hRW
        obtain ⟨k, hk⟩ : ∃ k, R < ‖W k‖ := by
          by_contra hcon
          push Not at hcon
          exact absurd ((pi_norm_le_iff_of_nonneg hR0).mpr hcon) (not_le.mpr hRW)
        have hG : G W - G 0 ≤ ∑ i, (L * ‖W i‖ - κ * ‖W i‖ ^ 2) := by
          simp only [G, ← Finset.sum_sub_distrib]
          apply Finset.sum_le_sum; intro i _
          rw [hcol W hW i]
          have := hbound i (W i)
          have h0 : (fun j => (0 : Fin n → Fin n → ℝ) j i) = 0 := rfl
          rw [h0]; linarith
        have hsum : ∑ i, (L * ‖W i‖ - κ * ‖W i‖ ^ 2) ≤ (L * ‖W k‖ - κ * ‖W k‖ ^ 2) + n * B := by
          have := Finset.single_le_sum (f := fun i => B - (L * ‖W i‖ - κ * ‖W i‖ ^ 2))
            (fun i _ => sub_nonneg.mpr (hterm _)) (Finset.mem_univ k)
          simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul] at this ⊢
          linarith
        have hr1 : 1 < ‖W k‖ := by linarith
        have hr2 : L + n * B < κ * ‖W k‖ := by
          have : (L + n * B) / κ < ‖W k‖ := by linarith
          have := (div_lt_iff₀ hκ).mp this
          linarith
        have : L * ‖W k‖ - κ * ‖W k‖ ^ 2 + n * B < 0 := by
          have hnB : 0 ≤ (n:ℝ) * B := by positivity
          nlinarith
        linarith
      have hSymC : IsClosed Sym := by
        have : Sym = ⋂ a, ⋂ b, {W : Fin n → Fin n → ℝ | W a b = W b a} := by
          ext W; simp [Sym]
        rw [this]
        exact isClosed_iInter fun a => isClosed_iInter fun b =>
          isClosed_eq (by fun_prop) (by fun_prop)
      have hK : IsCompact (Metric.closedBall (0 : Fin n → Fin n → ℝ) R ∩ Sym) :=
        (isCompact_closedBall 0 R).inter_right hSymC
      have h0K : (0 : Fin n → Fin n → ℝ) ∈ Metric.closedBall (0 : Fin n → Fin n → ℝ) R ∩ Sym :=
        ⟨Metric.mem_closedBall_self hR0, fun a b => rfl⟩
      obtain ⟨W0, ⟨hW0b, hW0S⟩, hmax⟩ := hK.exists_isMaxOn ⟨0, h0K⟩ hGcont.continuousOn
      have hglob : ∀ W ∈ Sym, G W ≤ G W0 := by
        intro W hW
        by_cases h : ‖W‖ ≤ R
        · exact isMaxOn_iff.mp hmax W ⟨by simpa using h, hW⟩
        · have := hfar W hW (not_le.mp h)
          have := isMaxOn_iff.mp hmax 0 h0K
          linarith
      let W0m : Matrix (Fin n) (Fin n) ℝ := Matrix.of W0
      let P : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun j i => g i (fun l => W0 l i) j
      have hPanti : ∀ i j, P j i + P i j = 0 := by
        intro i j
        let D : Fin n → Fin n → ℝ := fun a b =>
          (if a = j ∧ b = i then (1:ℝ) else 0) + (if a = i ∧ b = j then 1 else 0)
        have hDS : ∀ t : ℝ, W0 + t • D ∈ Sym := by
          intro t a b
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, D]
          rw [hW0S a b]
          congr 2
          rw [add_comm]
          congr 1 <;> simp only [and_comm]
        let φ : ℝ → ℝ := fun t => G (W0 + t • D)
        have hloc : IsLocalMax φ 0 := by
          have : IsMaxOn φ Set.univ 0 := isMaxOn_iff.mpr fun t _ => by
            simpa [φ] using hglob _ (hDS t)
          exact this.isLocalMax Filter.univ_mem
        have hd : HasDerivAt φ (∑ k, ∑ l, g k (fun l => W0 l k) l * D l k) 0 := by
          have : φ = fun t => ∑ k, A k ((fun l => W0 l k) + t • (fun l => D l k)) := by
            funext t; rfl
          rw [this]
          exact HasDerivAt.fun_sum (A := fun k t => A k ((fun l => W0 l k) + t • (fun l => D l k)))
            fun k _ => DL k _ _
        have h0 := hloc.hasDerivAt_eq_zero hd
        have hev : ∑ k, ∑ l, g k (fun l => W0 l k) l * D l k = P j i + P i j := by
          simp only [D, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, ite_and]
          simp [P]
        linarith
      have hstab : StableF S F W0m P := by
        refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
        · ext a b; simp [W0m, hW0S a b]
        · ext a b
          have := hPanti a b
          simp only [transpose_apply, Matrix.neg_apply]
          linarith
        · intro a k hk; exact absurd (hJ a ▸ Finset.mem_univ k) hk
        · intro i W' _
          show utilityF S F i W' P ≤ utilityF S F i W0m P
          rw [hU, hU]
          have h1 := KL i (fun l => W0 l i) (fun l => W' l i)
          have h2 := hq0 ((fun l => W' l i) - fun l => W0 l i)
          have hγ := S.γ_pos i
          have hs : ∑ j, g i (fun l => W0 l i) j * (W' j i - W0 j i)
              = ∑ j, W' j i * P j i - ∑ j, W0m j i * P j i := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun j _ => by simp only [P, W0m, of_apply]; ring
          have h3 : (fun j => W0m j i) = fun l => W0 l i := rfl
          rw [h3]
          nlinarith
      refine ⟨(W0m, P), hstab, ?_⟩
      rintro ⟨W', P'⟩ h'
      obtain ⟨h1, h2⟩ := huniq W' P' W0m P h' hstab
      rw [h1, h2]
