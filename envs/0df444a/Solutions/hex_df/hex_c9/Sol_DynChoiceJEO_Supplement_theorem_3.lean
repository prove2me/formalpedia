-- Prove2me | solution 1 for DynChoiceJEO.Supplement.theorem_3
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T02:06:46.02376+00:00
-- url     : https://prove2.me/submissions/b408bdec-e515-478b-9a5c-98e3ff9c37c5

import Mathlib
import Definitions.hex_84.hex_38.Def_ModernOnlineLearning_OMD_Defs
import Definitions.hex_57.hex_02.Def_DynChoiceJEO_Supplement_weightedRegretAgainst
import Definitions.hex_6d.hex_91.Def_DynChoiceJEO_Supplement_IsDirectionalGradientOn

open DynChoiceJEO
open DynChoiceJEO.Supplement

/-- **Theorem 3 (corrected: `∇ω` is the directional derivative of `ω` along `Z`): online mirror
descent for convex losses.**
Ho-Nguyen & Kılınç-Karzan, *Dynamic Data-Driven Estimation of Non-Parametric Choice Models*,
arXiv:1702.05702v5, Theorem 3, p.15: "Suppose that Z satisfies Assumption 3(a,b), and that for all t ∈ [T],
h_t is convex and that Assumption 2 holds for h_t. Given the weight sequence {θ_t}_{t∈[T]},
compute z_1 ∈ arg min_{z∈Z} ω(z), z_{t+1} = arg min_{z∈Z} {⟨γθ_t∇h_t(z_t) − ∇ω(z_t), z⟩ + ω(z)},
where γ = √(2Ω/(G² ∑_{t∈[T]} θ_t²)). Then (1/Θ_T) ∑ θ_t h_t(z_t) − min_{z∈Z} (1/Θ_T) ∑ θ_t h_t(z)
≤ √(2ΩG² ∑_{t∈[T]} (θ_t/Θ_T)²). Furthermore, when θ_t = 1, the upper bound on regret becomes
√(2ΩG²/T)."
Assumption 2, p.15: "There exists a G < ∞ such that for any z ∈ Z, ‖∇h(z)‖_* ≤ G."
Assumption 3, p.15: "There exists a convex function ω : Z → ℝ satisfying: (a) for any z,z′ ∈ Z,
⟨∇ω(z) − ∇ω(z′), z − z′⟩ ≥ ‖z − z′‖²; and (b) there exists Ω > 0 such that
for any z,z′ ∈ Z, ω(z) − ω(z′) ≤ Ω."

**Correction** The paper lets `∇ω(z)` be any subgradient (p.6). The statement is then false:
on `Z = [-1,1]` take `ω(z) = z²/2 + |z|`, `∇ω(0) = -1`, `h_t(z) = -z`, `θ_t = 1`, `T = 4`; every
`z_t` is `0` and the regret `1` exceeds `√3/2`. The hypothesis `hgω` repairs this by requiring
`∇ω(z)` to give the one-sided derivative of `ω` along `Z`, as a gradient does. It excludes `ω`
with a kink where the selection is not this derivative. For convex `ω` it implies that `∇ω(z)`
is a subgradient on `Z`.

**Formalization Note** `Z` lives in a finite-dimensional real normed space `E` with an arbitrary norm. A
(sub)gradient is a continuous linear functional, `⟨g, v⟩` is `g v`, and `‖g‖_*` is the operator
norm `sup {g v : ‖v‖ ≤ 1}` (the paper's p.6 prints "min" and "‖x‖ ≤ 1", a misprint). Functions on
`Z` are total functions on `E` of which only the values on `Z` are used. Rounds are `t = 1, …, T`
(index `0` unused); each argmin is membership in `Z` plus `IsMinOn`, with no uniqueness, and only
`z_1, …, z_T` are constrained. The regret bound is stated against every comparator `u ∈ Z`, which
is the bound on (14). The losses are arbitrary, so they may depend on the iterates.
`G > 0` and `Θ_T > 0` only exclude the cases where `γ` or the averages are undefined. Convexity of
`Z` is part of `ConvexOn ℝ Z ω`. -/
theorem solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (Z : Set E) (ω : E → ℝ) (hω : ConvexOn ℝ Z ω) (gω : E → E →L[ℝ] ℝ)
    (hgω : IsDirectionalGradientOn Z ω gω)
    (hωa : ∀ z ∈ Z, ∀ z' ∈ Z, ‖z - z'‖ ^ 2 ≤ (gω z - gω z') (z - z'))
    (Ω : ℝ) (hΩ : 0 < Ω) (hωb : ∀ z ∈ Z, ∀ z' ∈ Z, ω z - ω z' ≤ Ω)
    (T : ℕ) (θ : ℕ → ℝ) (hθ : ∀ t ∈ Finset.Icc 1 T, 0 ≤ θ t)
    (hΘ : 0 < ∑ t ∈ Finset.Icc 1 T, θ t)
    (h : ℕ → E → ℝ) (hconvex : ∀ t ∈ Finset.Icc 1 T, ConvexOn ℝ Z (h t))
    (gh : ℕ → E → E →L[ℝ] ℝ)
    (hgh : ∀ t ∈ Finset.Icc 1 T, ∀ w ∈ Z,
      ModernOnlineLearning.OMD.IsSubgradientOn Z (h t) w (gh t w))
    (G : ℝ) (hG : 0 < G) (hghG : ∀ t ∈ Finset.Icc 1 T, ∀ w ∈ Z, ‖gh t w‖ ≤ G)
    (z : ℕ → E) (hz : ∀ t ∈ Finset.Icc 1 T, z t ∈ Z) (hz1 : IsMinOn ω Z (z 1))
    (hstep : ∀ t ∈ Finset.Ico 1 T,
      IsMinOn
        (fun w => ((Real.sqrt (2 * Ω / (G ^ 2 * ∑ s ∈ Finset.Icc 1 T, θ s ^ 2)) * θ t) • gh t (z t)
            - gω (z t)) w + ω w)
        Z (z (t + 1))) :
    (∀ u ∈ Z, weightedRegretAgainst T θ h z u ≤
        Real.sqrt (2 * Ω * G ^ 2 *
          ∑ t ∈ Finset.Icc 1 T, (θ t / ∑ s ∈ Finset.Icc 1 T, θ s) ^ 2)) ∧
      ((∀ t ∈ Finset.Icc 1 T, θ t = 1) →
        ∀ u ∈ Z, weightedRegretAgainst T θ h z u ≤ Real.sqrt (2 * Ω * G ^ 2 / T)) := by
          have key : ∀ (f : ℝ → ℝ) (f' : ℝ), HasDerivWithinAt f f' (Set.Icc 0 1) 0 →
              (∀ s ∈ Set.Icc (0:ℝ) 1, f 0 ≤ f s) → 0 ≤ f' := by
            intro f f' hf hmin
            have hlm : IsLocalMinOn f (Set.Icc 0 1) 0 :=
              Filter.eventually_of_mem self_mem_nhdsWithin (fun s hs => hmin s hs)
            have h1 : (1:ℝ) ∈ posTangentConeAt (Set.Icc (0:ℝ) 1) 0 := by
              apply mem_posTangentConeAt_of_segment_subset
              rw [zero_add, segment_eq_Icc (by norm_num)]
            have := hlm.hasFDerivWithinAt_nonneg hf.hasFDerivWithinAt h1
            simpa using this
          have hZc : Convex ℝ Z := hω.1
          -- subgradient
          have hsub : ∀ w ∈ Z, ∀ x ∈ Z, ω w + gω w (x - w) ≤ ω x := by
            intro w hw x hx
            have hd := hgω w hw x hx
            have hd2 : HasDerivWithinAt (fun s : ℝ => (s * (ω x - ω w)) - ω (w + s • (x - w)))
                ((1 * (ω x - ω w)) - gω w (x - w)) (Set.Icc 0 1) 0 :=
              ((hasDerivAt_id (0:ℝ)).mul_const _).hasDerivWithinAt.sub hd
            have := key _ _ hd2 ?_
            · linarith
            intro s hs
            simp only [zero_smul, add_zero, zero_mul, sub_zero]
            have hc := hω.2 hw hx (show 0 ≤ 1 - s by linarith [hs.2]) hs.1 (by ring)
            have : (1 - s) • w + s • x = w + s • (x - w) := by
              rw [smul_sub, sub_smul, one_smul]; abel
            rw [this, smul_eq_mul, smul_eq_mul] at hc
            nlinarith
          -- optimality
          have hopt : ∀ (L : E →L[ℝ] ℝ) (y : E), y ∈ Z → IsMinOn (fun w => L w + ω w) Z y →
              ∀ u ∈ Z, 0 ≤ L (u - y) + gω y (u - y) := by
            intro L y hy hmin u hu
            have hd := hgω y hy u hu
            have hL : HasDerivWithinAt (fun s : ℝ => L (y + s • (u - y))) (L (u - y)) (Set.Icc 0 1) 0 := by
              have : (fun s : ℝ => L (y + s • (u - y))) = fun s => L y + s * L (u - y) := by
                funext s; simp
              rw [this]
              simpa using (((hasDerivAt_id (0:ℝ)).mul_const (L (u - y))).const_add (L y)).hasDerivWithinAt
            apply key _ _ (hL.add hd)
            intro s hs
            show L (y + (0:ℝ) • (u - y)) + ω (y + (0:ℝ) • (u - y)) ≤ L (y + s • (u - y)) + ω (y + s • (u - y))
            rw [zero_smul, add_zero]
            exact hmin (hZc.add_smul_sub_mem hy hu hs)
          have hsc : ∀ x ∈ Z, ∀ y ∈ Z, ‖x - y‖ ^ 2 / 2 ≤ ω x - ω y - gω y (x - y) := by
            intro x hx y hy
            set c := ‖x - y‖ ^ 2 with hc
            set G0 := gω y (x - y) with hG0
            have hc0 : 0 ≤ c := by positivity
            have hpZ : ∀ s ∈ Set.Icc (0:ℝ) 1, y + s • (x - y) ∈ Z := fun s hs => hZc.add_smul_sub_mem hy hx hs
            have hst : ∀ s r : ℝ, 0 ≤ s → 0 ≤ r → s + r ≤ 1 →
                ω (y + s • (x - y)) + r * G0 + r * s * c ≤ ω (y + (s + r) • (x - y)) := by
              intro s r hs hr hsr
              have h1 := hsub _ (hpZ s ⟨hs, by linarith⟩) _ (hpZ (s + r) ⟨by linarith, hsr⟩)
              have e1 : y + (s + r) • (x - y) - (y + s • (x - y)) = r • (x - y) := by
                rw [add_smul]; abel
              rw [e1, map_smul, smul_eq_mul] at h1
              have h2 := hωa _ (hpZ s ⟨hs, by linarith⟩) y hy
              have e2 : y + s • (x - y) - y = s • (x - y) := by abel
              rw [e2, map_smul, smul_eq_mul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
                ContinuousLinearMap.sub_apply] at h2
              have h3 : G0 + s * c ≤ gω (y + s • (x - y)) (x - y) := by
                rcases eq_or_lt_of_le hs with h0 | hpos
                · subst h0; simp [hG0]
                · have : s * (s * c) ≤ s * (gω (y + s • (x - y)) (x - y) - G0) := by
                    rw [hG0]; nlinarith
                  have := le_of_mul_le_mul_left this hpos
                  linarith
              nlinarith
            have hn : ∀ n : ℕ, 1 ≤ n → ω y + G0 + ((n:ℝ) - 1) / (2 * n) * c ≤ ω x := by
              intro n hn1
              have hnpos : (0:ℝ) < n := by exact_mod_cast hn1
              have hind : ∀ m : ℕ, m ≤ n → ω y + (m / n) * G0 + ((m:ℝ) * ((m:ℝ) - 1) / (2 * (n:ℝ) ^ 2)) * c
                  ≤ ω (y + ((m:ℝ) / n) • (x - y)) := by
                intro m
                induction m with
                | zero => intro _; simp
                | succ m ih =>
                  intro hm
                  have hm' : m ≤ n := by omega
                  have hmr : ((m:ℝ) + 1) ≤ n := by exact_mod_cast hm
                  have ih := ih hm'
                  have := hst ((m:ℝ) / n) (1 / n) (by positivity) (by positivity)
                    (by rw [← add_div, div_le_one hnpos]; exact hmr)
                  have e : ((m:ℝ) / n + 1 / n) = ((m + 1 : ℕ) : ℝ) / n := by push_cast; ring
                  rw [e] at this
                  have e2 : ((((m + 1 : ℕ) : ℝ)) * (((m + 1 : ℕ) : ℝ) - 1) / (2 * (n:ℝ) ^ 2)) * c
                      = ((m:ℝ) * ((m:ℝ) - 1) / (2 * (n:ℝ) ^ 2)) * c + 1 / n * (m / n) * c := by
                    push_cast; field_simp; ring
                  have e3 : (((m + 1 : ℕ) : ℝ) / n) * G0 = (m / n) * G0 + 1 / n * G0 := by
                    push_cast; ring
                  rw [e2, e3]
                  linarith
              have := hind n le_rfl
              rw [div_self hnpos.ne', one_smul, add_sub_cancel] at this
              have e : ((n:ℝ) * ((n:ℝ) - 1) / (2 * (n:ℝ) ^ 2)) = ((n:ℝ) - 1) / (2 * n) := by
                field_simp
              rw [e, one_mul] at this
              exact this
            by_contra hcon
            push_neg at hcon
            obtain ⟨n, hn'⟩ := exists_nat_gt (c / (2 * (c / 2 - (ω x - ω y - G0))))
            have hε : 0 < c / 2 - (ω x - ω y - G0) := by linarith
            have hn1 : 1 ≤ n := by
              have : (0:ℝ) < n := lt_of_le_of_lt (by positivity) hn'
              exact_mod_cast this
            have := hn n hn1
            have hnpos : (0:ℝ) < n := by exact_mod_cast hn1
            rw [div_lt_iff₀ (by positivity)] at hn'
            have e : ((n:ℝ) - 1) / (2 * n) * c = c / 2 - c / (2 * n) := by field_simp
            rw [e] at this
            have : c / (2 * n) * (2 * n) = c := by field_simp
            nlinarith
          have hT : 1 ≤ T := by
            rcases Nat.eq_zero_or_pos T with h0 | h0
            · subst h0; simp at hΘ
            · exact h0
          have hIcc : ∀ f : ℕ → ℝ, ∑ t ∈ Finset.Icc 1 T, f t = ∑ t ∈ Finset.Ico 1 T, f t + f T := by
            intro f
            rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_succ_top hT]
          set S2 := ∑ s ∈ Finset.Icc 1 T, θ s ^ 2 with hS2def
          set Θ := ∑ s ∈ Finset.Icc 1 T, θ s with hΘdef
          have hS2 : 0 < S2 := by
            obtain ⟨t, ht, hpos⟩ := Finset.exists_lt_of_sum_lt (s := Finset.Icc 1 T) (f := fun _ => (0:ℝ))
              (g := θ) (by simpa using hΘ)
            have := Finset.single_le_sum (f := fun s => θ s ^ 2) (fun i _ => sq_nonneg (θ i)) ht
            nlinarith
          set γ := Real.sqrt (2 * Ω / (G ^ 2 * S2)) with hγdef
          have hγ : 0 < γ := Real.sqrt_pos.mpr (by positivity)
          have hγ2 : γ ^ 2 * G ^ 2 * S2 = 2 * Ω := by
            rw [hγdef, Real.sq_sqrt (by positivity)]; field_simp
          have hz1Z : z 1 ∈ Z := hz 1 (Finset.mem_Icc.mpr ⟨le_rfl, hT⟩)
          have hglG : ∀ t ∈ Finset.Icc 1 T, ∀ v : E, gh t (z t) v ≤ G * ‖v‖ := by
            intro t ht v
            calc gh t (z t) v ≤ ‖gh t (z t) v‖ := le_abs_self _
              _ ≤ ‖gh t (z t)‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
              _ ≤ G * ‖v‖ := mul_le_mul_of_nonneg_right (hghG t ht _ (hz t ht)) (norm_nonneg _)
          have main : ∀ u ∈ Z, γ * ∑ t ∈ Finset.Icc 1 T, θ t * (h t (z t) - h t u) ≤ 2 * Ω := by
            intro u hu
            let D : E → E → ℝ := fun v w => ω v - ω w - gω w (v - w)
            let c : ℕ → ℝ := fun t => γ * θ t * gh t (z t) (z t - u)
            let q : ℕ → ℝ := fun t => (γ * θ t * G) ^ 2 / 2
            have hstep' : ∀ t ∈ Finset.Ico 1 T, c t ≤ D u (z t) - D u (z (t + 1)) + q t := by
              intro t ht
              have htI : t ∈ Finset.Icc 1 T := by
                simp only [Finset.mem_Ico, Finset.mem_Icc] at ht ⊢; omega
              have ht1I : t + 1 ∈ Finset.Icc 1 T := by
                simp only [Finset.mem_Ico, Finset.mem_Icc] at ht ⊢; omega
              have hzt := hz t htI
              have hzt1 := hz (t + 1) ht1I
              set a := γ * θ t with ha
              have ha0 : 0 ≤ a := mul_nonneg hγ.le (hθ t htI)
              have F4 := hopt _ _ hzt1 (hstep t ht) u hu
              simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, smul_eq_mul] at F4
              set N := ‖z t - z (t + 1)‖ with hN
              have F1 : a * gh t (z t) (z t - z (t + 1)) ≤ a * (G * N) :=
                mul_le_mul_of_nonneg_left (hglG t htI _) ha0
              have F2 : a * (G * N) ≤ (a * G) ^ 2 / 2 + N ^ 2 / 2 := by nlinarith [sq_nonneg (a * G - N)]
              have F3 := hsc _ hzt1 _ hzt
              rw [norm_sub_rev] at F3
              show a * gh t (z t) (z t - u) ≤ D u (z t) - D u (z (t + 1)) + (a * G) ^ 2 / 2
              simp only [D]
              simp only [map_sub] at F1 F3 F4 ⊢
              rw [mul_sub] at F1 F4 ⊢
              linarith
            have hlast : c T ≤ D u (z T) + q T := by
              have hTI : T ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨hT, le_rfl⟩
              have hzT := hz T hTI
              set a := γ * θ T with ha
              have ha0 : 0 ≤ a := mul_nonneg hγ.le (hθ T hTI)
              set N := ‖z T - u‖ with hN
              have F1 : a * gh T (z T) (z T - u) ≤ a * (G * N) :=
                mul_le_mul_of_nonneg_left (hglG T hTI _) ha0
              have F2 : a * (G * N) ≤ (a * G) ^ 2 / 2 + N ^ 2 / 2 := by nlinarith [sq_nonneg (a * G - N)]
              have F3 := hsc _ hu _ hzT
              rw [norm_sub_rev] at F3
              show a * gh T (z T) (z T - u) ≤ D u (z T) + (a * G) ^ 2 / 2
              linarith
            have htel : ∀ n, 1 ≤ n → n ≤ T →
                ∑ t ∈ Finset.Ico 1 n, c t ≤ D u (z 1) - D u (z n) + ∑ t ∈ Finset.Ico 1 n, q t := by
              intro n hn
              induction n, hn using Nat.le_induction with
              | base => intro _; simp
              | succ n hn ih =>
                intro hnT
                have ih := ih (by omega)
                rw [Finset.sum_Ico_succ_top hn, Finset.sum_Ico_succ_top hn]
                have := hstep' n (Finset.mem_Ico.mpr ⟨hn, by omega⟩)
                linarith
            have hsumc : ∑ t ∈ Finset.Icc 1 T, c t ≤ D u (z 1) + ∑ t ∈ Finset.Icc 1 T, q t := by
              rw [hIcc c, hIcc q]
              have := htel T hT le_rfl
              linarith
            have hq : ∑ t ∈ Finset.Icc 1 T, q t = γ ^ 2 * G ^ 2 / 2 * S2 := by
              rw [hS2def, Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro t _
              simp only [q]; ring
            have hD1 : D u (z 1) ≤ Ω := by
              have hm : IsMinOn (fun w => (0 : E →L[ℝ] ℝ) w + ω w) Z (z 1) := by
                simpa using hz1
              have := hopt 0 (z 1) hz1Z hm u hu
              have h2 := hωb u hu (z 1) hz1Z
              simp only [ContinuousLinearMap.zero_apply, zero_add] at this
              simp only [D]
              linarith
            have hcomp : γ * ∑ t ∈ Finset.Icc 1 T, θ t * (h t (z t) - h t u) ≤ ∑ t ∈ Finset.Icc 1 T, c t := by
              rw [Finset.mul_sum]
              apply Finset.sum_le_sum
              intro t ht
              have h1 := hgh t ht (z t) (hz t ht) u hu
              have e : gh t (z t) (u - z t) = - gh t (z t) (z t - u) := by
                rw [← map_neg, neg_sub]
              rw [e] at h1
              have h2 : θ t * (h t (z t) - h t u) ≤ θ t * gh t (z t) (z t - u) :=
                mul_le_mul_of_nonneg_left (by linarith) (hθ t ht)
              have h3 := mul_le_mul_of_nonneg_left h2 hγ.le
              simp only [c]
              linarith
            rw [hq] at hsumc
            nlinarith
          have part1 : ∀ u ∈ Z, weightedRegretAgainst T θ h z u ≤
              Real.sqrt (2 * Ω * G ^ 2 * ∑ t ∈ Finset.Icc 1 T, (θ t / Θ) ^ 2) := by
            intro u hu
            have hm := main u hu
            set P := ∑ t ∈ Finset.Icc 1 T, θ t * (h t (z t) - h t u) with hP
            have hreg : weightedRegretAgainst T θ h z u = Θ⁻¹ * P := by
              unfold weightedRegretAgainst
              rw [← mul_sub, ← Finset.sum_sub_distrib, hP]
              congr 1
              apply Finset.sum_congr rfl
              intro t _; ring
            have hsum : ∑ t ∈ Finset.Icc 1 T, (θ t / Θ) ^ 2 = S2 / Θ ^ 2 := by
              rw [hS2def, Finset.sum_div]
              apply Finset.sum_congr rfl
              intro t _; rw [div_pow]
            rw [hreg, hsum]
            rcases le_or_gt P 0 with hP0 | hP0
            · have : Θ⁻¹ * P ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hΘ.le) hP0
              exact le_trans this (Real.sqrt_nonneg _)
            · rw [Real.le_sqrt (by positivity) (by positivity)]
              have h1 : (γ * P) ^ 2 ≤ (2 * Ω) ^ 2 := pow_le_pow_left₀ (by positivity) hm 2
              have h2 : (γ * P) ^ 2 * (G ^ 2 * S2) ≤ (2 * Ω) ^ 2 * (G ^ 2 * S2) :=
                mul_le_mul_of_nonneg_right h1 (by positivity)
              have h3 : 2 * Ω * P ^ 2 ≤ 2 * Ω * (2 * Ω * G ^ 2 * S2) := by
                have e1 : (γ * P) ^ 2 * (G ^ 2 * S2) = (γ ^ 2 * G ^ 2 * S2) * P ^ 2 := by ring
                rw [e1, hγ2] at h2
                linarith
              have h4 : P ^ 2 ≤ 2 * Ω * G ^ 2 * S2 := le_of_mul_le_mul_left h3 (by positivity)
              rw [mul_pow, inv_pow, ← mul_div_assoc, inv_mul_eq_div]
              exact div_le_div_of_nonneg_right h4 (by positivity)
          refine ⟨part1, fun h1 u hu => ?_⟩
          have := part1 u hu
          have hΘT : Θ = T := by
            rw [hΘdef, Finset.sum_congr rfl h1]; simp
          have hsum : ∑ t ∈ Finset.Icc 1 T, (θ t / Θ) ^ 2 = 1 / T := by
            rw [Finset.sum_congr rfl (fun t ht => by rw [h1 t ht, hΘT])]
            have hTpos : (0:ℝ) < T := by exact_mod_cast hT
            simp
            field_simp
          rw [hsum] at this
          convert this using 2
          ring
