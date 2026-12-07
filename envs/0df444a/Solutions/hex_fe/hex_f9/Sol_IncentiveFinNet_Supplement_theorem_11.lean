-- Prove2me | solution 1 for IncentiveFinNet.Supplement.theorem_11
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T02:14:01.525283+00:00
-- url     : https://prove2.me/submissions/06e48755-dfbe-4e4f-ab70-5f3e9eff4070

import Mathlib
import Definitions.hex_d1.hex_f0.Def_IncentiveFinNet_Supplement_sampleCov

open Matrix Filter Topology MeasureTheory ProbabilityTheory

open IncentiveFinNet
open IncentiveFinNet.Supplement

/-- **Theorem 11**, Jalan, Chakrabarti, Sarkar, arXiv:2212.06808v3, A.10, p.44: "Under the setting
of Theorem 5, with probability at least `1 − e^{−Ω(n)}`, we have `‖Σ̂_i − Σ‖ = o(1)` for all
`i ∈ [n]`."

Stated uniformly: for every bound `C` there are `c > 0`, a sequence `ε_n → 0` and a threshold `N`
such that for every `n ≥ N` and every `Σ ≻ 0` with `‖Σ‖, ‖Σ⁻¹‖ ≤ C`, with `m = ⌈n ln n⌉` samples
per agent drawn independently from `N(0, Σ)` (Theorem 5, p.16), the probability that
`‖Σ̂_i − Σ‖ ≤ ε_n` for all `i ∈ [n]` is at least `1 − exp(−c n)`.

**Formalization Note**
* The setting of Theorem 5 (p.16): `‖Σ‖, ‖Σ⁻¹‖ = O(1)` (a bound `C` uniform in `n`), `m = ⌈n ln n⌉`,
  independent `N(0, Σ)` samples, the sample covariances `Σ̂_i` (`sampleCov`). The bounds on `Γ` and
  "all edges are allowed" are also part of that setting, but `Γ` and the edges do not occur in the
  claim, so they are omitted.
* `o(1)` and `Ω(n)` depend only on `C`; `‖·‖` is the spectral norm `opNorm2`. -/
theorem solution :
    ∀ C : ℝ, ∃ c : ℝ, 0 < c ∧ ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∃ N : ℕ, ∀ n ≥ N,
      ∀ Sig : Matrix (Fin n) (Fin n) ℝ, Sig.PosDef → opNorm2 Sig ≤ C → opNorm2 Sig⁻¹ ≤ C →
        1 - Real.exp (-(c * n)) ≤
          (dataLaw n (sampleSize n) Sig
            {x | ∀ i, opNorm2 (sampleCov (x i) - Sig) ≤ ε n}).toReal := by
              have hmgf2 : ∀ (v : NNReal) (l : ℝ), 0 < (v:ℝ) → 2 * l * v < 1 →
                  Integrable (fun y => Real.exp (l * y^2)) (gaussianReal 0 v) ∧
                  ∫ y, Real.exp (l * y^2) ∂(gaussianReal 0 v) = 1 / Real.sqrt (1 - 2 * l * v) := by
                intro v l hv hlv
                have hv0 : v ≠ 0 := by
                  intro h; rw [h] at hv; simp at hv
                set b : ℝ := 1 / (2 * v) - l with hb_def
                have hb : 0 < b := by
                  rw [hb_def, sub_pos, lt_div_iff₀ (by positivity)]; linarith
                have hpt : ∀ x : ℝ, gaussianPDFReal 0 v x • Real.exp (l * x ^ 2)
                    = (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-b * x ^ 2) := by
                  intro x
                  rw [gaussianPDFReal_def, smul_eq_mul, mul_assoc, ← Real.exp_add]
                  congr 2
                  rw [hb_def]; field_simp; ring
                refine ⟨?_, ?_⟩
                · rw [gaussianReal_of_var_ne_zero 0 hv0,
                    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
                      (Eventually.of_forall fun _ => gaussianPDF_lt_top)]
                  simp_rw [toReal_gaussianPDF, hpt]
                  exact (integrable_exp_neg_mul_sq hb).const_mul _
                · rw [integral_gaussianReal_eq_integral_smul hv0]
                  simp_rw [hpt]
                  rw [integral_const_mul, integral_gaussian]
                  have h1 : Real.pi / b = (2 * Real.pi * v) / (1 - 2 * l * v) := by
                    rw [hb_def]; field_simp
                  have h2 : 0 < 1 - 2 * l * v := by linarith
                  rw [h1, Real.sqrt_div' _ h2.le]
                  have h3 : 0 < Real.sqrt (2 * Real.pi * v) := Real.sqrt_pos.mpr (by positivity)
                  field_simp
              have hchern : ∀ (m : ℕ) (μ : Measure ℝ) [IsProbabilityMeasure μ] (f : ℝ → ℝ) (t a : ℝ),
                  Measurable f → 0 ≤ t → Integrable (fun y => Real.exp (t * f y)) μ →
                  (Measure.pi (fun _ : Fin m => μ) {y | a ≤ ∑ k, f (y k)}).toReal ≤
                    Real.exp (-t * a) * (∫ y, Real.exp (t * f y) ∂μ) ^ m := by
                intro m μ _ f t a hf ht hint
                have hprod : ∀ y : Fin m → ℝ, Real.exp (t * ∑ k, f (y k)) = ∏ k, Real.exp (t * f (y k)) := by
                  intro y; rw [Finset.mul_sum, Real.exp_sum]
                have hint' : Integrable (fun y : Fin m → ℝ => Real.exp (t * ∑ k, f (y k)))
                    (Measure.pi (fun _ : Fin m => μ)) := by
                  simp_rw [hprod]
                  exact Integrable.fintype_prod (f := fun _ y => Real.exp (t * f y)) (fun _ => hint)
                have key := measure_ge_le_exp_mul_mgf (X := fun y : Fin m → ℝ => ∑ k, f (y k))
                  (μ := Measure.pi (fun _ : Fin m => μ)) a ht hint'
                have hmgf : mgf (fun y : Fin m → ℝ => ∑ k, f (y k)) (Measure.pi (fun _ : Fin m => μ)) t
                    = (∫ y, Real.exp (t * f y) ∂μ) ^ m := by
                  rw [mgf]
                  simp_rw [hprod]
                  rw [integral_fintype_prod_eq_pow (fun y => Real.exp (t * f y)), Fintype.card_fin]
                rw [hmgf] at key
                exact key
              have hscal : ∀ (m : ℕ) (s : NNReal) (u : ℝ), 2 ≤ m → 0 < (s:ℝ) → 0 < u → u ≤ 1 →
                  (Measure.pi (fun _ : Fin m => gaussianReal 0 s)
                    {y | (s:ℝ) * (1/((m:ℝ)-1) + 4*u) < |((m:ℝ)-1)⁻¹ * ∑ k, (y k - (m:ℝ)⁻¹ * ∑ j, y j)^2 - s|}).toReal
                    ≤ 4 * Real.exp (-((m:ℝ) * u^2 / 16)) := by
                intro m s u hm hs hu hu1
                set P := Measure.pi (fun _ : Fin m => gaussianReal 0 s) with hP
                have hmR : (2:ℝ) ≤ m := by exact_mod_cast hm
                set A1 := {y : Fin m → ℝ | (m:ℝ) * s * (1 + u) ≤ ∑ k, (fun z : ℝ => z^2) (y k)}
                set A2 := {y : Fin m → ℝ | -((m:ℝ) * s * (1 - u)) ≤ ∑ k, (fun z : ℝ => -z^2) (y k)}
                set A3 := {y : Fin m → ℝ | (m:ℝ) * Real.sqrt (s * u) ≤ ∑ k, (fun z : ℝ => z) (y k)}
                set A4 := {y : Fin m → ℝ | (m:ℝ) * Real.sqrt (s * u) ≤ ∑ k, (fun z : ℝ => -z) (y k)}
                -- deterministic inclusion
                have hsub : {y : Fin m → ℝ | (s:ℝ) * (1/((m:ℝ)-1) + 4*u) <
                    |((m:ℝ)-1)⁻¹ * ∑ k, (y k - (m:ℝ)⁻¹ * ∑ j, y j)^2 - s|} ⊆ ((A1 ∪ A2) ∪ A3) ∪ A4 := by
                  intro y hy
                  simp only [Set.mem_setOf_eq] at hy
                  by_contra hcon
                  simp only [Set.mem_union, Set.mem_setOf_eq, A1, A2, A3, A4, not_or, not_le] at hcon
                  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hcon
                  set S2 := ∑ k, y k ^ 2
                  set S1 := ∑ k, y k
                  have hS4 : ∑ k, -(y k) = -S1 := by simp [S1, Finset.sum_neg_distrib]
                  have hS2n : ∑ k, -(y k)^2 = -S2 := by simp [S2, Finset.sum_neg_distrib]
                  rw [hS4] at h4
                  rw [hS2n] at h2
                  have hm0 : (0:ℝ) < m := by linarith
                  have hiden : ∑ k, (y k - (m:ℝ)⁻¹ * S1)^2 = S2 - S1^2 / m := by
                    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_pow]
                    rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                      nsmul_eq_mul]
                    field_simp
                    ring
                  rw [hiden] at hy
                  have hsq : S1^2 < (m:ℝ)^2 * (s * u) := by
                    have hsu : 0 ≤ (s:ℝ) * u := mul_nonneg hs.le hu.le
                    have habs : |S1| < m * Real.sqrt (s * u) := abs_lt.2 ⟨by linarith, by linarith⟩
                    calc S1^2 < (m * Real.sqrt (s*u))^2 := sq_lt_sq' (abs_lt.1 habs).1 (abs_lt.1 habs).2
                      _ = (m:ℝ)^2 * (s*u) := by rw [mul_pow, Real.sq_sqrt hsu]
                  have hS1nn : 0 ≤ S1^2 / m := div_nonneg (sq_nonneg _) hm0.le
                  have hS1le : S1^2 / m ≤ m * (s * u) := by
                    rw [div_le_iff₀ hm0]; linear_combination hsq
                  have hm1 : (0:ℝ) < m - 1 := by linarith
                  set Q := ((m:ℝ)-1)⁻¹ * (S2 - S1^2/m)
                  have hQ : Q - s = (S2 - S1^2/m - (m-1)*s) / (m-1) := by
                    simp only [Q]; field_simp
                  have hnum : |S2 - S1^2/m - (m-1)*s| ≤ s + 2 * m * s * u := by
                    have hmsu : 0 ≤ (m:ℝ) * (s * u) := mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hs.le hu.le)
                    rw [abs_le]; constructor
                    · linear_combination h2 + hS1le + 2 * hs
                    · linear_combination h1 + hS1nn + hmsu
                  have : |Q - s| ≤ (s:ℝ) * (1/((m:ℝ)-1) + 4*u) := by
                    rw [hQ, abs_div, abs_of_pos hm1, div_le_iff₀ hm1]
                    have : (m:ℝ) ≤ 2 * (m - 1) := by linarith
                    have e : (s:ℝ) * (1/((m:ℝ)-1) + 4*u) * (m-1) = s + 4 * u * s * (m-1) := by
                      field_simp
                    have hk := mul_le_mul_of_nonneg_left hmR (le_of_lt (mul_pos hs hu))
                    rw [e]; linear_combination hnum + 2 * hk
                  linarith
                have hpow : ∀ (α β b : ℝ), 0 ≤ b → b ≤ Real.exp β → Real.exp α * b^m ≤ Real.exp (α + m*β) := by
                  intro α β b hb hbb
                  rw [Real.exp_add, Real.exp_nat_mul]
                  gcongr
                have hg := (inferInstance : IsProbabilityMeasure (gaussianReal 0 s))
                have hsR : (s:ℝ) ≠ 0 := hs.ne'
                -- bound 1
                have hb1 : (P A1).toReal ≤ Real.exp (-((m:ℝ) * u^2 / 16)) := by
                  have hl : 2 * (u / (8 * s)) * (s:ℝ) < 1 := by
                    have : 2 * (u / (8 * s)) * (s:ℝ) = u / 4 := by field_simp; ring
                    rw [this]; linarith
                  obtain ⟨hint, hval⟩ := hmgf2 s (u / (8 * s)) hs hl
                  have h := hchern m (gaussianReal 0 s) (fun z => z^2) (u / (8 * s)) ((m:ℝ) * s * (1 + u))
                    (by fun_prop) (div_nonneg hu.le (by linarith)) hint
                  refine h.trans ?_
                  rw [hval]
                  have e1 : 1 - 2 * (u / (8 * s)) * (s:ℝ) = 1 - u/4 := by field_simp; ring
                  rw [e1]
                  have hx0 : 0 < 1 - u/4 := by linarith
                  have hbase : 1 / Real.sqrt (1 - u/4) ≤ Real.exp (u/8 + u^2/16) := by
                    have hsq : 0 < Real.sqrt (1 - u/4) := Real.sqrt_pos.2 hx0
                    rw [div_le_iff₀ hsq]
                    have h2 : 1 ≤ (Real.exp (u/8 + u^2/16) * Real.sqrt (1 - u/4))^2 := by
                      rw [mul_pow, Real.sq_sqrt hx0.le, ← Real.exp_nat_mul]
                      have := Real.add_one_le_exp ((2:ℕ) * (u/8 + u^2/16))
                      push_cast at this ⊢
                      have hA := mul_le_mul_of_nonneg_left this hx0.le
                      have hp : 0 ≤ u^2 * (2 - u) := mul_nonneg (sq_nonneg u) (by linarith)
                      linear_combination hA + (1/32 : ℝ) * hp
                    exact (one_le_pow_iff_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)) two_ne_zero).1 h2
                  refine (hpow _ _ _ (div_nonneg zero_le_one (Real.sqrt_nonneg _)) hbase).trans (le_of_eq ?_)
                  congr 1
                  field_simp
                  ring
                -- bound 2
                have hb2 : (P A2).toReal ≤ Real.exp (-((m:ℝ) * u^2 / 16)) := by
                  have hl : 2 * (-(u / (4 * s))) * (s:ℝ) < 1 := by
                    have : 2 * (-(u / (4 * s))) * (s:ℝ) = -(u / 2) := by field_simp; norm_num
                    rw [this]; linarith
                  obtain ⟨hint, hval⟩ := hmgf2 s (-(u / (4 * s))) hs hl
                  have hfun : (fun y : ℝ => Real.exp (u / (4 * s) * (fun z : ℝ => -z^2) y)) =
                      fun y => Real.exp (-(u / (4 * s)) * y^2) := by funext y; ring_nf
                  have h := hchern m (gaussianReal 0 s) (fun z => -z^2) (u / (4 * s)) (-((m:ℝ) * s * (1 - u)))
                    (by fun_prop) (div_nonneg hu.le (by linarith)) (by rw [hfun]; exact hint)
                  refine h.trans ?_
                  rw [hfun, hval]
                  have e1 : 1 - 2 * (-(u / (4 * s))) * (s:ℝ) = 1 + u/2 := by field_simp; ring
                  rw [e1]
                  have hx0 : 0 < 1 + u/2 := by linarith
                  have hbase : 1 / Real.sqrt (1 + u/2) ≤ Real.exp (-(u/4) + u^2/8) := by
                    have hsq : 0 < Real.sqrt (1 + u/2) := Real.sqrt_pos.2 hx0
                    rw [div_le_iff₀ hsq]
                    have h2 : 1 ≤ (Real.exp (-(u/4) + u^2/8) * Real.sqrt (1 + u/2))^2 := by
                      rw [mul_pow, Real.sq_sqrt hx0.le, ← Real.exp_nat_mul]
                      have := Real.add_one_le_exp ((2:ℕ) * (-(u/4) + u^2/8))
                      push_cast at this ⊢
                      have hA := mul_le_mul_of_nonneg_left this hx0.le
                      have hp : 0 ≤ u^3 := pow_nonneg hu.le 3
                      linear_combination hA + (1/8 : ℝ) * hp
                    exact (one_le_pow_iff_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)) two_ne_zero).1 h2
                  refine (hpow _ _ _ (div_nonneg zero_le_one (Real.sqrt_nonneg _)) hbase).trans ?_
                  apply Real.exp_le_exp.2
                  have : u / (4 * s) * (m * s * (1 - u)) = m * u * (1 - u) / 4 := by field_simp
                  rw [neg_mul, mul_neg, neg_neg, this]
                  have hmu : (0:ℝ) ≤ m * u^2 := mul_nonneg (Nat.cast_nonneg _) (sq_nonneg u)
                  linear_combination (1/16 : ℝ) * hmu
                -- linear bounds
                have hmgf1 : ∀ t : ℝ, ∫ y, Real.exp (t * y) ∂(gaussianReal 0 s) = Real.exp (s * t^2 / 2) := by
                  intro t
                  have := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := s)) t
                  simpa [mgf] using this
                have hsu : 0 < (s:ℝ) * u := mul_pos hs hu
                set t0 := Real.sqrt u / Real.sqrt s with ht0
                have ht0nn : 0 ≤ t0 := div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
                have ht0a : t0 * ((m:ℝ) * Real.sqrt (s * u)) = m * u := by
                  rw [ht0, Real.sqrt_mul hs.le]
                  have h1 : 0 < Real.sqrt (s:ℝ) := Real.sqrt_pos.2 hs
                  field_simp
                  rw [Real.sq_sqrt hu.le]
                have ht0s : (s:ℝ) * t0^2 / 2 = u / 2 := by
                  rw [ht0, div_pow, Real.sq_sqrt hu.le, Real.sq_sqrt hs.le]; field_simp
                have hlin : -(t0 * ((m:ℝ) * Real.sqrt (s * u))) + m * ((s:ℝ) * t0^2 / 2) ≤ -((m:ℝ) * u^2 / 16) := by
                  rw [ht0a, ht0s]
                  have h1 : (0:ℝ) ≤ m * (u * (1 - u)) := mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hu.le (by linarith))
                  have h2 : (0:ℝ) ≤ m * u := mul_nonneg (Nat.cast_nonneg _) hu.le
                  linear_combination (1/16 : ℝ) * h1 + (7/16 : ℝ) * h2
                have hb3 : (P A3).toReal ≤ Real.exp (-((m:ℝ) * u^2 / 16)) := by
                  have h := hchern m (gaussianReal 0 s) (fun z => z) t0 ((m:ℝ) * Real.sqrt (s * u))
                    (by fun_prop) ht0nn (integrable_exp_mul_gaussianReal t0)
                  refine h.trans ?_
                  rw [hmgf1]
                  refine (hpow _ _ _ (Real.exp_pos _).le le_rfl).trans ?_
                  exact Real.exp_le_exp.2 (by rw [neg_mul]; exact hlin)
                have hb4 : (P A4).toReal ≤ Real.exp (-((m:ℝ) * u^2 / 16)) := by
                  have hfun : (fun y : ℝ => Real.exp (t0 * (fun z : ℝ => -z) y)) =
                      fun y => Real.exp ((-t0) * y) := by funext y; ring_nf
                  have h := hchern m (gaussianReal 0 s) (fun z => -z) t0 ((m:ℝ) * Real.sqrt (s * u))
                    (by fun_prop) ht0nn (by rw [hfun]; exact integrable_exp_mul_gaussianReal (-t0))
                  refine h.trans ?_
                  rw [hfun, hmgf1, neg_sq]
                  refine (hpow _ _ _ (Real.exp_pos _).le le_rfl).trans ?_
                  exact Real.exp_le_exp.2 (by rw [neg_mul]; exact hlin)
                have hmeas : P.real {y : Fin m → ℝ | (s:ℝ) * (1/((m:ℝ)-1) + 4*u) <
                    |((m:ℝ)-1)⁻¹ * ∑ k, (y k - (m:ℝ)⁻¹ * ∑ j, y j)^2 - s|} ≤
                    P.real A1 + P.real A2 + P.real A3 + P.real A4 := by
                  refine (measureReal_mono hsub).trans ?_
                  refine (measureReal_union_le _ _).trans ?_
                  gcongr
                  refine (measureReal_union_le _ _).trans ?_
                  gcongr
                  exact measureReal_union_le _ _
                simp only [measureReal_def] at hmeas
                linarith
              clear hmgf2 hchern
              have hnet : ∀ n : ℕ, ∃ N : Finset (EuclideanSpace ℝ (Fin n)), (N.card : ℝ) ≤ 9 ^ n ∧
                  (∀ v ∈ N, ‖v‖ = 1) ∧ ∀ w : EuclideanSpace ℝ (Fin n), ‖w‖ = 1 → ∃ v ∈ N, ‖w - v‖ ≤ 1/4 := by
                intro n
                set P : Finset (EuclideanSpace ℝ (Fin n)) → Prop := fun T =>
                  (∀ v ∈ T, ‖v‖ = 1) ∧ ∀ v ∈ T, ∀ u ∈ T, v ≠ u → 1/4 < ‖v - u‖ with hP
                have bound : ∀ T, P T → (T.card : ℝ) ≤ 9 ^ n := by
                  intro T hT
                  rcases Nat.eq_zero_or_pos n with h0 | hpos
                  · subst h0
                    have : T = ∅ := by
                      rw [Finset.eq_empty_iff_forall_notMem]
                      intro v hv
                      have h1 := hT.1 v hv
                      have : v = 0 := Subsingleton.elim _ _
                      simp [this] at h1
                    simp [this]
                  · have : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
                      have : Nonempty (Fin n) := ⟨⟨0, hpos⟩⟩
                      infer_instance
                    have hfr : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
                    set μ := (volume : Measure (EuclideanSpace ℝ (Fin n)))
                    have hdisj : Set.PairwiseDisjoint (↑T : Set (EuclideanSpace ℝ (Fin n))) (fun v => Metric.ball v (1/8 : ℝ)) := by
                      intro v hv u hu hvu
                      rw [Function.onFun, Set.disjoint_left]
                      intro x hxv hxu
                      have h1 := hT.2 v hv u hu hvu
                      rw [Metric.mem_ball, dist_eq_norm] at hxv hxu
                      have : ‖v - u‖ ≤ ‖x - v‖ + ‖x - u‖ := by
                        calc ‖v - u‖ = ‖(x - u) - (x - v)‖ := by congr 1; abel
                          _ ≤ ‖x - u‖ + ‖x - v‖ := norm_sub_le _ _
                          _ = _ := add_comm _ _
                      linarith
                    have hsub : (⋃ v ∈ T, Metric.ball v (1/8 : ℝ)) ⊆ Metric.ball 0 (9/8) := by
                      intro x hx
                      simp only [Set.mem_iUnion, Metric.mem_ball, dist_eq_norm] at hx ⊢
                      obtain ⟨v, hv, hx⟩ := hx
                      have := hT.1 v hv
                      have : ‖x - 0‖ ≤ ‖x - v‖ + ‖v‖ := by
                        rw [sub_zero]; calc ‖x‖ = ‖(x - v) + v‖ := by rw [sub_add_cancel]
                          _ ≤ _ := norm_add_le _ _
                      linarith
                    have hmeas := measure_mono (μ := μ) hsub
                    rw [measure_biUnion_finset hdisj (fun _ _ => measurableSet_ball)] at hmeas
                    simp only [Measure.addHaar_ball μ _ (by norm_num : (0:ℝ) ≤ 1/8),
                      Measure.addHaar_ball μ _ (by norm_num : (0:ℝ) ≤ 9/8), hfr, Finset.sum_const,
                      nsmul_eq_mul] at hmeas
                    have hc0 : μ (Metric.ball 0 1) ≠ 0 := (Metric.measure_ball_pos μ _ one_pos).ne'
                    have hct : μ (Metric.ball 0 1) ≠ ⊤ := measure_ball_lt_top.ne
                    rw [← mul_assoc] at hmeas
                    have h2 := (ENNReal.mul_le_mul_iff_left hc0 hct).1 hmeas
                    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
                      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
                    have : (9:ℝ)^n = (9/8)^n / (1/8)^n := by
                      rw [← div_pow]; norm_num
                    rw [this, le_div_iff₀ (by positivity)]
                    exact h2
                by_contra hcon
                push Not at hcon
                have key : ∀ k : ℕ, ∃ T, P T ∧ T.card = k := by
                  intro k
                  induction k with
                  | zero => exact ⟨∅, by simp [hP], rfl⟩
                  | succ k ih =>
                    obtain ⟨T, hT, hk⟩ := ih
                    obtain ⟨w, hw, hfar⟩ := hcon T (bound T hT) hT.1
                    have hwT : w ∉ T := by
                      intro h
                      have := hfar w h
                      simp at this
                      linarith
                    refine ⟨insert w T, ⟨?_, ?_⟩, by rw [Finset.card_insert_of_notMem hwT, hk]⟩
                    · intro v hv
                      rw [Finset.mem_insert] at hv
                      rcases hv with rfl | hv
                      · exact hw
                      · exact hT.1 v hv
                    · intro v hv u hu hvu
                      rw [Finset.mem_insert] at hv hu
                      rcases hv with rfl | hv <;> rcases hu with rfl | hu
                      · exact absurd rfl hvu
                      · exact hfar u hu
                      · rw [norm_sub_rev]; exact hfar v hv
                      · exact hT.2 v hv u hu hvu
                obtain ⟨T, hT, hk⟩ := key (9 ^ n + 1)
                have := bound T hT
                rw [hk] at this
                push_cast at this
                linarith
              have htrans : ∀ (n m : ℕ) (Sig : Matrix (Fin n) (Fin n) ℝ), Sig.PosDef →
                  ∀ v : EuclideanSpace ℝ (Fin n), ∀ B : Set (Fin m → ℝ), MeasurableSet B →
                  Measure.pi (fun _ : Fin m => multivariateGaussian 0 Sig) {x | (fun k => inner ℝ v (x k)) ∈ B}
                    = Measure.pi (fun _ : Fin m => gaussianReal 0 (inner ℝ v (toEuclideanCLM (𝕜 := ℝ) Sig v)).toNNReal) B := by
                intro n m Sig hSig v B hB
                have hS : Sig.PosSemidef := hSig.posSemidef
                have hmp : MeasurePreserving (fun x : EuclideanSpace ℝ (Fin n) => inner ℝ v x)
                  (multivariateGaussian 0 Sig)
                  (gaussianReal 0 (inner ℝ v (toEuclideanCLM (𝕜 := ℝ) Sig v)).toNNReal) := by
                  refine ⟨by fun_prop, ?_⟩
                  have h1 : (fun x : EuclideanSpace ℝ (Fin n) => inner ℝ v x) = ⇑(innerSL ℝ v) := by
                    funext x; simp
                  rw [h1, IsGaussian.map_eq_gaussianReal,
                    ContinuousLinearMap.integral_comp_id_comm IsGaussian.integrable_id,
                    integral_id_multivariateGaussian]
                  have h2 : Var[⇑(innerSL ℝ v); multivariateGaussian 0 Sig]
                      = inner ℝ v (toEuclideanCLM (𝕜 := ℝ) Sig v) := by
                    rw [inner_toEuclideanCLM, ← covarianceBilin_multivariateGaussian hS,
                      covarianceBilin_self IsGaussian.memLp_two_id]
                    rfl
                  rw [map_zero, h2]
                exact (measurePreserving_pi _ _ (fun _ => hmp)).measure_preimage hB.nullMeasurableSet
              have hquad : ∀ (n m : ℕ) (x : Fin m → EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin n)),
                  inner ℝ v (toEuclideanCLM (𝕜 := ℝ) (sampleCov x) v) =
                    ((m:ℝ)-1)⁻¹ * ∑ k, (inner ℝ v (x k) - (m:ℝ)⁻¹ * ∑ j, inner ℝ v (x j))^2 := by
                intro n m x v
                rw [inner_toEuclideanCLM]
                simp only [sampleCov, smul_mulVec, dotProduct_smul, smul_eq_mul]
                congr 1
                rw [Matrix.sum_mulVec, dotProduct_sum]
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [Matrix.vecMulVec_mulVec, dotProduct_smul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
                have h1 : ∀ y : EuclideanSpace ℝ (Fin n), inner ℝ v y = ∑ a, v a * y a := by
                  intro y; simp [PiLp.inner_apply, mul_comm]
                have h2 : (fun a => x k a - (m:ℝ)⁻¹ * ∑ k, x k a) ⬝ᵥ v
                    = inner ℝ v (x k) - (m:ℝ)⁻¹ * ∑ j, inner ℝ v (x j) := by
                  simp only [h1, dotProduct, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
                  congr 1
                  · exact Finset.sum_congr rfl fun a _ => by ring
                  · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => by ring
                have h3 : (WithLp.ofLp v) ⬝ᵥ (fun a => x k a - (m:ℝ)⁻¹ * ∑ k, x k a)
                    = inner ℝ v (x k) - (m:ℝ)⁻¹ * ∑ j, inner ℝ v (x j) := by
                  rw [dotProduct_comm]; exact h2
                have h2' : (fun a => x k a - (m:ℝ)⁻¹ * ∑ k, x k a) ⬝ᵥ (WithLp.ofLp v)
                    = inner ℝ v (x k) - (m:ℝ)⁻¹ * ∑ j, inner ℝ v (x j) := h2
                rw [h3, h2']; ring
              have hnetnorm : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), A.IsHermitian →
                  ∀ (N : Finset (EuclideanSpace ℝ (Fin n))) (t : ℝ), 0 ≤ t →
                  (∀ w : EuclideanSpace ℝ (Fin n), ‖w‖ = 1 → ∃ v ∈ N, ‖w - v‖ ≤ 1/4) →
                  (∀ v ∈ N, ‖v‖ = 1) → (∀ v ∈ N, |inner ℝ v (toEuclideanCLM (𝕜 := ℝ) A v)| ≤ t) →
                  opNorm2 A ≤ 2 * t := by
                intro n A hA N t ht hcov hunit hN
                set T := toEuclideanCLM (𝕜 := ℝ) A with hT
                have hsym : (T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).IsSymmetric := by
                  have := (Matrix.isSymmetric_toEuclideanLin_iff (A := A)).2 hA
                  exact this
                have key : ∀ x, |T.rayleighQuotient x| ≤ t + ‖T‖ / 2 := by
                  intro x
                  by_cases hx : x = 0
                  · subst hx; simp; linarith [norm_nonneg T]
                  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
                  set w := (‖x‖⁻¹ : ℝ) • x with hw
                  have hw1 : ‖w‖ = 1 := by rw [hw, norm_smul]; simp [hxn.ne']
                  have hray : T.rayleighQuotient x = inner ℝ w (T w) := by
                    simp only [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply, hw,
                      map_smul, inner_smul_left, inner_smul_right, RCLike.re_to_real]
                    rw [real_inner_comm]
                    simp
                    field_simp
                  obtain ⟨v, hvN, hv⟩ := hcov w hw1
                  have h1 := hN v hvN
                  have hv1 := hunit v hvN
                  have e1 : |inner ℝ (w - v) (T w)| ≤ ‖T‖ / 4 := by
                    calc |inner ℝ (w - v) (T w)| ≤ ‖w - v‖ * ‖T w‖ := abs_real_inner_le_norm _ _
                      _ ≤ (1/4) * (‖T‖ * ‖w‖) := by
                        gcongr
                        exact T.le_opNorm w
                      _ = ‖T‖ / 4 := by rw [hw1]; ring
                  have e2 : |inner ℝ v (T (w - v))| ≤ ‖T‖ / 4 := by
                    calc |inner ℝ v (T (w - v))| ≤ ‖v‖ * ‖T (w - v)‖ := abs_real_inner_le_norm _ _
                      _ ≤ 1 * (‖T‖ * (1/4)) := by
                        rw [hv1]; gcongr
                        exact (T.le_opNorm _).trans (by gcongr)
                      _ = ‖T‖ / 4 := by ring
                  rw [hray]
                  have : inner ℝ w (T w) = inner ℝ v (T v) + (inner ℝ (w - v) (T w) + inner ℝ v (T (w - v))) := by
                    simp only [map_sub, inner_sub_left, inner_sub_right]; ring
                  rw [this]
                  calc _ ≤ |inner ℝ v (T v)| + (|inner ℝ (w - v) (T w)| + |inner ℝ v (T (w - v))|) :=
                        (abs_add_le _ _).trans (by gcongr; exact abs_add_le _ _)
                    _ ≤ t + (‖T‖/4 + ‖T‖/4) := by gcongr
                    _ = t + ‖T‖ / 2 := by ring
                have hnorm : ‖T‖ ≤ t + ‖T‖ / 2 := by
                  conv_lhs => rw [T.norm_eq_iSup_rayleighQuotient hsym]
                  exact ciSup_le key
                show ‖T‖ ≤ 2 * t
                linarith
              intro C
              set C' : ℝ := max C 1 with hC'def
              have hC'1 : (1:ℝ) ≤ C' := le_max_right _ _
              have hCC' : C ≤ C' := le_max_left _ _
              have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
                Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
              have hmge : ∀ n : ℕ, (n:ℝ) * Real.log n ≤ (sampleSize n : ℝ) := fun n => Nat.le_ceil _
              refine ⟨1, one_pos, fun n => 2 * C' * (1/((sampleSize n:ℝ) - 1) + 4 * Real.sqrt (128 / Real.log n)), ?_, ?_⟩
              · have hm : Tendsto (fun n : ℕ => (sampleSize n : ℝ)) atTop atTop := by
                  refine tendsto_atTop_mono' atTop ?_ hlog
                  filter_upwards [eventually_ge_atTop 1] with n hn
                  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
                  have h2 : 0 ≤ Real.log n := Real.log_nonneg h1
                  linear_combination hmge n + mul_nonneg (sub_nonneg.2 h1) h2
                have h1 : Tendsto (fun n : ℕ => 1/((sampleSize n:ℝ) - 1)) atTop (𝓝 0) := by
                  simp only [one_div]
                  exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ hm)
                have h2 : Tendsto (fun n : ℕ => Real.sqrt (128 / Real.log n)) atTop (𝓝 0) := by
                  have := (Real.continuous_sqrt.tendsto 0).comp (Tendsto.div_atTop (tendsto_const_nhds (x := (128:ℝ))) hlog)
                  rw [Real.sqrt_zero] at this
                  exact this
                have := (h1.add (h2.const_mul 4)).const_mul (2 * C')
                simpa using this
              refine ⟨⌈Real.exp 128⌉₊ + 3, ?_⟩
              intro n hn Sig hSig hC hCinv
              set m := sampleSize n with hmdef
              set u : ℝ := Real.sqrt (128 / Real.log n) with hudef
              have hnR : Real.exp 128 ≤ (n:ℝ) := by
                have h1 : (⌈Real.exp 128⌉₊ : ℝ) ≤ n := by exact_mod_cast (le_trans (Nat.le_add_right _ _) hn)
                exact (Nat.le_ceil _).trans h1
              have hn3 : (3:ℝ) ≤ n := by exact_mod_cast (le_trans (Nat.le_add_left _ _) hn)
              have hlogn : 128 ≤ Real.log n := by
                rw [Real.le_log_iff_exp_le (by linarith)]; exact hnR
              have hm2R : (128:ℝ) * n ≤ m := by
                linear_combination hmge n + mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.2 hlogn)
              have hm2 : 2 ≤ m := by
                have : (2:ℝ) ≤ m := by linarith
                exact_mod_cast this
              have hu2 : u^2 = 128 / Real.log n := Real.sq_sqrt (by positivity)
              have hupos : 0 < u := Real.sqrt_pos.2 (by positivity)
              have hu1 : u ≤ 1 := by
                rw [hudef, ← Real.sqrt_one]
                exact Real.sqrt_le_sqrt (by rw [div_le_one (by linarith)]; linarith)
              have hmu : 8 * (n:ℝ) ≤ m * u^2 / 16 := by
                rw [hu2]
                have e1 : (m:ℝ) * (128 / Real.log n) / 16 = 8 * (m / Real.log n) := by ring
                have e2 : (n:ℝ) ≤ m / Real.log n := by
                  rw [le_div_iff₀ (by linarith)]; exact hmge n
                linarith
              set K : ℝ := 1/((m:ℝ)-1) + 4*u with hKdef
              have hK : 0 ≤ K := add_nonneg (div_nonneg zero_le_one (by linarith)) (by linarith)
              have : IsProbabilityMeasure (dataLaw n m Sig) := by unfold dataLaw; infer_instance
              obtain ⟨Nt, hcard, hunit, hcover⟩ := hnet n
              set r : EuclideanSpace ℝ (Fin n) → ℝ := fun v => inner ℝ v (toEuclideanCLM (𝕜 := ℝ) Sig v) with hrdef
              have hrpos : ∀ v ∈ Nt, 0 < r v := by
                intro v hv
                have hv0 : v ≠ 0 := by
                  intro h; have := hunit v hv; rw [h, norm_zero] at this; exact zero_ne_one this
                have hx0 : (WithLp.ofLp v) ≠ 0 := by
                  intro h; apply hv0; simpa using congrArg (WithLp.toLp 2) h
                have := hSig.dotProduct_mulVec_pos hx0
                simp only [hrdef, inner_toEuclideanCLM]
                simpa using this
              have hrle : ∀ v ∈ Nt, r v ≤ C' := by
                intro v hv
                calc r v ≤ ‖v‖ * ‖toEuclideanCLM (𝕜 := ℝ) Sig v‖ := real_inner_le_norm _ _
                  _ ≤ ‖v‖ * (‖toEuclideanCLM (𝕜 := ℝ) Sig‖ * ‖v‖) :=
                      mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
                  _ = opNorm2 Sig := by rw [hunit v hv]; simp [opNorm2]
                  _ ≤ C' := hC.trans hCC'
              have hherm : ∀ y : Fin m → EuclideanSpace ℝ (Fin n), (sampleCov y).IsHermitian := by
                intro y; apply IsHermitian.ext; intro a b
                simp [sampleCov, Matrix.sum_apply, vecMulVec_apply, mul_comm]
              set bad : Fin n → EuclideanSpace ℝ (Fin n) → Set (Fin n → Fin m → EuclideanSpace ℝ (Fin n)) :=
                fun i v => {x | r v * K < |inner ℝ v (toEuclideanCLM (𝕜 := ℝ) (sampleCov (x i) - Sig) v)|}
                with hbaddef
              set U := ⋃ i, ⋃ v ∈ Nt, bad i v with hUdef
              set G : Set (Fin n → Fin m → EuclideanSpace ℝ (Fin n)) :=
                {x | ∀ i, opNorm2 (sampleCov (x i) - Sig) ≤ 2 * C' * K} with hGdef
              have hgood : Uᶜ ⊆ G := by
                intro x hx
                simp only [hUdef, Set.mem_compl_iff, Set.mem_iUnion, not_exists] at hx
                intro i
                have := hnetnorm n (sampleCov (x i) - Sig) ((hherm _).sub hSig.1) Nt (C' * K)
                  (mul_nonneg (by linarith) hK) hcover hunit (fun v hv => by
                    have h := hx i v hv
                    simp only [hbaddef, Set.mem_ofPred_eq, not_lt] at h
                    exact h.trans (mul_le_mul_of_nonneg_right (hrle v hv) hK))
                linarith
              have hbad : ∀ i, ∀ v ∈ Nt, dataLaw n m Sig (bad i v) ≤ ENNReal.ofReal (4 * Real.exp (-(8*n))) := by
                intro i v hv
                set s : NNReal := (r v).toNNReal with hsdef
                have hs : (s:ℝ) = r v := Real.coe_toNNReal _ (hrpos v hv).le
                set B : Set (Fin m → ℝ) := {y | (s:ℝ) * (1/((m:ℝ)-1) + 4*u) <
                  |((m:ℝ)-1)⁻¹ * ∑ k, (y k - (m:ℝ)⁻¹ * ∑ j, y j)^2 - s|} with hBdef
                have hB : MeasurableSet B := measurableSet_lt measurable_const (by fun_prop)
                set S : Set (Fin m → EuclideanSpace ℝ (Fin n)) := {y | (fun k => inner ℝ v (y k)) ∈ B} with hSdef
                have hmeas : Measurable fun (y : Fin m → EuclideanSpace ℝ (Fin n)) => fun k => inner ℝ v (y k) :=
                  (continuous_pi fun k => continuous_const.inner (continuous_apply k)).measurable
                have hS : MeasurableSet S := hmeas hB
                have hbadeq : bad i v = (fun x => x i) ⁻¹' S := by
                  ext x
                  simp only [hbaddef, hSdef, hBdef, Set.mem_preimage, Set.mem_ofPred_eq, map_sub,
                    ContinuousLinearMap.sub_apply, inner_sub_right, hquad, hs, hKdef]
                  exact Iff.rfl
                have hmarg : dataLaw n m Sig ((fun x => x i) ⁻¹' S) =
                    Measure.pi (fun _ : Fin m => multivariateGaussian 0 Sig) S := by
                  unfold dataLaw
                  exact (measurePreserving_eval (fun _ : Fin n => Measure.pi
                    (fun _ : Fin m => multivariateGaussian 0 Sig)) i).measure_preimage hS.nullMeasurableSet
                rw [hbadeq, hmarg, htrans n m Sig hSig v B hB]
                have h := hscal m s u hm2 (by rw [hs]; exact hrpos v hv) hupos hu1
                rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
                apply ENNReal.ofReal_le_ofReal
                refine h.trans ?_
                gcongr
              have hnum : (n:ℝ) * Nt.card * (4 * Real.exp (-(8*n))) ≤ Real.exp (-(1 * n)) := by
                have h9 : (9:ℝ)^n ≤ Real.exp (3*n) := by
                  rw [show (3:ℝ)*n = n*3 by ring, Real.exp_nat_mul]
                  apply pow_le_pow_left₀ (by norm_num)
                  have he := Real.exp_one_gt_d9
                  have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
                  rw [h3]
                  calc (9:ℝ) ≤ 2.7^3 := by norm_num
                    _ ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
                have h4 : 4 * (n:ℝ) ≤ Real.exp (4*n) := by linarith [Real.add_one_le_exp (4*(n:ℝ))]
                calc (n:ℝ) * Nt.card * (4 * Real.exp (-(8*n))) = (4*n) * Nt.card * Real.exp (-(8*n)) := by ring
                  _ ≤ Real.exp (4*n) * Real.exp (3*n) * Real.exp (-(8*n)) :=
                      mul_le_mul_of_nonneg_right (mul_le_mul h4 (hcard.trans h9) (Nat.cast_nonneg _)
                        (Real.exp_pos _).le) (Real.exp_pos _).le
                  _ = Real.exp (-(1 * n)) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
              have hU : dataLaw n m Sig U ≤ ENNReal.ofReal (Real.exp (-(1 * n))) := by
                calc dataLaw n m Sig U ≤ ∑ i, dataLaw n m Sig (⋃ v ∈ Nt, bad i v) := measure_iUnion_fintype_le _ _
                  _ ≤ ∑ i : Fin n, ∑ v ∈ Nt, dataLaw n m Sig (bad i v) :=
                      Finset.sum_le_sum fun i _ => measure_biUnion_finset_le _ _
                  _ ≤ ∑ i : Fin n, ∑ v ∈ Nt, ENNReal.ofReal (4 * Real.exp (-(8*n))) :=
                      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun v hv => hbad i v hv
                  _ = ENNReal.ofReal ((n:ℝ) * Nt.card * (4 * Real.exp (-(8*n)))) := by
                      rw [ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)),
                        ENNReal.ofReal_mul (Nat.cast_nonneg _)]
                      simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
                  _ ≤ _ := ENNReal.ofReal_le_ofReal hnum
              have hGc : Gᶜ ⊆ U := Set.compl_subset_comm.1 hgood
              have h1 : (1:ENNReal) ≤ dataLaw n m Sig G + ENNReal.ofReal (Real.exp (-(1*n))) := by
                calc (1:ENNReal) = dataLaw n m Sig Set.univ := measure_univ.symm
                  _ = dataLaw n m Sig (G ∪ Gᶜ) := by rw [Set.union_compl_self]
                  _ ≤ dataLaw n m Sig G + dataLaw n m Sig Gᶜ := measure_union_le _ _
                  _ ≤ dataLaw n m Sig G + dataLaw n m Sig U := by gcongr
                  _ ≤ _ := by gcongr
              have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩) h1
              rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
                ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_one] at h2
              show 1 - Real.exp (-(1 * (n:ℝ))) ≤ (dataLaw n m Sig G).toReal
              linarith
