-- Prove2me | solution 1 for UniformKIV.posTrace_cov_le
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:57:41.211164+00:00
-- url     : https://prove2.me/submissions/10900a2e-8b94-4eb8-8de8-4a64cdbe8106

import Mathlib
import Definitions.hex_8e.hex_a1.Def_UniformKIV_Spectral

open scoped InnerProductSpace
open MeasureTheory UniformKIV

namespace UniformKIV.PT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Greedy Ky Fan step: partial sums of Courant–Fischer eigenvalues of a positive operator are
dominated, up to `δ`, by the quadratic form summed over an orthonormal finite set. -/
lemma greedy (A : E →L[ℝ] E) (hpos : ∀ x, 0 ≤ ⟪x, A x⟫_ℝ) :
    ∀ N : ℕ, ∀ δ > (0 : ℝ), ∃ s : Finset E, Orthonormal ℝ (Subtype.val : ↥(s : Set E) → E) ∧
      s.card ≤ N ∧
      ∑ i ∈ Finset.range N, eigenvalue A (i + 1) ≤ ∑ v ∈ s, ⟪v, A v⟫_ℝ + δ := by
  classical
  have hsup0 : ∀ V : Submodule ℝ E,
      0 ≤ ⨆ x : {x : E // x ∈ Vᗮ ∧ ‖x‖ = 1}, ⟪(x : E), A x⟫_ℝ :=
    fun V => Real.iSup_nonneg fun x => hpos _
  intro N
  induction N with
  | zero =>
    intro δ hδ
    refine ⟨∅, ?_, by simp, ?_⟩
    · rw [orthonormal_subtype_iff_ite]; simp
    · simp; exact hδ.le
  | succ N ih =>
    intro δ hδ
    obtain ⟨s, hs, hcard, hsum⟩ := ih (δ / 2) (by positivity)
    set V : Submodule ℝ E := Submodule.span ℝ (s : Set E) with hV
    have hfr : Module.finrank ℝ V + 1 ≤ N + 1 := by
      have := finrank_span_finset_le_card (R := ℝ) s
      have : Module.finrank ℝ V ≤ s.card := this
      omega
    have hfd : FiniteDimensional ℝ V := FiniteDimensional.span_finset ℝ s
    set S := ⨆ x : {x : E // x ∈ Vᗮ ∧ ‖x‖ = 1}, ⟪(x : E), A x⟫_ℝ with hS
    have hνS : eigenvalue A (N + 1) ≤ S := by
      unfold eigenvalue
      refine ciInf_le ⟨0, ?_⟩ (⟨V, hfd, hfr⟩ :
        {V : Submodule ℝ E // FiniteDimensional ℝ V ∧ Module.finrank ℝ V + 1 ≤ N + 1})
      rintro _ ⟨W, rfl⟩
      exact hsup0 W.1
    rw [Finset.sum_range_succ]
    rcases isEmpty_or_nonempty {x : E // x ∈ Vᗮ ∧ ‖x‖ = 1} with he | hne
    · have hS0 : S ≤ 0 := Real.iSup_nonpos fun x => (he.false x).elim
      refine ⟨s, hs, by omega, ?_⟩
      linarith
    · have hbdd : BddAbove (Set.range fun x : {x : E // x ∈ Vᗮ ∧ ‖x‖ = 1} =>
          ⟪(x : E), A x⟫_ℝ) := by
        refine ⟨‖A‖, ?_⟩
        rintro _ ⟨x, rfl⟩
        calc ⟪(x : E), A x⟫_ℝ ≤ ‖(x : E)‖ * ‖A x‖ := real_inner_le_norm _ _
          _ ≤ ‖(x : E)‖ * (‖A‖ * ‖(x : E)‖) :=
              mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _)
          _ = ‖A‖ := by rw [x.2.2]; ring
      obtain ⟨x, hx⟩ := exists_lt_of_lt_ciSup (show S - δ / 2 < S by linarith)
      have hxV : (x : E) ∈ Vᗮ := x.2.1
      have hx1 : ‖(x : E)‖ = 1 := x.2.2
      have horth : ∀ w ∈ s, ⟪w, (x : E)⟫_ℝ = 0 := fun w hw =>
        (Submodule.mem_orthogonal V _).1 hxV w (Submodule.subset_span hw)
      have hxs : (x : E) ∉ s := by
        intro hmem
        have := horth _ hmem
        rw [real_inner_self_eq_norm_sq, hx1] at this
        norm_num at this
      refine ⟨insert (x : E) s, ?_, ?_, ?_⟩
      · rw [orthonormal_subtype_iff_ite] at hs ⊢
        intro v hv w hw
        rw [Finset.coe_insert] at hv hw
        rcases hv with rfl | hv <;> rcases hw with rfl | hw
        · simp [real_inner_self_eq_norm_sq, hx1]
        · have hne : (x : E) ≠ w := fun h => hxs (h ▸ hw)
          rw [if_neg hne, real_inner_comm]; exact horth w hw
        · have hne : v ≠ (x : E) := fun h => hxs (h ▸ hv)
          rw [if_neg hne]; exact horth v hv
        · exact hs v hv w hw
      · rw [Finset.card_insert_of_notMem hxs]; omega
      · rw [Finset.sum_insert hxs]
        linarith

end UniformKIV.PT

open UniformKIV.PT in
theorem solution {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (f : Ω → E) (hf : AEStronglyMeasurable f P)
    (hf2 : Integrable (fun ω => ‖f ω‖ ^ 2) P) :
    posTrace (∫ ω, outer (f ω) (f ω) ∂P) ≤ ∫ ω, ‖f ω‖ ^ 2 ∂P := by
  classical
  set A := ∫ ω, outer (f ω) (f ω) ∂P with hA
  -- integrability of the rank-one operators
  have hcont : Continuous (fun p : E × E => outer p.1 p.2) := by unfold outer; fun_prop
  have hm : AEStronglyMeasurable (fun ω => outer (f ω) (f ω)) P :=
    hcont.comp_aestronglyMeasurable (hf.prodMk hf)
  have hint : Integrable (fun ω => outer (f ω) (f ω)) P := by
    refine hf2.mono' hm (Filter.Eventually.of_forall fun ω => ?_)
    unfold outer
    rw [ContinuousLinearMap.norm_smulRight_apply]
    simp [sq]
  have hinner : ∀ x : E, Integrable (fun ω => ⟪x, f ω⟫_ℝ ^ 2) P := by
    intro x
    refine (hf2.const_mul (‖x‖ ^ 2)).mono' ((hf.const_inner : AEStronglyMeasurable (fun ω => ⟪x, f ω⟫_ℝ) P).pow 2)
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_pow, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
  have hq : ∀ x : E, ⟪x, A x⟫_ℝ = ∫ ω, ⟪x, f ω⟫_ℝ ^ 2 ∂P := by
    intro x
    rw [hA, ContinuousLinearMap.integral_apply hint]
    have hi : Integrable (fun ω => outer (f ω) (f ω) x) P :=
      (ContinuousLinearMap.apply ℝ E x).integrable_comp hint
    rw [← integral_inner hi]
    congr 1; ext ω
    simp only [outer, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_smul_right]
    rw [real_inner_comm (f ω) x]; ring
  have hpos : ∀ x : E, 0 ≤ ⟪x, A x⟫_ℝ := fun x => by
    rw [hq]; exact integral_nonneg fun ω => sq_nonneg _
  -- orthonormal sums are bounded by `E‖f‖²` (Bessel)
  have hbessel : ∀ s : Finset E, Orthonormal ℝ (Subtype.val : ↥(s : Set E) → E) →
      ∑ v ∈ s, ⟪v, A v⟫_ℝ ≤ ∫ ω, ‖f ω‖ ^ 2 ∂P := by
    intro s hs
    simp_rw [hq]
    rw [← integral_finset_sum s fun v _ => hinner v]
    refine integral_mono (integrable_finset_sum s fun v _ => hinner v) hf2 fun ω => ?_
    have hb := hs.sum_inner_products_le (x := f ω) (s := Finset.univ)
    have e : ∑ v ∈ s, ⟪v, f ω⟫_ℝ ^ 2 =
        ∑ i : (s : Set E), ‖⟪(i : E), f ω⟫_ℝ‖ ^ 2 := by
      rw [← Finset.sum_coe_sort s]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Real.norm_eq_abs, sq_abs]
    simp only
    rw [e]
    exact hb
  -- eigenvalues are nonnegative
  have hν0 : ∀ s, 0 ≤ eigenvalue A s := fun s =>
    Real.iInf_nonneg fun V => Real.iSup_nonneg fun x => hpos _
  unfold posTrace localWidthSq
  refine Real.tsum_le_of_sum_range_le (fun n => by split_ifs <;> simp [hν0]) fun n => ?_
  cases n with
  | zero => simp; exact integral_nonneg fun ω => by positivity
  | succ m =>
    rw [Finset.sum_range_succ']
    simp only [lt_self_iff_false, if_false, add_zero, Nat.succ_pos, if_true]
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    obtain ⟨s, hs, -, hsum⟩ := greedy A hpos m δ hδ
    have := hbessel s hs
    linarith
