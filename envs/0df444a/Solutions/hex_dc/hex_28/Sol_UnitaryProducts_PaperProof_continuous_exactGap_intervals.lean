-- Prove2me | solution 1 for UnitaryProducts.PaperProof.continuous_exactGap_intervals
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:45:24.9204+00:00
-- url     : https://prove2.me/submissions/cd39d569-1635-402a-bfa4-360cc9b920a3

module
public import Definitions.hex_04.hex_72.Def_UnitaryProducts_PaperProof_LemWalkLog
public import Definitions.hex_1b.hex_98.Def_UnitaryProducts_PaperProof_SpectralProofSteps
public import Definitions.hex_c3.hex_23.Def_UnitaryProducts_PaperProof_PrincipalLog
public import Definitions.hex_94.hex_4d.Def_UnitaryProducts_Prose_WalkBandTransfer
public import Definitions.hex_29.hex_4d.Def_UnitaryProducts_PaperProof_WalkBandGap
public import Definitions.hex_8f.hex_b6.Def_UnitaryProducts_PaperProof_LemWalkBands
public import Theorems.hex_12.hex_41.Thm_UnitaryProducts_abs_eigenvalues_sub_le
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter
open scoped Topology Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Prose
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
local notation "K" => Icc (0 : ℝ) 1
set_option maxHeartbeats 1600000
omit [NeZero d]
namespace UnitaryProducts.PaperProof
theorem _root_.solution (H : ℝ → 𝕄)
    (hH : ∀ s ∈ K, (H s).IsHermitian) (hc : ContinuousOn H K)
    (α β : ℝ → ℝ) (hα : ContinuousOn α K) (hβ : ContinuousOn β K)
    (hoff : ∀ s ∈ K, α s ∉ spectrum ℝ (H s) ∧ β s ∉ spectrum ℝ (H s)) :
    ContinuousOn (exactGap H hH (fun s ↦ Ioo (α s) (β s))) K := by
  classical
  let ev (s : K) (i : Fin d) := (hH s s.2).eigenvalues i
  have he (i : Fin d) : Continuous (fun s : K ↦ ev s i) := by
    have hl : LipschitzWith 1
        (fun A : {A : 𝕄 // A.IsHermitian} ↦ A.2.eigenvalues i) := by
      apply LipschitzWith.of_dist_le_mul
      intro A B
      simpa only [NNReal.coe_one, one_mul, Real.dist_eq, Subtype.dist_eq, dist_eq_norm, Real.norm_eq_abs] using
        abs_eigenvalues_sub_le A.2 B.2 i
    exact hl.continuous.comp (hc.restrict.subtype_mk fun s ↦ hH s s.2)
  have horder {f g : K → ℝ} (hf : Continuous f) (hg : Continuous g)
      (s : K) (hne : f s ≠ g s) :
      ∀ᶠ t in 𝓝 s, (f t < g t ↔ f s < g s) := by
    rcases lt_or_gt_of_ne hne with h | h
    · filter_upwards [hf.continuousAt.eventually_lt hg.continuousAt h] with t ht
      exact iff_of_true ht h
    · filter_upwards [hg.continuousAt.eventually_lt hf.continuousAt h] with t ht
      exact iff_of_false (not_lt_of_gt ht) (not_lt_of_gt h)
  let S (s : K) := @Finset.filter (Fin d) (fun i ↦ ev s i ∈ Ioo (α s) (β s))
    (fun _ ↦ Classical.propDecidable _) Finset.univ
  let R (s : K) := @Finset.filter (Fin d) (fun i ↦ ev s i ∉ Ioo (α s) (β s))
    (fun _ ↦ @instDecidableNot _ (Classical.propDecidable _)) Finset.univ
  apply continuousOn_iff_continuous_restrict.mpr
  apply continuous_iff_continuousAt.mpr
  intro s
  have hidx : ∀ᶠ (t : K) in 𝓝 s, ∀ i, ev t i ∈ Ioo (α t) (β t) ↔
      ev s i ∈ Ioo (α s) (β s) := by
    apply Filter.eventually_all.mpr
    intro i
    have ha : α s ≠ ev s i := fun h ↦ (hoff s s.2).1
      (h.symm ▸ (hH s s.2).eigenvalues_mem_spectrum_real i)
    have hb : ev s i ≠ β s := fun h ↦ (hoff s s.2).2
      (h ▸ (hH s s.2).eigenvalues_mem_spectrum_real i)
    filter_upwards [horder hα.restrict (he i) s ha,
      horder (he i) hβ.restrict s hb] with t ha hb
    exact and_congr ha hb
  have hsets : ∀ᶠ (t : K) in 𝓝 s, S t = S s ∧ R t = R s := by
    filter_upwards [hidx] with t ht
    constructor
    · ext i
      simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and] using ht i
    · ext i
      simpa only [R, Finset.mem_filter, Finset.mem_univ, true_and] using not_congr (ht i)
  by_cases hn : (S s).Nonempty ∧ (R s).Nonempty
  · have hfinite : Continuous (fun t : K ↦
        (S s).inf' hn.1 (fun i ↦ (R s).inf' hn.2 (fun j ↦ |ev t i - ev t j|))) :=
      Continuous.finset_inf'_apply hn.1 fun i _ ↦
        Continuous.finset_inf'_apply hn.2 fun j _ ↦ ((he i).sub (he j)).abs
    apply hfinite.continuousAt.congr_of_eventuallyEq
    filter_upwards [hsets] with t ht
    change exactGap H hH (fun s ↦ Ioo (α s) (β s)) t = _
    classical
    unfold exactGap UnitaryProducts.finiteSpectralDistance
    rw [dif_pos t.2]
    split
    · next h =>
      refine Finset.inf'_congr h.1 ?_ fun i _ ↦
        Finset.inf'_congr h.2 ?_ fun j _ ↦ rfl
      · ext i; simpa [S, ev] using Finset.ext_iff.mp ht.1 i
      · ext i; simpa [R, ev] using Finset.ext_iff.mp ht.2 i
    · next h =>
      rcases hn with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
      have hi' : (hH t t.2).eigenvalues i ∈ Ioo (α t) (β t) := by
        have hmem : i ∈ S t := ht.1.symm ▸ hi
        exact (@Finset.mem_filter _ _ (fun _ ↦ Classical.propDecidable _) _ _).mp hmem |>.2
      have hj' : (hH t t.2).eigenvalues j ∉ Ioo (α t) (β t) := by
        have hmem : j ∈ R t := ht.2.symm ▸ hj
        exact (@Finset.mem_filter _ _ (fun _ ↦ @instDecidableNot _ (Classical.propDecidable _)) _ _).mp hmem |>.2
      exact (h ⟨⟨i, (@Finset.mem_filter _ _ (fun _ ↦ Classical.propDecidable _) _ _).mpr ⟨Finset.mem_univ _, hi'⟩⟩,
        ⟨j, (@Finset.mem_filter _ _ (fun _ ↦ @instDecidableNot _ (Classical.propDecidable _)) _ _).mpr ⟨Finset.mem_univ _, hj'⟩⟩⟩).elim
  · apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [hsets] with t ht
    change exactGap H hH (fun s ↦ Ioo (α s) (β s)) t = 0
    classical
    unfold exactGap
    rw [dif_pos t.2]
    split
    · next h =>
      rcases h with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
      have hi_prop := (@Finset.mem_filter _ _ (fun _ ↦ Classical.propDecidable _) _ _).mp hi |>.2
      have hj_prop := (@Finset.mem_filter _ _ (fun _ ↦ @instDecidableNot _ (Classical.propDecidable _)) _ _).mp hj |>.2
      have hi' : i ∈ S s := ht.1 ▸ (@Finset.mem_filter _ _ (fun _ ↦ Classical.propDecidable _) _ _).mpr ⟨Finset.mem_univ _, hi_prop⟩
      have hj' : j ∈ R s := ht.2 ▸ (@Finset.mem_filter _ _ (fun _ ↦ @instDecidableNot _ (Classical.propDecidable _)) _ _).mpr ⟨Finset.mem_univ _, hj_prop⟩
      exact (hn ⟨⟨i, hi'⟩, ⟨j, hj'⟩⟩).elim
    · rfl
end UnitaryProducts.PaperProof
