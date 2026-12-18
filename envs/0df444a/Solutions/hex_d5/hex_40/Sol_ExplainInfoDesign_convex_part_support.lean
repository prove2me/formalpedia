-- Prove2me | solution 1 for ExplainInfoDesign.convex_part_support
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:10:15.19349+00:00
-- url     : https://prove2.me/submissions/0f606fe8-2d15-4bc2-a80d-939a4e1de8d3

import Mathlib
import Definitions.hex_6a.hex_9a.Def_ExplainInfoDesign_ConvexPartitional
import Theorems.hex_a8.hex_70.Thm_ExplainInfoDesign_centroid_coord_bounds
open MeasureTheory Set ExplainInfoDesign

theorem solution (m : ℕ) {K : ℕ} (π : Scheme (Fin m → ℝ) K)
    (hπ : IsConvexPartitional (cube m) π) (s : Fin K) (hs : 0 < sigProb (unifCube m) π s) :
    ∀ θ ∈ cube m, π.sig s θ ≠ 0 → ∀ k : Fin m,
      θ k ≤ ((m : ℝ) + 1) * postMean (unifCube m) π s k ∧
      1 - θ k ≤ ((m : ℝ) + 1) * (1 - postMean (unifCube m) π s k) := by
  obtain ⟨P, hPc, hPsub, -, -, hsupp, hint⟩ := hπ
  set A := interior (P s) with hAdef
  have hAm : MeasurableSet A := isOpen_interior.measurableSet
  have hAcube : A ⊆ cube m := interior_subset.trans (hPsub s)
  have hfr : volume (frontier (P s)) = 0 := (hPc s).addHaar_frontier volume
  have hae : ∀ᵐ θ ∂(unifCube m), π.sig s θ = A.indicator 1 θ := by
    unfold unifCube
    have hcm : MeasurableSet (cube m) := measurableSet_Icc
    rw [ae_restrict_iff' hcm]
    have h0 : ∀ᵐ θ ∂(volume : Measure (Fin m → ℝ)), θ ∉ frontier (P s) :=
      measure_eq_zero_iff_ae_notMem.1 hfr
    filter_upwards [h0] with θ hθf hθc
    by_cases hθA : θ ∈ A
    · rw [indicator_of_mem hθA]; exact hint s θ hθc hθA
    · rw [indicator_of_notMem hθA]
      by_contra hne
      have hmem := hsupp s θ hθc hne
      exact hθf ⟨subset_closure hmem, hθA⟩
  have hvolA : volume A = volume (P s) := measure_interior_of_null_frontier hfr
  have hprob : sigProb (unifCube m) π s = volume.real (P s) := by
    unfold sigProb
    rw [integral_congr_ae hae, integral_indicator_one hAm, unifCube,
      measureReal_restrict_apply hAm, inter_eq_left.2 hAcube, measureReal_def, measureReal_def,
      hvolA]
  have hint2 : ∫ θ, π.sig s θ • θ ∂(unifCube m) = ∫ x in P s, x := by
    have : ∀ᵐ θ ∂(unifCube m), π.sig s θ • θ = A.indicator id θ := by
      filter_upwards [hae] with θ h
      rw [h]
      by_cases hθA : θ ∈ A
      · simp [indicator_of_mem hθA]
      · simp [indicator_of_notMem hθA]
    rw [integral_congr_ae this, integral_indicator hAm, unifCube, Measure.restrict_restrict hAm,
      inter_eq_left.2 hAcube]
    exact setIntegral_congr_set (interior_ae_eq_of_null_frontier hfr)
  have hpm : postMean (unifCube m) π s = centroid (P s) := by
    unfold postMean centroid
    rw [hprob, hint2]
  have hvol : 0 < volume (P s) := by
    rw [hprob] at hs
    rw [pos_iff_ne_zero]
    intro h0
    rw [measureReal_def, h0] at hs
    simp at hs
  intro θ hθ hne k
  rw [hpm]
  exact centroid_coord_bounds m (P s) (hPc s) (hPsub s) hvol θ (hsupp s θ hθ hne) k
