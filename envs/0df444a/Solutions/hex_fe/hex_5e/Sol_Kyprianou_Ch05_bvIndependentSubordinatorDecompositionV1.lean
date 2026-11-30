-- Prove2me | solution 1 for Kyprianou.Ch05.bvIndependentSubordinatorDecompositionV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:35:18.465837+00:00
-- url     : https://prove2.me/submissions/53b1cf07-b3e6-4b4d-b04a-cbbddab766c6

import Mathlib
import Definitions.hex_fb.hex_2b.Def_Kyprianou_Ch03_IsSubordinator
import Theorems.hex_e7.hex_c9.Thm_Kyprianou_exercise2_8_AllPartsCh02V3
open MeasureTheory ProbabilityTheory Filter Set Function Topology
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

/-- Same-space independent subordinator decomposition. -/
theorem solution
    {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ)
    (hX : IsLevyProcess X P)
    (hBV : ∀ᵐ ω ∂P, LocallyBoundedVariationOn
      (fun t : ℝ≥0 => X t ω) Set.univ) :
    ∃ Spos Sneg : ℝ≥0 → Ω → ℝ,
      Kyprianou.Ch03.IsSubordinator P Spos ∧
      Kyprianou.Ch03.IsSubordinator P Sneg ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0,
        X t ω = Spos t ω - Sneg t ω) ∧
      Indep
        (MeasurableSpace.comap
          (fun ω : Ω => fun t : ℝ≥0 => Spos t ω)
          inferInstance)
        (MeasurableSpace.comap
          (fun ω : Ω => fun t : ℝ≥0 => Sneg t ω)
          inferInstance) P := by
  obtain ⟨Spos, Sneg, hp, hn, hpm, hnm, hi, heq⟩ :=
    Kyprianou.exercise2_8_AllPartsCh02V3 P X hX hBV
  have h01 : IndepFun
      (fun ω : Ω => fun t : ℝ≥0 => Spos t ω)
      (fun ω : Ω => fun t : ℝ≥0 => Sneg t ω) P := by
    simpa using (hi.indepFun (i := (0 : Fin 2))
      (j := (1 : Fin 2)) (by decide))
  exact ⟨Spos, Sneg, ⟨hp, hpm⟩, ⟨hn, hnm⟩, heq, h01⟩

