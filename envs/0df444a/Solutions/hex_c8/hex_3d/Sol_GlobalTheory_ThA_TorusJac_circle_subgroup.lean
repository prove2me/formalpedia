-- Prove2me | solution 1 for GlobalTheory.ThA.TorusJac.circle_subgroup
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:04:07.99052+00:00
-- url     : https://prove2.me/submissions/815571ee-a920-41af-bff8-c890ec80e314

import Mathlib
import Definitions.hex_eb.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_Admissible
import Definitions.hex_6a.hex_91.Def_Formalism_HermitianCurvature_HeisenbergConjugationMeasurePreserving
import Definitions.hex_53.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LebesgueRootCoordinatesMapBesselTorusConj
import Theorems.hex_bf.hex_6a.Thm_GlobalTheory_ThA_TorusJac_aT_inv
import Theorems.hex_f6.hex_66.Thm_GlobalTheory_ThA_TorusJac_aT_mul
import Theorems.hex_d3.hex_ea.Thm_GlobalTheory_ThA_TorusJac_aT_one
import Theorems.hex_96.hex_6f.Thm_GlobalTheory_ThA_TorusJac_aT_unit
import Theorems.hex_09.hex_3d.Thm_GlobalTheory_ThA_TorusJac_circle_compact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt GlobalTheory.ThA MeasureTheory Formalism.QuantumDeterminants Matrix
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.ThA GlobalTheory.ThA.TorusJac
variable {k r : ℕ}
theorem solution : B2.IsClosedSubgroup (aT k r '' Metric.sphere (0 : ℂ) 1) := by
  exact {
    one_mem := ⟨1, by simp, aT_one⟩
    mul_mem := by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      refine ⟨a * b, ?_, (aT_mul a b).symm⟩
      simp only [mem_sphere_zero_iff_norm] at *
      rw [norm_mul, ha, hb, mul_one]
    inv_mem := by
      rintro _ ⟨a, ha, rfl⟩
      refine ⟨a⁻¹, ?_, (aT_inv (ne_zero_of_mem_unit_sphere ⟨a, ha⟩)).symm⟩
      simp only [mem_sphere_zero_iff_norm] at *
      rw [norm_inv, ha, inv_one]
    unit := by
      rintro _ ⟨a, ha, rfl⟩
      exact aT_unit (ne_zero_of_mem_unit_sphere ⟨a, ha⟩)
    closed := circle_compact.isClosed }
