-- Prove2me | solution 1 for PI.VolStabSW.freeOpen_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T05:18:35.721676+00:00
-- url     : https://prove2.me/submissions/b0a63025-54eb-4dd2-973f-265f0d7c410c

import Mathlib
import Definitions.hex_fa.hex_08.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_FibTop
import Definitions.hex_dd.hex_55.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_TensAll
import Definitions.hex_09.hex_06.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_FreeOpen
import Theorems.hex_ec.hex_23.Thm_PI_VolStabSW_TensAllW_isOpen_linIndep
import Theorems.hex_98.hex_f3.Thm_PI_VolStabSW_TensAllW_lip_field
import Theorems.hex_34.hex_b0.Thm_PI_VolStabSW_isOpen_units_Ainf
import Theorems.hex_0b.hex_3a.Thm_PI_VolStabSW_isOpen_units_Fv
import Theorems.hex_46.hex_f1.Thm_PI_VolStabSW_lip_ainf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabSW
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes PI.AdicCompletionValuation
  PI.VolFromSW TensAllW
namespace PI.VolStabSW
theorem _root_.solution : FreeOpen := by
  intro F E _ _ _ _ _ σ hCM M J hJ _ _ a _ _ X0 hT hdet
  have : FiniteDimensional F E := Module.finite_of_finrank_pos (by rw [hCM.2.2.1]; norm_num)
  refine ⟨isOpen_linIndep (Module.finBasis F E) (Ainf F) (isOpen_units_Ainf F) (lip_ainf F),
    fun v => ?_⟩
  exact isOpen_linIndep (Module.finBasis F E) (Fv F v) (isOpen_units_Fv F v) (lip_field _)
end PI.VolStabSW
