-- Prove2me | solution 1 for PI.NGStepBBW.lattice_membership_ring
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:16:10.393589+00:00
-- url     : https://prove2.me/submissions/b0e24618-eec8-4e4a-86aa-035e106eb8a1

import Definitions.hex_0f.hex_81.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DualCountBound_DualCount
import Definitions.hex_05.hex_bd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DualCountBound_LatticeStabilizerFixed
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open ValuativeRel
open PI PI.NGStepBBW
open Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG Formalism.L2.SG.NGDict
namespace PI.NGStepBBW
theorem _root_.solution : InR := by
  intro F _ _ _ E _ _ _ _ M hOK y
  unfold Model.R
  cases h : M.split with
  | none =>
    exact (M.L.O_def _).2 (isIntegral_algebraMap (x := y))
  | some g =>
    rw [Subring.mem_comap]
    refine ⟨(y, y), RingHom.mem_eqLocus.2 rfl, ?_⟩
    change ((y : F), (y : F)) = g.e (algebraMap F E (y : F))
    rw [g.e.commutes]
    rfl
end PI.NGStepBBW
