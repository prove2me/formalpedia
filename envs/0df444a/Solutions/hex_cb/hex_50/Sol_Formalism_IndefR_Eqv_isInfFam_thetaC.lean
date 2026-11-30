-- Prove2me | solution 1 for Formalism.IndefR.Eqv.isInfFam_thetaC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T12:59:08.389561+00:00
-- url     : https://prove2.me/submissions/1dbc5b31-eb42-42fb-9299-625a66af49ea

import Definitions.hex_a7.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_BaseSt
import Definitions.hex_f5.hex_58.Def_Formalism_LocalToGlobal_UnitaryNorms_RealPl
import Definitions.hex_a8.hex_c5.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InfEmbUnique
import Definitions.hex_30.hex_87.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_InfFam
import Theorems.hex_39.hex_7e.Thm_Formalism_IndefR_Eqv_continuous_gW

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta NumberField NumberField.InfinitePlace.Completion
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
namespace Formalism.IndefR.Eqv
theorem _root_.solution : IsInfFam (D := D) (thetaC D) := by
  intro τ
  refine ⟨fun x => ?_, ?_⟩
  · rw [thetaC_tmul, map_one, one_mul]
  · have : (fun a : Ainf D.host.F => thetaC D τ (a ⊗ₜ[D.host.F] (1 : D.host.E))) = gW D (plW D τ) := by
      funext a; rw [thetaC_tmul, map_one, mul_one]
    rw [this]; exact continuous_gW D _
end Formalism.IndefR.Eqv
