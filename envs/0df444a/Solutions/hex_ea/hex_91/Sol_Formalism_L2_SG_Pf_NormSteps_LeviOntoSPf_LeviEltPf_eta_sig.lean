-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NormSteps.LeviOntoSPf.LeviEltPf.eta_sig
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T09:10:01.60703+00:00
-- url     : https://prove2.me/submissions/da4fbc73-9898-416e-b4cc-d571bdb8de74

import Mathlib
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
import Definitions.hex_d1.hex_3d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormStepsLeviOntoS
import Definitions.hex_61.hex_3e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SignActionMapComm
import Definitions.hex_1e.hex_a7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormStepsLeviElt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical TensorProduct
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Matrix Formalism.L2.SG.Pf.unitaryCongruence
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NormSteps Formalism.L2.SG.Pf.NormSteps.LeviOntoSPf
open Formalism.L2.SG.Pf.NormSteps.LeviOntoSPf.LeviEltPf
variable {D : D7} {X : Formalism.L2.SG.HidaSetting.HidaSetting D} {u : D.what₂.Word}
namespace Formalism.L2.SG.Pf.NormSteps.LeviOntoSPf.LeviEltPf
theorem _root_.solution {η : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F} (hew : η * X.ew = η) : η * sigA X.B.I η = 0 := by
  have h : η * sigA X.B.I η = η * sigA X.B.I η * (X.ew * sigA X.B.I X.ew) := by
    conv_lhs => rw [← hew, map_mul]
    ring
  rw [h, X.ew_orth, mul_zero]
end Formalism.L2.SG.Pf.NormSteps.LeviOntoSPf.LeviEltPf
