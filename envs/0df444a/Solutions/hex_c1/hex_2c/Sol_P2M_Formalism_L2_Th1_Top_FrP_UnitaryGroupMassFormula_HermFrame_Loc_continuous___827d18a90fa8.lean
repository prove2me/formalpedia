-- Prove2me | solution 1 for P2M_Formalism_L2_Th1_Top_FrP_UnitaryGroupMassFormula_HermFrame_Loc_continuous___827d18a90fa8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T17:07:11.37169+00:00
-- url     : https://prove2.me/submissions/c894692d-8d21-4ee0-97ad-865f97af87c1

import Definitions.hex_58.hex_3e.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_HermitianBlockFrames_IsUnitaryK
import Definitions.hex_f2.hex_80.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_HermitianBlockFrames_LocPad
import Theorems.hex_e9.hex_b6.Thm_P2M_Formalism_L2_Th1_Top_FrP_UnitaryGroupMassFormula_HermFrame_Loc_norm___fdfe0e95e646

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.Top Formalism.L2.Th1.Top.FrP Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame.Loc
open Formalism.L2.Th1.Top.FrP
variable (l : ℕ) [Fact l.Prime]
namespace Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame.Loc
theorem _root_.solution : Continuous (φ l) := by
  exact (AddMonoidHomClass.isometry_of_norm (φ l) (norm_φ l)).continuous
end Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame.Loc
