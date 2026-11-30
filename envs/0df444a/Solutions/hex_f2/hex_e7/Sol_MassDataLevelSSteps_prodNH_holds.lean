-- Prove2me | solution 1 for MassDataLevelSSteps.prodNH_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:18:11.096365+00:00
-- url     : https://prove2.me/submissions/e661b4ca-09b6-4078-9563-f8a23fe47a4d

import Mathlib
import Definitions.hex_78.hex_30.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_GlobLevelSOf
import Definitions.hex_1f.hex_2c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicLocalCompactness_T2SpaceTensorProductFiniteExtension
import Definitions.hex_4c.hex_bc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_TopoAF
import Definitions.hex_bd.hex_b3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_ProdNH
import Theorems.hex_6b.hex_ed.Thm_MassDataLevelSSteps_ProdW_prodNH_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataLevelSSteps
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.TypedSets
namespace MassDataLevelSSteps
theorem _root_.solution : ProdNH := by
  intro D X w
  have : FiniteDimensional X.B.I.F X.B.I.E :=
    Module.finite_of_finrank_pos (by rw [X.B.I.cm.deg2]; norm_num)
  exact ProdW.prodNH_of X.B.I.cm.sig X.B.I.J _ (X.measW w) (X.measW_norm w)
end MassDataLevelSSteps
