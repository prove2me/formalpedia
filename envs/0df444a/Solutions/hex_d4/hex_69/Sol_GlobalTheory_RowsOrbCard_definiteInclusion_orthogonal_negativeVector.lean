-- Prove2me | solution 1 for GlobalTheory.RowsOrbCard.definiteInclusion_orthogonal_negativeVector
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T01:11:09.397035+00:00
-- url     : https://prove2.me/submissions/aea3dbc8-5e68-4536-af2b-5a07caeb6817

import Mathlib
import Definitions.hex_a5.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HbApply
import Definitions.hex_24.hex_51.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_StabilizerSymmMapsOrthogonal
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
import Definitions.hex_56.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardRowAutomorphismsEqLatticeStabilizer
import Theorems.hex_30.hex_4c.Thm_GlobalTheory_RowsOrbCard_iota_apply
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.RowsOrbCard
open GlobalTheory.RowsOrb
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
namespace GlobalTheory.RowsOrbCard
theorem _root_.solution : iota X u (zb X u) = PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.zbar D (X.Fu u) := by
  rw [iota_apply, PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.zbar]
  congr 1
  apply Subtype.ext
  exact (X.flagZVector u).symm
end GlobalTheory.RowsOrbCard
