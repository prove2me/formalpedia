-- Prove2me | Theorems.hex_48.hex_53.Thm_GlobalTheory_HL_MovedTermPhase_psiInf_exp
-- name    : GlobalTheory.HL.MovedTermPhase.psiInf_exp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T09:13:30.809261+00:00
-- url     : https://prove2.me/theorems/48537a40-91ac-534a-92e2-4133a3a211e2
-- title:
--   Moved Term Phase: psi Inf exp
-- statement:
--   The Moved Term Phase construction uses the psi Inf exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MovedTermLatticeIsGlobalTermPhase.lean#L28-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MovedTermLatticeIsGlobalTermPhase.lean#L28-L42

import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_53.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_VolPin
import Definitions.hex_3d.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_Vanish
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_0f.hex_24.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PlacesOf
import Definitions.hex_f0.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermsOrbitsHeightsAmplitudesInCoordinatesStatement
import Definitions.hex_15.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianLatticeDatumEquivariantFlagIsometriesStatement
import Definitions.hex_99.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiOfEq
import Definitions.hex_54.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalExtend
import Definitions.hex_bf.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MovedRowLatticeTermIsLatticeStatement
import Definitions.hex_09.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitriangularFrameChangeFromLinearAutStatement
import Definitions.hex_df.hex_54.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SimpleRootCoefEqSuperdiagonalSumFramesStatement
import Definitions.hex_82.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitriangularMulInvSuperdiagonalSumSubStatement
import Definitions.hex_28.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalScalarMulEqDifferentGenMulThetaStatement
import Definitions.hex_c0.hex_03.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalTermWeightEqCharacterMulInvStatement
import Definitions.hex_26.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MovedTermLatticeIsLocalTermAtPlaceStatement
import Definitions.hex_f0.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MovedTermLatticeIsGlobalTermPhase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.HL GlobalTheory.LocOver
open scoped Pointwise ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HL GlobalTheory.HL.MovedTermPhase

theorem GlobalTheory.HL.MovedTermPhase.psiInf_exp : ∀ {E : Type} [Field E] [NumberField E] (g : ℕ) (x y : E), Complex.exp (-(2 * Real.pi * Complex.I * ((Algebra.trace ℚ E (x / g) : ℚ) : ℂ))) = (Formalism.L2.SG.PairVal.psiInf g x)⁻¹ ∧ Formalism.L2.SG.PairVal.psiInf g (x - y) = Formalism.L2.SG.PairVal.psiInf g x * (Formalism.L2.SG.PairVal.psiInf g y)⁻¹ := by sorry
