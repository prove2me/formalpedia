-- Prove2me | Theorems.hex_44.hex_8f.Thm_P2M_GlobalTheory_RowsOrbCard_frF_Xa__b795cf8daaf1
-- name    : P2M_GlobalTheory_RowsOrbCard_frF_Xa__b795cf8daaf1
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:46:32.098505+00:00
-- url     : https://prove2.me/theorems/448f2301-78c1-564a-a107-6fb5cb6839d9
-- title:
--   P2 M Global Theory Rows Orb Card fr F Xa  b795cf8daaf1: P2 M Global Theory Rows Orb Card fr F Xa  b795cf8daaf1
-- statement:
--   The P2 M Global Theory Rows Orb Card fr F Xa  b795cf8daaf1 construction uses the P2 M Global Theory Rows Orb Card fr F Xa  b795cf8daaf1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CardRowAutomorphismsEqLatticeStabilizer.lean#L19-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CardRowAutomorphismsEqLatticeStabilizer.lean#L19-L22

import Mathlib
import Definitions.hex_a5.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HbApply
import Definitions.hex_24.hex_51.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_StabilizerSymmMapsOrthogonal
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
import Definitions.hex_56.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardRowAutomorphismsEqLatticeStabilizer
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
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T : E}

theorem P2M_GlobalTheory_RowsOrbCard_frF_Xa__b795cf8daaf1 (F : FlagG S r T) (hT : T ≠ 0) (k : ℕ) : (GlobalTheory.TypeAsm.frF F hT).Xa k = F.Xa k := by sorry

alias «GlobalTheory».«RowsOrbCard».«frF_Xa'» := P2M_GlobalTheory_RowsOrbCard_frF_Xa__b795cf8daaf1
