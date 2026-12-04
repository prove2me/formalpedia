-- Prove2me | Theorems.hex_48.hex_1e.Thm_P2M_GlobalTheory_Unfold_Inter_range_le_M__78b95d25fa7e
-- name    : P2M_GlobalTheory_Unfold_Inter_range_le_M__78b95d25fa7e
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T18:28:39.613149+00:00
-- url     : https://prove2.me/theorems/481e77a5-657e-5629-a0c0-65f44aaa414e
-- title:
--   P2 M Global Theory Unfold Inter range le M  78b95d25fa7e: P2 M Global Theory Unfold Inter range le M  78b95d25fa7e
-- statement:
--   The P2 M Global Theory Unfold Inter range le M  78b95d25fa7e construction uses the P2 M Global Theory Unfold Inter range le M  78b95d25fa7e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsUniqueIsometryFixingBothFramesOfFrameAdapt.lean#L153-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsUniqueIsometryFixingBothFramesOfFrameAdapt.lean#L153-L154

import Mathlib
import Definitions.hex_67.hex_44.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_PtMatIsUnit
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_38.hex_15.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniqueIsometryFixingBothFramesOfFrameAdapt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Unfold GlobalTheory.Unfold.Inter
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}

theorem P2M_GlobalTheory_Unfold_Inter_range_le_M__78b95d25fa7e (F : FlagG S r T) (F' : FlagG S r T') : LinearMap.range (comb F') ≤ Msp F F' := by sorry

alias «GlobalTheory».«Unfold».«Inter».«range_le_M'» := P2M_GlobalTheory_Unfold_Inter_range_le_M__78b95d25fa7e
