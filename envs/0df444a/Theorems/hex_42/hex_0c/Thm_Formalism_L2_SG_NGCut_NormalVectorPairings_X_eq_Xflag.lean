-- Prove2me | Theorems.hex_42.hex_0c.Thm_Formalism_L2_SG_NGCut_NormalVectorPairings_X_eq_Xflag
-- name    : Formalism.L2.SG.NGCut.NormalVectorPairings.X_eq_Xflag
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:42:42.154477+00:00
-- url     : https://prove2.me/theorems/420ca5df-76a2-57aa-b20f-f1086789e21e
-- title:
--   Normal Vector Pairings: X eq Xflag
-- statement:
--   The Normal Vector Pairings construction uses the X eq Xflag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/SymmMemOfMem.lean#L41-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/SymmMemOfMem.lean#L41-L42

import Mathlib
import Definitions.hex_f1.hex_0b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_UnitaryNormalVectorCount
import Definitions.hex_6c.hex_9e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_TauExists
import Definitions.hex_52.hex_e8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SymmMemOfMem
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
open Module Matrix
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.FourierDecayAlt
  Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.NGCut Formalism.L2.SG.TermOp
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NGCut Formalism.L2.SG.NGCut.NormalVectorPairings
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {T : D.host.E} (F : LFlag (VS D) D.R.rS T)

theorem Formalism.L2.SG.NGCut.NormalVectorPairings.X_eq_Xflag : Xsp F = Xflag F D.R.rS := by sorry
