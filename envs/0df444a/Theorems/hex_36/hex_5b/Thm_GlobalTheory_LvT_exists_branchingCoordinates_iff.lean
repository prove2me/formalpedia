-- Prove2me | Theorems.hex_36.hex_5b.Thm_GlobalTheory_LvT_exists_branchingCoordinates_iff
-- name    : GlobalTheory.LvT.exists_branchingCoordinates_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:53:35.434136+00:00
-- url     : https://prove2.me/theorems/365b89f2-a8eb-5022-902c-0469c6f3574b
-- title:
--   Lv T: exists branching Coordinates iff
-- statement:
--   The Lv T construction uses the exists branching Coordinates iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/ExistsBranchingCoordinatesIff.lean#L75-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/ExistsBranchingCoordinatesIff.lean#L75-L80

import Mathlib
import Definitions.hex_d2.hex_74.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LevelChainSharpColumnValuationOwnChainIff
import Definitions.hex_74.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ExistsBranchingCoordinatesIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT
open Formalism.BasicNotions Classical NumberField
open Formalism.MainNotions.product_first_zeroth_parts (Ow tops wsum ten blk nfAll CSpan IntSpan Nm_succ wSh cTw)
variable {D : D7} {u : D.what₂.Word}
variable {X : Ch D u}

theorem GlobalTheory.LvT.exists_branchingCoordinates_iff : (∃ P : Pend (own D u), ArchimedeanSignatureMatching P) ↔ ∃ P : Formalism.MainNotions.product_first_zeroth_parts.Pend D u, Formalism.MainNotions.product_first_zeroth_parts.ArchimedeanSignatureMatching P := by sorry
