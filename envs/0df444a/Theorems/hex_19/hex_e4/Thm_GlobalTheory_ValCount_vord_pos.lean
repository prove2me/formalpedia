-- Prove2me | Theorems.hex_19.hex_e4.Thm_GlobalTheory_ValCount_vord_pos
-- name    : GlobalTheory.ValCount.vord_pos
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:12:47.610565+00:00
-- url     : https://prove2.me/theorems/19e48c2d-9731-419c-870b-ec0109f68b1a
-- title:
--   Val Count: vord pos
-- statement:
--   The Val Count construction uses the vord pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/ValCount.lean#L103-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/ValCount.lean#L103-L112

import Mathlib
import Definitions.hex_93.hex_da.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ValCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open IsLocalRing
open GlobalTheory GlobalTheory.ValCount
variable {K L : Type} [Field K] [Field L]

theorem GlobalTheory.ValCount.vord_pos (V : ValuationSubring L) [IsDiscreteValuationRing V] {x : L} (h0 : x ≠ 0) (hx : x ∈ V.nonunits) :
    0 < vord V x := by sorry
