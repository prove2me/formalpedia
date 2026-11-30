-- Prove2me | Theorems.hex_37.hex_a0.Thm_GlobalTheory_ValCount_vord_zpow
-- name    : GlobalTheory.ValCount.vord_zpow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:29:10.984881+00:00
-- url     : https://prove2.me/theorems/37a0f645-dc64-458f-9957-3edd9afcdce4
-- title:
--   Val Count: vord zpow
-- statement:
--   The Val Count construction uses the vord zpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/ValCount.lean#L59-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/ValCount.lean#L59-L62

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

theorem GlobalTheory.ValCount.vord_zpow (V : ValuationSubring L) (x : L) (n : ℤ) : vord V (x ^ n) = n * vord V x := by sorry
