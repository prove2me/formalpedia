-- Prove2me | Theorems.hex_0b.hex_4f.Thm_GlobalTheory_SpreadOut_prod_not_mem
-- name    : GlobalTheory.SpreadOut.prod_not_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:03:27.858617+00:00
-- url     : https://prove2.me/theorems/0b4f82d3-6050-44e8-b968-c805015ae8ab
-- title:
--   Spread Out: prod not mem
-- statement:
--   The Spread Out construction uses the prod not mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNumDen.lean#L13-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNumDen.lean#L13-L15

import Mathlib
import Definitions.hex_d2.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNumDen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory
open GlobalTheory.SpreadOut

theorem GlobalTheory.SpreadOut.prod_not_mem {T : Type} [CommRing T] {ι : Type} (p : Ideal T) [p.IsPrime]
    (S : Finset ι) (g : ι → T) (h : ∀ i ∈ S, g i ∉ p) : ∏ i ∈ S, g i ∉ p := by sorry
