-- Prove2me | Theorems.hex_1f.hex_ca.Thm_GlobalTheory_PlaceProj_exists_idem_seq
-- name    : GlobalTheory.PlaceProj.exists_idem_seq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T01:16:01.421874+00:00
-- url     : https://prove2.me/theorems/1fca229e-5e6b-5e41-a191-61374b8c40c0
-- title:
--   Place Proj: exists idem seq
-- statement:
--   The Place Proj construction uses the exists idem seq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/ExistsNotMemForallMem.lean#L368-L397
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/ExistsNotMemForallMem.lean#L368-L397

import Mathlib
import Definitions.hex_42.hex_8b.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieFB
import Definitions.hex_5d.hex_a6.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_LinEig
import Definitions.hex_6e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsNotMemForallMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism.L2.FormalSeriesBounds Matrix
open GlobalTheory GlobalTheory.PlaceProj

theorem GlobalTheory.PlaceProj.exists_idem_seq {O : Type} [CommRing O] (l ε : O) (hε : ∃ y, ε * ε - ε = l * y) :
    ∃ a : ℕ → O, (∀ n, ∃ y, a (n + 1) - a n = l ^ n * y) ∧ (∀ n, ∃ y, a n * a n - a n = l ^ n * y) ∧
      ∀ n, ∃ y, a n - ε = l * y := by sorry
