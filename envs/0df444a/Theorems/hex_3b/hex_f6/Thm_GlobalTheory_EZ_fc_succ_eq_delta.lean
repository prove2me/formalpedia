-- Prove2me | Theorems.hex_3b.hex_f6.Thm_GlobalTheory_EZ_fc_succ_eq_delta
-- name    : GlobalTheory.EZ.fc_succ_eq_delta
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:24:46.003054+00:00
-- url     : https://prove2.me/theorems/3bf6d5a0-a96b-5126-876a-c8ecd0b68156
-- title:
--   EZ: fc succ eq delta
-- statement:
--   The EZ construction uses the fc succ eq delta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HomogeneousClassSubstitution.lean#L8-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HomogeneousClassSubstitution.lean#L8-L17

import Mathlib
import Definitions.hex_13.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasTotalBiChains
import Definitions.hex_d1.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomogeneousClassSubstitution
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits Opposite AlgebraicTopology GlobalTheory.EZ
universe u v
open GlobalTheory GlobalTheory.EZ

theorem GlobalTheory.EZ.fc_succ_eq_delta (n : ℕ) (i : Fin (n + 2)) : fc (n + 1) n i = SimplexCategory.δ i := by sorry
