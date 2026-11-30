-- Prove2me | Theorems.hex_04.hex_3b.Thm_P2M_LateralTheory_DivDb_RepPf_min__congr_7c769a257ba4
-- name    : P2M_LateralTheory_DivDb_RepPf_min__congr_7c769a257ba4
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T18:48:35.56472+00:00
-- url     : https://prove2.me/theorems/043bbb1f-9d62-5efb-8043-ecde8f94108e
-- title:
--   P2 M Lateral Theory Div Db Rep Pf min  congr 7c769a257ba4: P2 M Lateral Theory Div Db Rep Pf min  congr 7c769a257ba4
-- statement:
--   The P2 M Lateral Theory Div Db Rep Pf min  congr 7c769a257ba4 construction uses the P2 M Lateral Theory Div Db Rep Pf min  congr 7c769a257ba4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/MinCongr.lean#L117-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/MinCongr.lean#L117-L119

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_a9.hex_02.Def_Development_EtaleCohomology_DivisorCycles_MinCongr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.AutomorphicGaloisHodgeTate.Div
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.RepPf
variable {C : Type} [Field C] {N n : ℕ}
variable {p : Fin n → Mat C N} {E : Fin n → Fin n → Mat C N}

theorem P2M_LateralTheory_DivDb_RepPf_min__congr_7c769a257ba4 {s t : Finset (Fin n)} (h : s.Nonempty) (h' : t.Nonempty) (e : s = t) :
    s.min' h = t.min' h' := by sorry

alias «LateralTheory».«DivDb».«RepPf».«min'_congr» := P2M_LateralTheory_DivDb_RepPf_min__congr_7c769a257ba4
