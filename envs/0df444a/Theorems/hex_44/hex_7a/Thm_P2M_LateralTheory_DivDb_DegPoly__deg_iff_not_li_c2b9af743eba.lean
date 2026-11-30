-- Prove2me | Theorems.hex_44.hex_7a.Thm_P2M_LateralTheory_DivDb_DegPoly__deg_iff_not_li_c2b9af743eba
-- name    : P2M_LateralTheory_DivDb_DegPoly__deg_iff_not_li_c2b9af743eba
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T18:50:07.197362+00:00
-- url     : https://prove2.me/theorems/447a3b5c-eee9-58f7-8136-3560b7462ece
-- title:
--   P2 M Lateral Theory Div Db Deg Poly  deg iff not li c2b9af743eba: P2 M Lateral Theory Div Db Deg Poly  deg iff not li c2b9af743eba
-- statement:
--   The P2 M Lateral Theory Div Db Deg Poly  deg iff not li c2b9af743eba construction uses the P2 M Lateral Theory Div Db Deg Poly  deg iff not li c2b9af743eba property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/DegPoly2.lean#L56-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/DegPoly2.lean#L56-L101

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_20.hex_98.Def_Development_EtaleCohomology_DivisorCycles_DegPoly2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.DegPoly₂

theorem P2M_LateralTheory_DivDb_DegPoly__deg_iff_not_li_c2b9af743eba {F : Type} [Field F] {N n : ℕ} (x : Mat F N) :
    Deg n x ↔ ¬ LinearIndependent F (fun (b : Fin (n+1)) (p : Fin N × Fin N) => (x ^ (b : ℕ)) p.1 p.2) := by sorry

alias «LateralTheory».«DivDb».«DegPoly₂».«deg_iff_not_li» := P2M_LateralTheory_DivDb_DegPoly__deg_iff_not_li_c2b9af743eba
