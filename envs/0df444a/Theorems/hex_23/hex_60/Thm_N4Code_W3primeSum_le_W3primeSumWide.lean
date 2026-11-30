-- Prove2me | Theorems.hex_23.hex_60.Thm_N4Code_W3primeSum_le_W3primeSumWide
-- name    : N4Code.W3primeSum_le_W3primeSumWide
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:44:11.3742+00:00
-- url     : https://prove2.me/theorems/23603371-b985-4425-a1ab-5408a3fa0a38
-- title:
--   N4 Code: W3prime Sum le W3prime Sum Wide
-- statement:
--   The narrow-range W3' sum is no larger than the wide-range one (the extra
--   terms in the narrow range have zero |3| factor, and the wide range adds only
--   nonnegative terms).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L2184-L2254
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L2184-L2254

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.W3primeSum_le_W3primeSumWide {n : ℕ} (C : Code n) (d : ℕ)
    (hpar36 : Even (count C 3) ↔ Even (count C 6)) (h36 : count C 3 ≤ count C 6) :
    W3primeSum C d ≤ W3primeSumWide C d := by sorry
