-- Prove2me | Theorems.hex_06.hex_a4.Thm_SetCoverThreshold_MaxCover_MCT_parseCNF_exists
-- name    : SetCoverThreshold.MaxCover.MCT.parseCNF_exists
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T19:57:25.815278+00:00
-- url     : https://prove2.me/theorems/06a43525-5950-481b-83cb-74e211bc3176
-- title:
--   Parsing CNF codes is polynomial time (Complexitylib)
-- statement:
--   There is a function $p$ from bit strings to raw CNF formulas (lists of clauses, each a list of literals $(b,v)$) that is computable in polynomial time by a multi-tape machine (Complexitylib's `ComputableInPolyTime`, with the standard list/pair/unary encodings) and inverts the bit code of the CNF encoding: for every CNF formula $F$,
--
--   $$p\big(\mathrm{bits}(\mathrm{encodeCNF}(F))\big)=F,$$
--
--   where $\mathrm{bits}$ writes each of the four CNF symbols as two bits.
--
--   This is the input stage of the polynomial-time reduction from MAX 3SAT-5 to max $k$-cover.
-- source:
--   Feige 1998, A threshold of ln n for approximating set cover, J. ACM 45(4) 634–652, https://doi.org/10.1145/285055.285059, p. 649, proof of Theorem 5.3 (the reduction is polynomial for constant k and ℓ)

import Mathlib
import Definitions.hex_7c.hex_6b.Def_CookPvsNP_defs
import Definitions.hex_9d.hex_14.Def_SetCoverThreshold_MaxCover_Explicit
import Definitions.hex_4c.hex_2a.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_PolyTime
import Definitions.hex_e2.hex_c7.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_List
import Definitions.hex_39.hex_ac.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Pair
import Definitions.hex_a1.hex_1a.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Bool
import Definitions.hex_07.hex_e0.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Unary

namespace SetCoverThreshold.MaxCover.MCT

open CookPvsNP Turing.MultiTapeTM

theorem parseCNF_exists : ∃ pY : List Bool → List (List (Bool × ℕ)),
    ComputableInPolyTime pY encBits (encList (encList (encPair encBool encUnary))) ∧
      ∀ F : CNF, pY ((encodeCNF F).flatMap satBits) = F := by sorry

end SetCoverThreshold.MaxCover.MCT
