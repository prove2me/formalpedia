-- Prove2me | Theorems.hex_02.hex_33.Thm_SetCoverThreshold_SetCover_SCT_hcode_isCode
-- name    : SetCoverThreshold.SetCover.SCT.hcode_isCode
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T19:52:23.936133+00:00
-- url     : https://prove2.me/theorems/0233c73c-3d2d-4ee3-8b09-a7945c79e043
-- title:
--   Hadamard-type binary code with the required properties
-- statement:
--   Let $k<2^t$ and $s\in\mathbb N$. The code $\mathrm{hcode}_t$ assigns to $i<k$ the word of length $2^t s$ whose $j$-th bit is the parity of $\langle i+1, j \bmod 2^t\rangle$ (inner product of binary digits). It satisfies the code conditions of Feige's Section 4 (`IsCode`): every code word has weight $\ell/2$ and any two distinct code words are at Hamming distance at least $\ell/3$, where $\ell=2^t s$.
--
--   **Formalization Note** Machines are the one-tape Turing machines of `CookPvsNP`; the encodings `encList`, `encPair`, `encBool`, `encUnary`, `encBits` are those of Complexitylib. The objects $\mathrm{qbound}$, $\mathrm{padQ}$, $\mathrm{mealy}$, $\mathrm{bpair}$, $\mathrm{rawInst}$, $\mathrm{buildCNF}$, … are defined in the platform definition `SetCoverThreshold_SetCover_SCT_Defs`.
-- source:
--   Feige 1998, A Threshold of ln n for Approximating Set Cover, J. ACM 45(4):634-652, Section 4, p. 645 (binary code with k code words of length ℓ, weight ℓ/2, distance ≥ ℓ/3)

import Definitions.hex_7e.hex_be.Def_SetCoverThreshold_SetCover_SCT_Defs
import Definitions.hex_00.hex_9d.Def_SetCoverThreshold_SetCover_Reduction
import Definitions.hex_11.hex_5c.Def_SetCoverThreshold_SetCover_Theorem44
import Definitions.hex_4c.hex_2a.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_PolyTime
import Definitions.hex_e2.hex_c7.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_List
import Definitions.hex_39.hex_ac.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Pair
import Definitions.hex_a1.hex_1a.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Bool
import Definitions.hex_07.hex_e0.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Unary

set_option autoImplicit false

namespace SetCoverThreshold.SetCover.SCT

open CookPvsNP Turing.MultiTapeTM

theorem hcode_isCode (t k s : ℕ) (hk : k < 2 ^ t) :
    IsCode (2 ^ t * s) k (fun (i : Fin k) (j : Fin (2 ^ t * s)) => hcodeRaw t i j) := by sorry

end SetCoverThreshold.SetCover.SCT
