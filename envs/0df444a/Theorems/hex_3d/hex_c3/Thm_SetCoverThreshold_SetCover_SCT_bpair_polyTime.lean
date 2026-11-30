-- Prove2me | Theorems.hex_3d.hex_c3.Thm_SetCoverThreshold_SetCover_SCT_bpair_polyTime
-- name    : SetCoverThreshold.SetCover.SCT.bpair_polyTime
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T19:52:39.618305+00:00
-- url     : https://prove2.me/theorems/3dc3c228-1719-49a7-9866-73506ab99d4e
-- title:
--   Pairing of polynomial-time bit-valued functions
-- statement:
--   If $f,g : A^*\to\{0,1\}^*$ are polynomial-time computable, then so is
--   $$x\mapsto \mathrm{bpair}(f(x),g(x)),$$
--   where $\mathrm{bpair}(u,v)$ writes each bit $b$ of $u$ as $10b$, then a separator $0$, then each bit $b$ of $v$ as $11b$.
--
--   This is the pairing used to pass several intermediate results to the next stage of a polynomial-time pipeline.
--
--   **Formalization Note** Machines are the one-tape Turing machines of `CookPvsNP`; the encodings `encList`, `encPair`, `encBool`, `encUnary`, `encBits` are those of Complexitylib. The objects $\mathrm{qbound}$, $\mathrm{padQ}$, $\mathrm{mealy}$, $\mathrm{bpair}$, $\mathrm{rawInst}$, $\mathrm{buildCNF}$, … are defined in the platform definition `SetCoverThreshold_SetCover_SCT_Defs`.
-- source:
--   Feige 1998, A Threshold of ln n for Approximating Set Cover, J. ACM 45(4):634-652, general fact used in Section 4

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

theorem bpair_polyTime {A : Type} [Fintype A] (f g : List A → List Bool)
    (hf : PolyTimeComputable f) (hg : PolyTimeComputable g) :
    PolyTimeComputable (fun x => bpair (f x) (g x)) := by sorry

end SetCoverThreshold.SetCover.SCT
