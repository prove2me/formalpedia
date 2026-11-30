-- Prove2me | Theorems.hex_06.hex_00.Thm_SetCoverThreshold_MaxCover_MCT_build_exists
-- name    : SetCoverThreshold.MaxCover.MCT.build_exists
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T19:56:58.034928+00:00
-- url     : https://prove2.me/theorems/060071ff-d7fe-54bd-b3f5-0c7160ae36d8
-- title:
--   The explicit §5 max k′-cover instance is built in polynomial time
-- statement:
--   Fix numbers $\ell,k$ and a $k\times\ell$ table of code bits. There is a function $G$, computable in polynomial time by a multi-tape machine (Complexitylib's `ComputableInPolyTime`), that maps every raw CNF formula $F$ to the bit code of the encoding of the explicit max $k'$-cover instance `mcRaw F ℓ k tab`:
--
--   $$G(F)=\mathrm{encOB}\big(\mathrm{encodeOB}(\mathrm{mcRaw}(F,\ell,k,\mathrm{tab}))\big).$$
--
--   For constant $\ell$ and $k$ the instance has $(3M)^\ell k^{2^\ell}$ points and polynomially many sets, so this is the polynomial running time of Feige's reduction (p. 649).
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

theorem build_exists (ℓ k : ℕ) (tab : List (List Bool)) :
    ∃ G : List (List (Bool × ℕ)) → List Bool,
      ComputableInPolyTime G (encList (encList (encPair encBool encUnary))) encBits ∧
      ∀ cl, G cl = encOB (encodeOB (mcRaw cl ℓ k tab)) := by sorry

end SetCoverThreshold.MaxCover.MCT
