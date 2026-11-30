-- Prove2me | Theorems.hex_18.hex_97.Thm_Helfgott_mobiusValuePair066_checked
-- name    : Helfgott.mobiusValuePair066_checked
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-09T02:06:46.69265+00:00
-- url     : https://prove2.me/theorems/1897f2fc-af5f-46f0-a42d-6ff8558bc527
-- title:
--   Mobius factor certificate on [1081344, 1097728)
-- statement:
--   For the fixed candidate Möbius table through 1200000, every prime-flag, prime-factor and Möbius recurrence check succeeds for integers $n$ with $1081344\le n<1097728$. These are finite arithmetic checks; with the other interval certificates and the proved soundness theorem, they identify the complete candidate table with the Möbius function.
-- source:
--   Original finite arithmetic certificate toward O. Ramare, From explicit estimates for primes to explicit estimates for the Mobius function, Acta Arithmetica 157 (2013), section 9, Lemma 9.1. https://www.impan.pl/shop/en/publication/transaction/download/product/82991. Fixed integer tables and kernel-checked interval computations for the Helfgott minor-arc Mobius input. Written by Codex.

import Definitions.hex_d6.hex_6e.Def_Helfgott_MobiusFiniteTable1200001
open Helfgott

namespace Helfgott

theorem mobiusValuePair066_checked : mobiusTreeCheck (mobiusTreeValue 16 mobiusTable1200001) 1200001 9 1081344 (MobiusCertTree.branch mobiusTableBlock132 mobiusTableBlock133) = true := by sorry

end Helfgott
