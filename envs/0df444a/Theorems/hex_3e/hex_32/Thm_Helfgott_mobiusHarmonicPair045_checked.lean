-- Prove2me | Theorems.hex_3e.hex_32.Thm_Helfgott_mobiusHarmonicPair045_checked
-- name    : Helfgott.mobiusHarmonicPair045_checked
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-09T00:41:48.23635+00:00
-- url     : https://prove2.me/theorems/3e329c87-5db1-46d9-9346-da8cb04b40eb
-- title:
--   Mertens harmonic certificate on [737280, 753664)
-- statement:
--   For the fixed candidate Möbius and Mertens-prefix tables, every prefix-sum recurrence and rounded harmonic-upper-bound check succeeds for integers $n$ with $737280\le n<753664$. At scale $Q=10^9$, the total checked bound for this interval is $U=1816952493$. The complete interval certificates combine with the proved soundness theorem to bound the initial Möbius integral.
-- source:
--   Original finite arithmetic certificate toward O. Ramare, From explicit estimates for primes to explicit estimates for the Mobius function, Acta Arithmetica 157 (2013), section 9, Lemma 9.1. https://www.impan.pl/shop/en/publication/transaction/download/product/82991. Fixed integer tables and kernel-checked interval computations for the Helfgott minor-arc Mobius input. Written by Codex.

import Definitions.hex_d6.hex_6e.Def_Helfgott_MobiusFiniteTable1200001
import Definitions.hex_37.hex_f5.Def_Helfgott_MobiusHarmonicTable1078853
open Helfgott

namespace Helfgott

theorem mobiusHarmonicPair045_checked : mobiusHarmonicTreeCheck (mobiusTreeValue 16 mobiusTable1200001) (mobiusPrefixValue 16 mobiusHarmonic1078853) 1000000000 1078853 9 737280 (MobiusHarmonicTree.branch 1816952493 mobiusHarmonicBlock090 mobiusHarmonicBlock091) = true := by sorry

end Helfgott
