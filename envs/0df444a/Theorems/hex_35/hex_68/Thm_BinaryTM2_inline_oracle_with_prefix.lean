-- Prove2me | Theorems.hex_35.hex_68.Thm_BinaryTM2_inline_oracle_with_prefix
-- name    : BinaryTM2.inline_oracle_with_prefix
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-11-27T14:07:59.666996+00:00
-- url     : https://prove2.me/theorems/3568d871-d861-50b6-95f7-f8a0083c2752
-- title:
--   Oracle inlining with an input context on Boolean multistack Turing machines
-- statement:
--   For any Boolean oracle machine $A$ and ordinary Boolean TM2 $S$, one ordinary machine simulates $A$ given a caller input and a separately framed prefix $s$. Each oracle call on $q$ runs $S$ on the raw concatenation $s q$. If those calls take at most $N$ steps for words of length at most $Q$, a $t$-step oracle run is simulated in at most $a(t+1)(N+Q+|s|+1)$ ordinary steps. The prefix can vary with the input.
-- source:
--   Auxiliary machine-composition theorem for High-Multiplicity Bin Packing, Lemmas 5 and 8.

import Mathlib
import Definitions.hex_45.hex_18.Def_HMBinPacking_OracleMachine
import Definitions.hex_08.hex_69.Def_HMBinPacking_OutputsWithin

namespace BinaryTM2

theorem inline_oracle_with_prefix (A : HMBinPacking.OracleMachine) (S : Turing.TM2ComputableAux Bool Bool) :
    ∃ (M : Turing.TM2ComputableAux Bool Bool) (a : ℕ), ∀ (O : List Bool → List Bool)
      (s x y : List Bool) (t Q N : ℕ), HMBinPacking.ORunsWithin A O x y t Q →
      (∀ q : List Bool, q.length ≤ Q → HMBinPacking.OutputsWithin S (s++q) (O q) N) →
      HMBinPacking.OutputsWithin M (s.flatMap (fun b => [true,b]) ++ false::x) y
        (a*(t+1)*(N+Q+s.length+1)) := by sorry

end BinaryTM2
