-- Prove2me | Theorems.hex_13.hex_4e.Thm_BinaryTreeAutomata_SetQuery_set_query_machine
-- name    : BinaryTreeAutomata.SetQuery.set_query_machine
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-11-28T07:22:14.269831+00:00
-- url     : https://prove2.me/theorems/134ee36a-81bb-484d-b1cd-689a29429124
-- title:
--   Boolean operations and monadic projection on leaf-labelled binary terms, with a uniform Turing interpreter
-- statement:
--   For a query generated from supplied atomic tree automata by negation, conjunction and existential set quantification over leaf occurrences, one binary Turing machine decides the query on its explicit compiled table input. Its clock is $32(k+1)^3(m+1)$ for $k$ enumerated compiled states and $m$ term nodes.
-- source:
--   Chakraborty, Ordyniak and Siebertz, Model Checking for Metric Extensions of Monadic Second-Order Logic, arXiv:2610.41974, Definition 2.7 and Theorem 2.8, pp. 16-17. Auxiliary bit-complexity lemma.

import Mathlib
import Definitions.hex_33.hex_b9.Def_BinaryTreeAutomata_SetQueries
import Definitions.hex_08.hex_69.Def_HMBinPacking_OutputsWithin
open BinaryTreeAutomata

namespace BinaryTreeAutomata.SetQuery

theorem set_query_machine :
    ∃ M : Turing.TM2ComputableAux Bool Bool, ∀ (L B : Type) (p : SetQuery B L) (t : Term L B),
      ∃ answer : Bool, (answer = true ↔ p.Holds t) ∧
        HMBinPacking.OutputsWithin M (p.compile.acceptingTables t).encode [answer]
          (32 * (p.compile.states.length+1)^3 * (t.nodes+1)) := by sorry

end BinaryTreeAutomata.SetQuery
