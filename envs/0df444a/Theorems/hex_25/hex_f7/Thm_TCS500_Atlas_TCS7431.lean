-- Prove2me | Theorems.hex_25.hex_f7.Thm_TCS500_Atlas_TCS7431
-- name    : TCS500.Atlas.TCS7431
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:55:20.029009+00:00
-- url     : https://prove2.me/theorems/25f7efaf-e816-507b-986b-298e96ee4e6a
-- title:
--   Decidability of the nondeterministic tree-automaton index problem (TCS-7431)
-- statement:
--   Is it decidable, given a nondeterministic parity automaton A on infinite full binary trees and a nonempty integer priority interval J={i,…,j}, whether some nondeterministic parity tree automaton over the same alphabet, using only priorities in J, recognizes exactly the same language as A?
--
--   An input tree is a function from finite binary strings to a supplied finite nonempty alphabet Sigma. An automaton has a finite state set Q, an initial state q0, a transition relation Delta contained in Q×Sigma×Q×Q, and a map assigning a nonnegative integer priority to each state. A run labels every tree node by a state, starts with q0, and at each node obeys one transition specifying the left and right child states. A run accepts if, on every infinite branch, the largest priority appearing infinitely often is even. A tree is accepted if at least one accepting run exists. Missing transitions simply preclude a run.
--
--   All tables and priorities are explicit finite input data; i and j are binary integers with 0≤i≤j. The sought automaton may have any finite number of states and need not use every priority in J. Equivalence quantifies over all infinite Sigma-labelled binary trees. The decision algorithm is a total Turing machine with no complexity bound. The max-even convention is fixed for both automata; shifting or reversing priorities must preserve this convention and the target interval.
--
--   Give a complete Lean-checked decision procedure for all such inputs, or prove undecidability. A characterization with an undecided boundedness condition is insufficient. Results restricted to deterministic, alternating or word automata do not answer the nondeterministic tree problem.
-- source:
--   TCS-7431, Decidability of the nondeterministic tree-automaton index problem, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-7431. Olivier Idir; Karoliina Lehtinen Using Games and Universal Trees to Characterise the Nondeterministic Index of Tree Languages, Abstract and nondeterministic index problem. https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ICALP.2025.160. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/Trees.lean (AtlasA.TCS7431).

import Definitions.hex_5e.hex_8f.Def_TCS500_A_Streams

theorem TCS500.Atlas.TCS7431 :
    AtlasA.TCS7431 := by sorry
