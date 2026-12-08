-- Prove2me | Theorems.hex_39.hex_53.Thm_TCS500_Atlas_TCS0128
-- name    : TCS500.Atlas.TCS0128
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:46:31.272715+00:00
-- url     : https://prove2.me/theorems/3953f48f-8e6a-5676-b12b-3a177b946417
-- title:
--   Exponential complementation lower bounds for unambiguous automata (TCS-0128)
-- statement:
--   Can complementing a binary unambiguous finite automaton require exponentially many states even if the complement may be represented ambiguously? For
--
--   $$
--   C(n)=\max_A\min\{|Q_B|:L(B)=\{0,1\}^{*}\setminus L(A)\},
--   $$
--
--    where $A$ ranges over binary unambiguous automata with between one and $n$ states and $B$ over binary nondeterministic automata, does
--
--   $$
--   \exists c>0\ \forall N\ge1\ \exists n\ge N,\qquad C(n)\ge2^{cn}
--   $$
--
--    hold?
--
--   Both kinds of automaton are finite tuples $(Q,\{0,1\},\Delta,I,F)$, where $Q$ is the state set, $I,F\subseteq Q$ are the initial and final state sets, and $\Delta\subseteq Q\times\{0,1\}\times Q$ is a transition relation. Multiple initial states, missing transitions, unreachable states and empty initial or final sets are allowed. There are no epsilon transitions or duplicate parallel transitions.
--
--   An accepting run on a word $a_1\cdots a_m$ is a state sequence $q_0,\ldots,q_m$ with $q_0\in I$, $q_m\in F$, and $(q_{i-1},a_i,q_i)\in\Delta$ for every $1\leq i\leq m$. A word belongs to the language if it has an accepting run. For the empty word the accepting runs are the states in $I\cap F$. The input automaton is unambiguous when each word has at most one accepting run; there is no restriction on the number of rejecting runs.
--
--   Only the number of states is charged, not transitions, the alphabet description or computation used to construct the automaton. Up to state renaming there are finitely many eligible inputs. Determinization and complementation give an output with at most $2^{n}$ states, so the minimum and maximum defining $C(n)$ exist.
--
--   The function $C(n)$ is the worst-case minimum complement size defined in the statement. The lower bound asks for arbitrarily large input-size bounds, not for a hard example at every size. The constant $c$ is universal; the automaton may depend on the size bound. No construction-time bound is imposed.
--
--   Prove in Lean that one positive $c$ gives $C(n)\ge 2^{cn}$ for arbitrarily large state budgets $n$, even when the complement automaton may be ambiguous. A refutation shows that for every $c>0$, eventually $C(n)<2^{cn}$.
-- source:
--   TCS-0128, Exponential complementation lower bounds for unambiguous automata, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-0128. Michael Raskin Unambiguity in Automata Theory — Better bounds on complementing unambiguous automata, Seminar 21452 (2021), Section 5.11, printed page 70; report published 11 April 2022 https://doi.org/10.4230/DagRep.11.10.57. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/Automata.lean (AtlasA.TCS0128).

import Definitions.hex_ec.hex_7f.Def_TCS500_A_Automata

theorem TCS500.Atlas.TCS0128 :
    AtlasA.TCS0128 := by sorry
