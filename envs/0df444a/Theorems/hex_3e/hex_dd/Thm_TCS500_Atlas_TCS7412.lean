-- Prove2me | Theorems.hex_3e.hex_dd.Thm_TCS500_Atlas_TCS7412
-- name    : TCS500.Atlas.TCS7412
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:54:45.101338+00:00
-- url     : https://prove2.me/theorems/3eddeacc-4fae-55b3-a5bc-b6dbf95c9c6d
-- title:
--   Isomorphism of tree-automatic ordinals without addition (TCS-7412)
-- statement:
--   Is there an algorithm which, given two injective finite-tree-automatic presentations promised to describe well-orders using only their domain and strict order relations, decides whether those well-orders are isomorphic?
--
--   A code is a finite rooted ordered binary tree with labels in a finite alphabet. Every node has either zero or two children. A finite bottom-up tree automaton assigns a state to a leaf from its label, and to an internal node from its label and its children’s states; acceptance means the root receives a designated accepting state in some run. A presentation consists of an automaton for a language D of codes and an automaton for the relation < on D. To recognize a pair, read their convolution: use the union of their tree domains and pad a missing component by a new blank symbol.
--
--   Codes are the elements themselves, so distinct accepted trees represent distinct elements; no quotient or equality automaton is supplied. The promise is that < is a strict linear order on D and every nonempty subset of D has a least element. Empty D is allowed and denotes ordinal zero. The promise is semantic, not a finite proof or ordinal notation attached to the input. Isomorphism means existence of a bijection between the domains preserving and reflecting <. Only domain and order automata are supplied: there is no presentation of ordinal addition.
--
--   A decision procedure must halt and be correct on every pair satisfying the promise. It may behave arbitrarily on inputs violating it. No complexity bound is requested, and the task does not include deciding whether an arbitrary presentation is well-founded.
--
--   Give a complete Lean-checked promise-decision algorithm with termination and correctness on all well-order presentations, or a complete undecidability proof whose reduction always produces valid well-order presentations. A procedure requiring an additional automaton for ordinal addition does not meet the input specification.
-- source:
--   TCS-7412, Isomorphism of tree-automatic ordinals without addition, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-7412. Sanjay Jain; Bakhadyr Khoussainov; Philipp Schlicht; Frank Stephan The isomorphism problem for tree-automatic ordinals with addition, Introduction and §2 definitions; addition-enriched theorem. https://arxiv.org/pdf/1810.13153. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/Transducers.lean (AtlasA.TCS7412).

import Definitions.hex_f6.hex_e0.Def_TCS500_A_Transducers

theorem TCS500.Atlas.TCS7412 :
    AtlasA.TCS7412 := by sorry
