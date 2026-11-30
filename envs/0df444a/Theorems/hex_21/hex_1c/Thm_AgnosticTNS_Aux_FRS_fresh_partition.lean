-- Prove2me | Theorems.hex_21.hex_1c.Thm_AgnosticTNS_Aux_FRS_fresh_partition
-- name    : AgnosticTNS.Aux.FRS.fresh_partition
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:09:18.631135+00:00
-- url     : https://prove2.me/theorems/211cdc48-4fda-5da2-a18e-3a8637f975aa
-- title:
--   Fresh sets partition $[n]$; the dependency tree has at most $n$ leaves
-- statement:
--   Let $(S_i,I_i,F_i)_{i=1}^L$ be a learning sequence for a graph on the vertex set $[n]$ (Definition 2.3). Then:
--
--   1. The fresh sets partition $[n]$: every vertex $v\in[n]$ lies in $F_i$ for exactly one step $i$.
--   2. The dependency tree has at most $n$ leaves: $|\{i\in[L]:I_i=\emptyset\}|\le n$.
--
--   Both facts are stated in Remark 2.6, where they bound the length of a normalised learning sequence. A leaf step has $S_i=F_i\neq\emptyset$, so distinct leaves own disjoint nonempty sets of fresh vertices.
--
--   **Formalization Note** Steps are indexed by `Fin Ls.L`; a leaf of the dependency tree is a step with no children, `Ls.I i = ∅`.
-- source:
--   Caro–McHugh–Strelchuk, Efficient Agnostic Learning of Tensor Network States (STOC 2027 submission #1106), Remark 2.6 (Length of a learning sequence), p.14

import Mathlib
import Definitions.hex_ea.hex_25.Def_AgnosticTNS_LearningSequence
open AgnosticTNS

namespace AgnosticTNS.Aux.FRS

theorem fresh_partition {n : ℕ} (Ls : LearningSequence n) :
    (∀ v : Fin n, ∃! i, v ∈ Ls.F i) ∧
      (Finset.univ.filter fun i => Ls.I i = ∅).card ≤ n := by sorry

end AgnosticTNS.Aux.FRS
