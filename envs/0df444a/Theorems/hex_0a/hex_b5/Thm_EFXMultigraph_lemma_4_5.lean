-- Prove2me | Theorems.hex_0a.hex_b5.Thm_EFXMultigraph_lemma_4_5
-- name    : EFXMultigraph.lemma_4_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T20:59:25.358215+00:00
-- url     : https://prove2.me/theorems/0ab5774e-422b-567f-9cb1-7dcd26b2f452
-- title:
--   Lemma 4.5 — Algorithm 4 turns a simple allocation into a simple height-one allocation in polynomial time
-- statement:
--   Lemma 4.5 (arXiv:2606.18665v1, p. 14). Executing Algorithm 4 on a simple allocation $X$ produces a simple height-one allocation in polynomial time, assuming that the unit bundles are given as input.
--
--   Differences from the source:
--   - reading: Choose(i): the most valuable unallocated unit bundle for agent i (Def. 2.13) → IsChoose: a most valuable unallocated bundle among the unit bundles a_{i,j}, b_{j,i} (j ≠ i) that agent i may hold (Def. 2.4); ∅ if there is none (only possible for n = 1); reason: the proof of Lemma 2.14 (Cases 1-3, p. 10) and of Observation E.3 use exactly these bundles; a non-incident unit bundle (value v_i(∅)) would break the orientation
--   - reading: the procedure's tie-breaking is unspecified (argmax / argmin / which good is moved) → the procedure is a transition relation and the conclusion holds for every resolution of the ties; reason: the source's arguments do not depend on how ties are broken
--   - reading: "in polynomial time" → for one polynomial p, a terminating run exists and every partial run has (outer iterations + BreakTree calls) ≤ p(n); reason: each BreakTree call (critical path, reassignment, one Choose) costs O(n²) valuation comparisons, which the paper treats as elementary; the paper's proof bounds exactly these counts (≤ n² outer iterations, ≤ n calls each)
-- source:
--   arXiv:2606.18665v1, Lemma 4.5, p. 14 (PDF 14)

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph

set_option autoImplicit false

open Classical

namespace EFXMultigraph

/-- Lemma 4.5 (arXiv:2606.18665v1, p. 14). Executing Algorithm 4 on a simple allocation `X`
produces a simple height-one allocation in polynomial time, assuming that the unit bundles are given
as input: there is a polynomial `p` such that Algorithm 4 has a terminating execution, every
partial execution performs at most `p(n)` operations (outer iterations plus BreakTree calls), and
every output is simple height-one. -/
theorem lemma_4_5 :
    ∃ p : Polynomial ℕ, ∀ (n m : ℕ) (I : MultigraphInstance n m), I.Cancelable →
      ∀ (U : UnitBundles I) (X : Alloc n m), IsSimple U X →
        (∃ X', Alg4Run U X X') ∧
        (∀ len Xs calls, Alg4Prefix U X len Xs calls →
          len + ∑ s ∈ Finset.range len, calls s ≤ p.eval n) ∧
        ∀ X', Alg4Run U X X' → IsSimpleHeightOne U X' := by sorry

end EFXMultigraph
