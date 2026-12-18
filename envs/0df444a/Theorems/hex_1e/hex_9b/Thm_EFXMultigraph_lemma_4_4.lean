-- Prove2me | Theorems.hex_1e.hex_9b.Thm_EFXMultigraph_lemma_4_4
-- name    : EFXMultigraph.lemma_4_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T20:59:08.400315+00:00
-- url     : https://prove2.me/theorems/1e9b6fbc-afe3-59af-abb2-6212e37f25b3
-- title:
--   Lemma 4.4 — Reduce Trees on a simple allocation stops within n iterations and keeps it simple
-- statement:
--   Lemma 4.4 (arXiv:2606.18665v1, p. 14). Given a simple allocation $X$ and $T\in\mathcal T(X)$, Reduce Trees$(X,r(T))$ terminates after at most $n$ iterations, and the allocation remains simple.
--
--   Differences from the source:
--   - reading: Choose(i): the most valuable unallocated unit bundle for agent i (Def. 2.13) → IsChoose: a most valuable unallocated bundle among the unit bundles a_{i,j}, b_{j,i} (j ≠ i) that agent i may hold (Def. 2.4); ∅ if there is none (only possible for n = 1); reason: the proof of Lemma 2.14 (Cases 1-3, p. 10) and of Observation E.3 use exactly these bundles; a non-incident unit bundle (value v_i(∅)) would break the orientation
--   - reading: the procedure's tie-breaking is unspecified (argmax / argmin / which good is moved) → the procedure is a transition relation and the conclusion holds for every resolution of the ties; reason: the source's arguments do not depend on how ties are broken
-- source:
--   arXiv:2606.18665v1, Lemma 4.4, p. 14 (PDF 14)

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph

set_option autoImplicit false

open Classical

namespace EFXMultigraph

/-- Lemma 4.4 (arXiv:2606.18665v1, p. 14). Given a simple allocation `X` and a resent tree
`T ∈ T(X)` (root `r`), `Reduce Trees(X, r(T))` terminates after at most `n` iterations, and the
allocation remains simple. -/
theorem lemma_4_4 {n m : ℕ} (I : MultigraphInstance n m) (hI : I.Cancelable) (U : UnitBundles I)
    (X : Alloc n m) (hX : IsSimple U X) (r : Fin n) (hr : ¬ IsResented U X r) :
    (∃ X' len, ReduceTreesRun U X r X' len) ∧
    (∀ len Xs roots, ReduceTreesPrefix U X r len Xs roots → len ≤ n) ∧
    ∀ X' len, ReduceTreesRun U X r X' len → IsSimple U X' := by sorry

end EFXMultigraph
