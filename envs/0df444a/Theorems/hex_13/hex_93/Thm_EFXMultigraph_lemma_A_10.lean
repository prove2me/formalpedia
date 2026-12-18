-- Prove2me | Theorems.hex_13.hex_93.Thm_EFXMultigraph_lemma_A_10
-- name    : EFXMultigraph.lemma_A_10
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T20:55:24.116725+00:00
-- url     : https://prove2.me/theorems/1393b224-aafd-5fb2-8f2f-dcfe9a7d2891
-- title:
--   Lemma A.10 — the least good of the heavier Z-bundle strictly decreases between non-final iterations
-- statement:
--   Lemma A.10 (arXiv:2606.18665v1, p. 34). In a run of Algorithm 5 with $k$ iterations, if $k>t+1$ then $\ell^i_1(Z^{(t+1)}_1)\prec_i\ell^i_1(Z^{(t)}_1)$, where $Z^{(s)}_1$ is the bundle of $Z^{(s)}$ more valuable for $i$ and $\ell^i_1(S)$ a least valuable good of $S$ for $i$.
--
--   Differences from the source:
--   - reading: the procedure's tie-breaking is unspecified (argmax / argmin / which good is moved) → the procedure is a transition relation and the conclusion holds for every resolution of the ties; reason: the source's arguments do not depend on how ties are broken
--   - encoding: w.l.o.g. Z^{(t)}_1 ⪰_i Z^{(t)}_2 and ℓ^i_1(A) ≺_i ℓ^i_1(B) → heavier (I.v i) (Z t), and ∃ x ∈ A, ∀ y ∈ B, v_i({x}) < v_i({y}); reason: relabelling the pair is the paper's w.l.o.g.; comparing least goods is comparing minima of singleton values, which does not depend on which least good is chosen
-- source:
--   arXiv:2606.18665v1, Lemma A.10, p. 34 (PDF 34)

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles

set_option autoImplicit false

open Classical

namespace EFXMultigraph

/-- Lemma A.10 (arXiv:2606.18665v1, p. 34). In a run of Algorithm 5 (agents `i ≠ j`, cancelable
valuations) with `k` iterations, if `k > t + 1` then `ℓ^i_1(Z^{(t+1)}_1) ≺_i ℓ^i_1(Z^{(t)}_1)`, where
`Z^{(s)}_1` is the bundle of `Z^{(s)}` that is more valuable for `i` and `ℓ^i_1(S)` is a least
valuable good of `S` for `i`. -/
theorem lemma_A_10 {n m : ℕ} (I : MultigraphInstance n m) (hI : I.Cancelable) (i j : Fin n)
    (hij : i ≠ j) (T : Alg5Trace (Fin m)) (hT : Alg5Run (I.v i) (I.v j) (I.graph.Eij i j) T)
    (t : ℕ) (ht : 1 ≤ t) (htk : t + 1 < T.k) :
    ∃ x ∈ heavier (I.v i) (T.Z (t + 1)), ∀ y ∈ heavier (I.v i) (T.Z t), I.v i {x} < I.v i {y} := by sorry

end EFXMultigraph
