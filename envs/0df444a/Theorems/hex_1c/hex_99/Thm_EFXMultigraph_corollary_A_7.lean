-- Prove2me | Theorems.hex_1c.hex_99.Thm_EFXMultigraph_corollary_A_7
-- name    : EFXMultigraph.corollary_A_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T20:54:34.826514+00:00
-- url     : https://prove2.me/theorems/1c9995ed-4a10-504c-92fb-ccff6bff52a1
-- title:
--   Corollary A.7 — the output of Algorithm 5 satisfies the four unit-bundle conditions
-- statement:
--   Corollary A.7 (arXiv:2606.18665v1, p. 32). For agents $i\ne j$ with cancelable valuations, when Algorithm 5 terminates: $\{a_{j,i},b_{j,i}\}$ is an EFX-feasible cut for $i$; $\{a_{i,j},b_{i,j}\}$ is an EFX-feasible cut for $j$; $v_i(a_{i,j})\ge\max(v_i(a_{j,i}),v_i(b_{j,i}))\ge\min(v_i(a_{j,i}),v_i(b_{j,i}))\ge v_i(b_{i,j})$; and $v_j(a_{j,i})\ge\max(v_j(a_{i,j}),v_j(b_{i,j}))\ge\min(v_j(a_{i,j}),v_j(b_{i,j}))\ge v_j(b_{j,i})$.
--
--   Differences from the source:
--   - reading: the procedure's tie-breaking is unspecified (argmax / argmin / which good is moved) → the procedure is a transition relation and the conclusion holds for every resolution of the ties; reason: the source's arguments do not depend on how ties are broken
-- source:
--   arXiv:2606.18665v1, Corollary A.7, p. 32 (PDF 32)

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles

set_option autoImplicit false

open Classical

namespace EFXMultigraph

/-- Corollary A.7 (arXiv:2606.18665v1, p. 32). For agents `i ≠ j` with cancelable valuations, when
Algorithm 5 terminates with output `a_{i,j}, b_{i,j}, a_{j,i}, b_{j,i}`:
1. `{a_{j,i}, b_{j,i}}` is an EFX-feasible cut for agent `i`;
2. `{a_{i,j}, b_{i,j}}` is an EFX-feasible cut for agent `j`;
3. `v_i(a_{i,j}) ≥ max(v_i(a_{j,i}), v_i(b_{j,i})) ≥ min(v_i(a_{j,i}), v_i(b_{j,i})) ≥ v_i(b_{i,j})`;
4. `v_j(a_{j,i}) ≥ max(v_j(a_{i,j}), v_j(b_{i,j})) ≥ min(v_j(a_{i,j}), v_j(b_{i,j})) ≥ v_j(b_{j,i})`. -/
theorem corollary_A_7 {n m : ℕ} (I : MultigraphInstance n m) (hI : I.Cancelable) (i j : Fin n)
    (hij : i ≠ j) (T : Alg5Trace (Fin m)) (hT : Alg5Run (I.v i) (I.v j) (I.graph.Eij i j) T)
    (aij bij aji bji : Finset (Fin m)) (hout : Alg5Output (I.v i) (I.v j) T aij bij aji bji) :
    EFXFeasiblePair (I.v i) aji bji ∧ EFXFeasiblePair (I.v j) aij bij ∧
    (max (I.v i aji) (I.v i bji) ≤ I.v i aij ∧ min (I.v i aji) (I.v i bji) ≤ max (I.v i aji) (I.v i bji) ∧
      I.v i bij ≤ min (I.v i aji) (I.v i bji)) ∧
    (max (I.v j aij) (I.v j bij) ≤ I.v j aji ∧ min (I.v j aij) (I.v j bij) ≤ max (I.v j aij) (I.v j bij) ∧
      I.v j bji ≤ min (I.v j aij) (I.v j bij)) := by sorry

end EFXMultigraph
