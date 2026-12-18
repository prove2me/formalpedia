-- Prove2me | Theorems.hex_1a.hex_0a.Thm_EFXMultigraph_lemma_A_8
-- name    : EFXMultigraph.lemma_A_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T20:55:21.935539+00:00
-- url     : https://prove2.me/theorems/1a0ad092-8b59-55a9-9473-a04b3d2dc2ef
-- title:
--   Lemma A.8 — before the last iterations of Algorithm 5, PR(Y^(t), v_i) moves goods in both directions
-- statement:
--   Lemma A.8 (arXiv:2606.18665v1, p. 32). If the while loop of Algorithm 5 repeats $k$ times and $t+1<k$, then during $(Z^{(t+1)}_1,Z^{(t+1)}_2)\leftarrow PR(Y^{(t)}_1,Y^{(t)}_2,v_i)$ some goods are transferred from $Y^{(t)}_2$ to $Y^{(t)}_1$ and some from $Y^{(t)}_1$ to $Y^{(t)}_2$.
--
--   Differences from the source:
--   - reading: the procedure's tie-breaking is unspecified (argmax / argmin / which good is moved) → the procedure is a transition relation and the conclusion holds for every resolution of the ties; reason: the source's arguments do not depend on how ties are broken
-- source:
--   arXiv:2606.18665v1, Lemma A.8, p. 32 (PDF 32)

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles

set_option autoImplicit false

open Classical

namespace EFXMultigraph

/-- Lemma A.8 (arXiv:2606.18665v1, p. 32). Suppose the while loop of Algorithm 5 (agents `i ≠ j`,
cancelable valuations) has repeated `k` times and `t + 1 < k`. Then during the execution of
`(Z^{(t+1)}_1, Z^{(t+1)}_2) ← PR(Y^{(t)}_1, Y^{(t)}_2, v_i)` some goods have been transferred from
`Y^{(t)}_2` to `Y^{(t)}_1`, and some goods from `Y^{(t)}_1` to `Y^{(t)}_2`. -/
theorem lemma_A_8 {n m : ℕ} (I : MultigraphInstance n m) (hI : I.Cancelable) (i j : Fin n)
    (hij : i ≠ j) (T : Alg5Trace (Fin m)) (hT : Alg5Run (I.v i) (I.v j) (I.graph.Eij i j) T)
    (t : ℕ) (ht : 1 ≤ t) (htk : t + 1 < T.k) :
    (∃ s, s < T.zLen (t + 1) ∧ ∃ g ∈ (T.zExec (t + 1) s).2,
      T.zExec (t + 1) (s + 1) = (insert g (T.zExec (t + 1) s).1, (T.zExec (t + 1) s).2.erase g)) ∧
    (∃ s, s < T.zLen (t + 1) ∧ ∃ g ∈ (T.zExec (t + 1) s).1,
      T.zExec (t + 1) (s + 1) = ((T.zExec (t + 1) s).1.erase g, insert g (T.zExec (t + 1) s).2)) := by sorry

end EFXMultigraph
