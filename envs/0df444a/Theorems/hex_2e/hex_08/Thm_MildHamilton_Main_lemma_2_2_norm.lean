-- Prove2me | Theorems.hex_2e.hex_08.Thm_MildHamilton_Main_lemma_2_2_norm
-- name    : MildHamilton.Main.lemma_2_2_norm
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T22:07:35.852597+00:00
-- url     : https://prove2.me/theorems/2e0871b7-319d-5303-9e1d-ce2bbf16ce27
-- title:
--   Lemma 2.2, operator-norm form: $\|A[U,W]-\tfrac dnJ\|\le(1-\delta/2)D$ for random disjoint $m$-sets
-- statement:
--   Let $G$ be an $(n,d,\lambda)$-graph with adjacency matrix $A$ and $\lambda\le(1-\delta)d$, where $0<\delta<1$. Let $a>0$, let $m\ge2$ be an integer, put $p=m/n$ and $D=pd$, and assume
--   $$p\le\frac{\delta}{100},\qquad D\ge 30000(a+4)\,\delta^{-2}\log n .$$
--   Choose $(U,W)$ uniformly among all ordered pairs of disjoint $m$-subsets of $V(G)$. Then, with probability at least $1-n^{-a}$,
--   $$\Bigl\|A[U,W]-\tfrac dn J_{m}\Bigr\|\ \le\ \Bigl(1-\frac\delta2\Bigr)D ,$$
--   where $\|\cdot\|$ is the operator norm with respect to the Euclidean norms.
--
--   This is the bound that the proof of Lemma 2.2 actually establishes (display (10) and the final estimate on p. 6); Lemma 2.2 itself follows since $s_2(K)\le\|K-\tfrac dnJ_m\|$. In the proof of Theorem 1.3 it is combined with degree concentration to show that random pairs of layers are cut-dense.
--
--   **Formalization Note.** Probabilities are written by counting over the finite sample space of ordered pairs of disjoint $m$-subsets; the centred matrix is `centeredBiadj G (d/n) U W`.
-- source:
--   Muyesser, Hamiltonicity of mildly pseudorandom regular graphs, STOC 2027 submission #233, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/233.pdf, Lemma 2.2 and its proof, pp. 3-6 (displays (6)-(10))

import Mathlib
import Definitions.hex_69.hex_7e.Def_MildHamilton_Main_Spectral
import Definitions.hex_8b.hex_99.Def_MildHamilton_Main_Assembly
import Definitions.hex_03.hex_19.Def_ExplicitExpanders_Attach_IsNDLambda

namespace MildHamilton.Main

open Classical in
/-- Operator-norm form of Lemma 2.2: for a uniformly random ordered pair `(U, W)` of disjoint `m`-sets,
the centred biadjacency matrix `A[U, W] − (d/n) J` has operator norm at most `(1 − δ/2) D`, `D = m d / n`,
with probability at least `1 − n^{-a}`. -/
theorem lemma_2_2_norm {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (n d m : ℕ) (lam δ a : ℝ) (ha : 0 < a) (hG : ExplicitExpanders.Attach.IsNDLambda G n d lam)
    (hδ : 0 < δ) (hδ1 : δ < 1) (hlam : lam ≤ (1 - δ) * d) (hm : 2 ≤ m) (hp : (m : ℝ) / n ≤ δ / 100)
    (hD : 30000 * (a + 4) * δ ^ (-2 : ℤ) * Real.log n ≤ (m : ℝ) / n * d) :
    UniformProbGE
      (((Finset.powersetCard m (Finset.univ : Finset V)) ×ˢ
        (Finset.powersetCard m (Finset.univ : Finset V))).filter fun UW => Disjoint UW.1 UW.2)
      (fun UW => opNorm (centeredBiadj G ((d : ℝ) / n) UW.1 UW.2) ≤ (1 - δ / 2) * ((m : ℝ) / n * d))
      (1 - (n : ℝ) ^ (-a)) := by sorry

end MildHamilton.Main
