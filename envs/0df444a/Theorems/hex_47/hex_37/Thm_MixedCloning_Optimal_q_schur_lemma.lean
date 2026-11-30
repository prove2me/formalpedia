-- Prove2me | Theorems.hex_47.hex_37.Thm_MixedCloning_Optimal_q_schur_lemma
-- name    : MixedCloning.Optimal.q_schur_lemma
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T20:52:00.686886+00:00
-- url     : https://prove2.me/theorems/4737bcb9-9913-5fd9-bf36-a77c502d4cf6
-- title:
--   Schur's lemma for the polynomial Schur representations of U(d)
-- statement:
--   Let $\lambda$ be a Young diagram and $d\ge0$. If a linear operator $T$ on $Q^d_\lambda$ commutes with $q_\lambda(V)$ for every unitary $V\in U(d)$, then $T$ is a scalar multiple of the identity:
--
--   $$\big(\forall V\in U(d):\ q_\lambda(V)T=Tq_\lambda(V)\big)\ \Longrightarrow\ T=z\,I\ \text{ for some } z\in\mathbb C.$$
--
--   Equivalently, $q_\lambda$ restricted to $U(d)$ is irreducible. This is the "Schur's lemma" step invoked in Lemmas 14, 21 and 22.
--
--   **Formalization Note** $Q^d_\lambda$ is `schurModule L d`, the range of the cell-indexed Young operator `youngOperator L d` (row symmetrizer times column antisymmetrizer acting on $(\mathbb C^d)^{\otimes \lambda}$, tensor factors labelled by the cells of $\lambda$); $q_\lambda(A)$ is `q L b A`, the matrix, in an orthonormal basis $b$ of $Q^d_\lambda$, of the restriction of $A^{\otimes\lambda}$ followed by orthogonal projection.
-- source:
--   Grinko–Fanizza–Scharnhorst–Spilecki, Optimal cloning of mixed states (STOC 2027 #243), Section 2.4 (Schur–Weyl duality, Eq. (2)–(5)) and Section 3.4.1; proofs of Lemma 21 and Eq. (13), pp. 23–24.

import Definitions.hex_44.hex_fc.Def_MixedCloning_Optimal_Schur

noncomputable section
open Matrix MeasureTheory
open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.Elementwise

namespace MixedCloning.Optimal
attribute [local instance] Classical.propDecidable Classical.decEq

theorem q_schur_lemma (L : YoungDiagram) (d : ℕ) (b : SchurBasis L d) (T : Op (SchurIndex L d))
    (hT : ∀ V : Matrix.unitaryGroup (Fin d) ℂ,
      q L b (V : Op (Fin d)) * T = T * q L b (V : Op (Fin d))) :
    ∃ z : ℂ, T = z • 1 := by sorry

end MixedCloning.Optimal
