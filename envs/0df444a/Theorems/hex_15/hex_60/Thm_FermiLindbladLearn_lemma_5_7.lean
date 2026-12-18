-- Prove2me | Theorems.hex_15.hex_60.Thm_FermiLindbladLearn_lemma_5_7
-- name    : FermiLindbladLearn.lemma_5_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:38:15.358426+00:00
-- url     : https://prove2.me/theorems/15601229-ea92-52e2-9598-a7e8fd7612f1
-- title:
--   Lemma 5.7 — graded factorization $\mathcal K(XY)=\mathcal K^{\langle q\rangle}(X)Y$, $\mathcal K(YX)=Y\mathcal K^{\langle q\rangle}(X)$
-- statement:
--   Let $\mathcal K=\mathcal L_e$ be a local term (13) on the region $e$, acting on the full algebra by its Majorana expansion (fermionic extension), and $\mathcal K^{\langle q\rangle}$ its twist (52). If $X$ is parity homogeneous and supported on $e$, and $Y$ is homogeneous of parity $q$ and supported on a region disjoint from $e$, then $\mathcal K(XY)=\mathcal K^{\langle q\rangle}(X)Y$ and $\mathcal K(YX)=Y\mathcal K^{\langle q\rangle}(X)$ (53).
--
--   Differences from the source:
--   - encoding: Majorana labels $1,\dots,2m$ on modes $1,\dots,m$, an abstract $2^m$-dimensional CAR representation → 0-indexed labels `Fin (2m)` (mode $j$ carries $2j, 2j+1$) in the published Jordan–Wigner register; reason: every statement is invariant under relabelling and under the choice of CAR representation; same instances
-- source:
--   Möbus, Stilck França, Rouzé, Learning Local Fermionic Lindbladians under Parity Superselection, arXiv:2610.00448v1, Lemma 5.7, p. 17

import Mathlib
import Definitions.hex_a1.hex_66.Def_FermiLindbladLearn_Generator

set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder

namespace FermiLindbladLearn

/-- Lemma 5.7 (Graded factorization), arXiv:2610.00448v1, p. 17. Let `K = L_e` be a local term
(13) on the region `e` acting on the full `m`-mode algebra by its Majorana expansion (fermionic
extension), and `K^{⟨q⟩}` its twist (52). Let `X` be parity homogeneous and supported on `e`, and
`Y` homogeneous of parity `q` on a disjoint region. Then `K(XY) = K^{⟨q⟩}(X) Y` and
`K(YX) = Y K^{⟨q⟩}(X)` (53). -/
theorem lemma_5_7 {m : ℕ} (e e' : Finset (Fin m)) (τ : TermData m) (hpsd : TermPSD e τ)
    (hdisj : Disjoint e e') (X Y : MOp m) (qX q : ℕ) (hqX : qX < 2) (hq : q < 2)
    (hX : InAlg e X) (hXpar : HasParity qX X) (hY : InAlg e' Y) (hYpar : HasParity q Y) :
    app (termSuper e τ) (X * Y) = app (termTwist e τ q) X * Y ∧
    app (termSuper e τ) (Y * X) = Y * app (termTwist e τ q) X := by sorry

end FermiLindbladLearn
