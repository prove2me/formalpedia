-- Prove2me | Theorems.hex_0a.hex_72.Thm_FermiLindbladLearn_lemma_3_2
-- name    : FermiLindbladLearn.lemma_3_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:38:06.811656+00:00
-- url     : https://prove2.me/theorems/0a722900-07ae-542f-8102-ecad8e4afdbc
-- title:
--   Lemma 3.2 — canonical local coefficient bound $\sum|h_A|+\sum|K^{(p)}_{A,B}|+\sum|\chi_{A,B}|\le 2\cdot4^k\|\mathcal L^\dagger\|_{2\to2}$
-- statement:
--   Let $1\le j\le k$ and let $\mathcal L$ be a parity-covariant $j$-mode generator in the local form (13) on the region $e=[j]$, with real Hamiltonian coefficients $h_A$ ($A\in\mathcal I_{e,0}$), PSD Kossakowski blocks $K^{(p)}$ indexed by $\mathcal I_{e,p}$, and Majorana-superoperator coefficients $\chi_{A,B}$ ($A,B\subseteq[2j]$). Then
--   $$\sum_A|h_A|+\sum_{p=0}^1\sum_{A,B}|K^{(p)}_{A,B}|+\sum_{A,B}|\chi_{A,B}|\le 2\cdot4^k\,\|\mathcal L^\dagger\|_{2\to2},$$
--   with the induced Hilbert–Schmidt norm on the full (even and odd) $j$-mode algebra; the constant is independent of the ambient system size.
--
--   Differences from the source:
--   - encoding: Majorana labels $1,\dots,2m$ on modes $1,\dots,m$, an abstract $2^m$-dimensional CAR representation → 0-indexed labels `Fin (2m)` (mode $j$ carries $2j, 2j+1$) in the published Jordan–Wigner register; reason: every statement is invariant under relabelling and under the choice of CAR representation; same instances
--   - encoding: $H$ even, Hermitian, traceless, supported on $e$ with coefficients $h_A$ → real coefficients `τ.h A` on $\mathcal I_{e,0}$ and $H=\sum_{A\in\mathcal I_{e,0}}h_A\Gamma_A$; reason: every even Hermitian traceless operator on $e$ has exactly one such expansion; same instances
-- source:
--   Möbus, Stilck França, Rouzé, Learning Local Fermionic Lindbladians under Parity Superselection, arXiv:2610.00448v1, Lemma 3.2, p. 8

import Mathlib
import Definitions.hex_a1.hex_66.Def_FermiLindbladLearn_Generator

set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder

namespace FermiLindbladLearn

/-- Lemma 3.2 (Canonical local coefficient bound), arXiv:2610.00448v1, p. 8. For `1 ≤ j ≤ k` and
a parity-covariant `j`-mode generator in the local form (13) on the region `e = [j]` (real
Hamiltonian coefficients `h_A`, PSD Kossakowski blocks `K^{(p)}`, Majorana-superoperator
coefficients `χ_{A,B}`),
`Σ_A |h_A| + Σ_p Σ_{A,B} |K^{(p)}_{A,B}| + Σ_{A,B} |χ_{A,B}| ≤ 2·4^k ‖L†‖_{2→2}`,
the norm being taken on the full (even and odd) `j`-mode algebra. -/
theorem lemma_3_2 (k j : ℕ) (hj : 1 ≤ j) (hjk : j ≤ k) (τ : TermData j)
    (hpsd : TermPSD (Finset.univ : Finset (Fin j)) τ) :
    (∑ A ∈ Iep (Finset.univ : Finset (Fin j)) 0, |τ.h A|) +
      (∑ p : Fin 2, ∑ A ∈ Iep (Finset.univ : Finset (Fin j)) p.val,
        ∑ B ∈ Iep (Finset.univ : Finset (Fin j)) p.val, ‖τ.K p A B‖) +
      (∑ A : Lab j, ∑ B : Lab j, ‖chi (termSuper (Finset.univ : Finset (Fin j)) τ) A B‖) ≤
      2 * 4 ^ k * norm22 (adjHS (termSuper (Finset.univ : Finset (Fin j)) τ)) := by sorry

end FermiLindbladLearn
