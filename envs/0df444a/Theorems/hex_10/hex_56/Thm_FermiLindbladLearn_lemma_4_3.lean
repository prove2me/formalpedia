-- Prove2me | Theorems.hex_10.hex_56.Thm_FermiLindbladLearn_lemma_4_3
-- name    : FermiLindbladLearn.lemma_4_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:37:26.929901+00:00
-- url     : https://prove2.me/theorems/1056b56d-52ca-5d84-a797-d966a96edcb4
-- title:
--   Lemma 4.3 — signed dressed transfer relation (28)
-- statement:
--   For a parity-covariant map $\mathcal L$ on $m$ modes with coefficients $\chi$ (16) and every $C,D\subseteq[2m]$, the dressed entry $\Lambda_{C,D}=(2d)^{-1}\mathrm{tr}[J_\eta(\Gamma_C)\mathcal L_{\mathrm{ext}}(J_\eta(\Gamma_D))]$ (25) satisfies
--   $$\Lambda_{C,D}=d^{-1}\sum_{A,B:\pi(A)=\pi(B)}(-1)^{\pi(D)\pi(B)}\chi_{A,B}\,\mathrm{tr}[\Gamma_C\Gamma_A\Gamma_D\Gamma_B],$$
--   and both sides vanish whenever $\pi(C)\ne\pi(D)$.
--
--   Differences from the source:
--   - encoding: Majorana labels $1,\dots,2m$ on modes $1,\dots,m$, an abstract $2^m$-dimensional CAR representation → 0-indexed labels `Fin (2m)` (mode $j$ carries $2j, 2j+1$) in the published Jordan–Wigner register; reason: every statement is invariant under relabelling and under the choice of CAR representation; same instances
--   - encoding: one ancillary mode with Majoranas $\eta,\eta'$ ordered after all system Majoranas → mode $m$ of the $(m+1)$-mode register, $\eta=\gamma_{2m}$ (0-indexed); reason: same construction
-- source:
--   Möbus, Stilck França, Rouzé, Learning Local Fermionic Lindbladians under Parity Superselection, arXiv:2610.00448v1, Lemma 4.3, p. 10

import Mathlib
import Definitions.hex_c0.hex_20.Def_FermiLindbladLearn_Basic

set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder

namespace FermiLindbladLearn

/-- Lemma 4.3 (Signed dressed transfer relation), arXiv:2610.00448v1, p. 10. For a
parity-covariant map `L` with coefficients `χ` (16) and every `C, D ⊆ [2m]`,
`Λ_{C,D} = d^{−1} Σ_{A,B : π(A)=π(B)} (−1)^{π(D)π(B)} χ_{A,B} tr[Γ_C Γ_A Γ_D Γ_B]` (28), and both
sides vanish whenever `π(C) ≠ π(D)`. -/
theorem lemma_4_3 {m : ℕ} (hm : 1 ≤ m) (L : SOp m) (hL : IsParityCov L) (C D : Lab m) :
    Lam L C D = ((2 : ℂ) ^ m)⁻¹ *
        ∑ A : Lab m, ∑ B ∈ Finset.univ.filter (fun B : Lab m => par A = par B),
          (-1 : ℂ) ^ (par D * par B) * chi L A B *
            (Gam m C * Gam m A * Gam m D * Gam m B).trace ∧
    (par C ≠ par D → Lam L C D = 0 ∧
      ((2 : ℂ) ^ m)⁻¹ * ∑ A : Lab m, ∑ B ∈ Finset.univ.filter (fun B : Lab m => par A = par B),
          (-1 : ℂ) ^ (par D * par B) * chi L A B *
            (Gam m C * Gam m A * Gam m D * Gam m B).trace = 0) := by sorry

end FermiLindbladLearn
