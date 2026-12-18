-- Prove2me | Theorems.hex_28.hex_01.Thm_FermiLindbladLearn_theorem_5_9
-- name    : FermiLindbladLearn.theorem_5_9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:41:20.169727+00:00
-- url     : https://prove2.me/theorems/2801f2ad-1cbe-5880-a5a7-39b7b6c9284c
-- title:
--   Theorem 5.9 — internal-marker correction $\Lambda^{R|i}_{C,D}=\Lambda_{C,D}+1\{\pi(C)=\pi(D)=1\}\delta_{C,D}b_i$
-- statement:
--   Let $\mathcal L\in\mathbb L_k$ with its fixed witness decomposition, $R\subseteq[m]$ a learning region and $\eta_i$ a marker Majorana on a mode $x_i\notin R$, $X_i=\{x_i\}$, $J_i=J_{\eta_i}$. If $R$ and $X_i$ are termwise separated, then for all $C,D\subseteq\mathcal M(R)$
--   $$\Lambda^{R|i}_{C,D}=\Lambda_{C,D}+1\{\pi(C)=\pi(D)=1\}\,\delta_{C,D}\,b_i\qquad(61),$$
--   with $\Lambda^{R|i}_{C,D}=2^{-m}\mathrm{tr}[J_i(\Gamma_C)\mathcal L(J_i(\Gamma_D))]$ (60) and $\Lambda_{C,D}$ the idle-external-marker datum (25) of the same generator. Therefore the corrected data $\Lambda^{\mathrm{corr}}_{C,D}:=\Lambda^{R|i}_{C,D}-1\{\pi(C)=\pi(D)=1\}\delta_{C,D}b_i$ (62) are exactly the external-marker data $\Lambda_{C,D}$ needed in Theorem 4.5.
--
--   Differences from the source:
--   - encoding: Majorana labels $1,\dots,2m$ on modes $1,\dots,m$, an abstract $2^m$-dimensional CAR representation → 0-indexed labels `Fin (2m)` (mode $j$ carries $2j, 2j+1$) in the published Jordan–Wigner register; reason: every statement is invariant under relabelling and under the choice of CAR representation; same instances
--   - encoding: $b_i=2^{-|Y_i|}\mathrm{tr}_{Y_i}[\eta_i\mathcal K_i^{\langle1\rangle}(\eta_i)]$ → $2^{-m}\mathrm{tr}[\eta_i\mathcal K_i^{\langle1\rangle}(\eta_i)]$ on the full $m$-mode algebra; reason: the operator is supported on $Y_i$, and the normalized traces agree on it; same value
--   - encoding: the region and the marker core are disjoint (termwise separation is defined for disjoint sets) → hypothesis $x_i\notin R$; reason: the paper's precondition of termwise separation, made explicit
-- source:
--   Möbus, Stilck França, Rouzé, Learning Local Fermionic Lindbladians under Parity Superselection, arXiv:2610.00448v1, Theorem 5.9, p. 18

import Mathlib
import Definitions.hex_a1.hex_66.Def_FermiLindbladLearn_Generator

set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder

namespace FermiLindbladLearn

/-- Theorem 5.9 (Internal-marker correction), arXiv:2610.00448v1, p. 18. Let `L ∈ L_k` with its
fixed witness decomposition, `R ⊆ [m]` a learning region and `η_i = γ_a` a marker Majorana on the
marker mode `x_i ∉ R`, `X_i = {x_i}`. If `R` and `X_i` are termwise separated, then for all
`C, D ⊆ ℳ(R)`: (61) `Λ^{R|i}_{C,D} = Λ_{C,D} + 1{π(C)=π(D)=1} δ_{C,D} b_i`, where `Λ` is the
idle-external-marker datum (25) of the same generator; therefore (62) the corrected data
`Λ^{corr}_{C,D} := Λ^{R|i}_{C,D} − 1{π(C)=π(D)=1} δ_{C,D} b_i` are exactly the external-marker data
`Λ_{C,D}` needed in Theorem 4.5. -/
theorem theorem_5_9 {m k : ℕ} (D : Decomp m) (hD : IsWitness k D) (R : Finset (Fin m))
    (a : Fin (2 * m)) (ha : modeOf a ∉ R) (hsep : TermwiseSep D R {modeOf a}) :
    ∀ C ⊆ Mset R, ∀ D' ⊆ Mset R,
      LamInt (gen D) a C D' = Lam (gen D) C D' + oddDiag C D' * bMarker D a ∧
      LamInt (gen D) a C D' - oddDiag C D' * bMarker D a = Lam (gen D) C D' := by sorry

end FermiLindbladLearn
