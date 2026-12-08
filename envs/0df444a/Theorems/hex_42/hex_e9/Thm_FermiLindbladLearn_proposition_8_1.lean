-- Prove2me | Theorems.hex_42.hex_e9.Thm_FermiLindbladLearn_proposition_8_1
-- name    : FermiLindbladLearn.proposition_8_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:40:31.693389+00:00
-- url     : https://prove2.me/theorems/42e9bfea-f9c6-51b5-be1e-5823981a0dd6
-- title:
--   Proposition 8.1 — local stability $d_{q,t}(\mathcal L,\hat{\mathcal L})\le2qte^{k2^k\bar\alpha t}\|\hat x-x\|_{\mathrm{loc},1}$
-- statement:
--   Let $\mathcal L,\hat{\mathcal L}\in\mathbb L_k$ have coefficient arrays $x=(h,G)$ and $\hat x=(\hat h,\hat G)$, and suppose $\mathcal L$ admits a local decomposition of weighted strength at most $\bar\alpha$. Then for every $q\in\{1,\dots,m\}$ and $t\ge0$, $d_{q,t}(\mathcal L,\hat{\mathcal L})\le2qte^{k2^k\bar\alpha t}\|\hat x-x\|_{\mathrm{loc},1}$ (90). No geometric assumption or strength bound on the output decomposition is required.
--
--   Differences from the source:
--   - encoding: Majorana labels $1,\dots,2m$ on modes $1,\dots,m$, an abstract $2^m$-dimensional CAR representation → 0-indexed labels `Fin (2m)` (mode $j$ carries $2j, 2j+1$) in the published Jordan–Wigner register; reason: every statement is invariant under relabelling and under the choice of CAR representation; same instances
-- source:
--   Möbus, Stilck França, Rouzé, Learning Local Fermionic Lindbladians under Parity Superselection, arXiv:2610.00448v1, Proposition 8.1, p. 30

import Mathlib
import Definitions.hex_a1.hex_66.Def_FermiLindbladLearn_Generator

set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder

namespace FermiLindbladLearn

/-- Proposition 8.1 (Local stability from coefficient error), arXiv:2610.00448v1, p. 30. Let
`L, L̂ ∈ L_k` have coefficient arrays `x = (h, G)` and `x̂ = (ĥ, Ĝ)`, and suppose `L` admits a local
decomposition of weighted strength at most `ᾱ` (no geometric assumption and no strength bound on
the output decomposition). Then for every `q ∈ {1, …, m}` and `t ≥ 0`,
`d_{q,t}(L, L̂) ≤ 2 q t e^{k 2^k ᾱ t} ‖x̂ − x‖_{loc,1}` (90). -/
theorem proposition_8_1 {m k : ℕ} (hk : 1 ≤ k) (q : ℕ) (hq1 : 1 ≤ q) (hqm : q ≤ m) (t : ℝ)
    (ht : 0 ≤ t) (abar : ℝ) (habar : 0 < abar) (D : Decomp m) (hD : IsWitness k D)
    (hstr : StrengthLE D abar) (Lh : SOp m) (hLh : InLk k Lh) :
    PredErrLE q t (gen D) Lh
      (2 * q * t * Real.exp (k * 2 ^ k * abar * t) * locNorm k (coeffs Lh - coeffs (gen D))) := by sorry

end FermiLindbladLearn
