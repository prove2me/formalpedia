-- Prove2me | Theorems.hex_43.hex_cb.Thm_ChoiAlmostIID_proposition_2
-- name    : ChoiAlmostIID.proposition_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:27:30.489767+00:00
-- url     : https://prove2.me/theorems/43cbe9d7-9e93-5487-a416-eec86ff210af
-- title:
--   Proposition 2, Eq. (47) — $\mathcal N(\rho_A^{\otimes n})\in\mathcal S_n(\mathcal H_B,\Phi(\rho_A)^{\otimes(n-r)})$
-- statement:
--   Let $\mathcal N_{A^n\to B^n}$ be an $(n\ r)$-Choi-almost-iid channel along $\Phi_{A\to B}$ ($n\ge1$, $0\le r\le n$). Then for every $\rho_A\in\mathcal D(A)$, $\mathcal N(\rho_A^{\otimes n})\in\mathcal S_n(\mathcal H_B,\Phi(\rho_A)^{\otimes(n-r)})$: there are a finite-dimensional $E'$, a purification $|\theta\rangle_{BE'}$ of $\Phi(\rho_A)$ and a permutation-invariant extension of $\mathcal N(\rho_A^{\otimes n})$ supported in $\operatorname{span}\mathcal V(\mathcal H_{BE'}^{\otimes n},|\theta\rangle^{\otimes(n-r)})$ (Definition 1).
--
--   Differences from the source:
--   - encoding: finite-dimensional (nonzero) Hilbert spaces A, B, E and their n-fold tensor products → C^a for a finite nonempty index type a; A^n indexed by Fin n -> a; composite sites (BE)^n by Fin n -> b x e; reason: Lean convention; nonzero dimension is presupposed by |Omega>, J(.) and <.,.>_nHS (Section 2), so only undefined cases are excluded
--   - encoding: channels: completely positive trace-preserving linear maps → maps with a finite Choi-Kraus decomposition (the published WildeQIT.QChannel); reason: Choi-Kraus theorem: in finite dimension these are exactly the CPTP maps
-- source:
--   arXiv:2610.00442v1, Proposition 2, p. 12

import Mathlib
import Definitions.hex_49.hex_c3.Def_ChoiAlmostIID_AlmostIID

open Matrix Filter Topology
open scoped ComplexOrder ENNReal

namespace ChoiAlmostIID

/-- Proposition 2, Eq. (47), p. 12: if `𝒩` is `(n r)`-Choi-almost-iid along `Φ`, then for every
`ρ_A ∈ 𝒟(A)`, `𝒩(ρ_A^{⊗n}) ∈ 𝒮_n(ℋ_B, Φ(ρ_A)^{⊗(n−r)})`. -/
theorem proposition_2 {a b : Type} [Fintype a] [DecidableEq a] [Nonempty a] [Fintype b] [DecidableEq b]
    [Nonempty b] (Φ : SupOp a b) (hΦ : IsCPTP Φ)
    (n r : ℕ) (hn : 1 ≤ n) (hr : r ≤ n) (N : SupOp (Fin n → a) (Fin n → b))
    (hN : IsChoiAlmostIID n r Φ N) (ρ : Matrix a a ℂ) (hρ : WildeQIT.IsDensityOperator ρ) :
    IsAlmostIIDState n r (Φ ρ) (N (tensorPow n ρ)) := by sorry

end ChoiAlmostIID
