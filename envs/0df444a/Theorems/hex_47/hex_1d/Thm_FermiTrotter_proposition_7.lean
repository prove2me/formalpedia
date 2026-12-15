-- Prove2me | Theorems.hex_47.hex_1d.Thm_FermiTrotter_proposition_7
-- name    : FermiTrotter.proposition_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:39:00.337132+00:00
-- url     : https://prove2.me/theorems/471d3afb-f64a-5f24-bbe5-4238e8f5a58e
-- title:
--   Proposition 7 — six-term expansion (61) of $[T,V]$
-- statement:
--   For $T=\sum_{j,k}\tau_{j,k}A_j^\dagger A_k$ and $V=\sum_{l,m}\nu_{l,m}N_lN_m$ with any complex $\tau,\nu\in\mathbb C^{n\times n}$,
--   $$[T,V]=\sum_{j,k,m}\tau_{j,k}\nu_{k,m}A_j^\dagger N_mA_k+\sum_{j,k}\tau_{j,k}\nu_{k,k}A_j^\dagger A_k+\sum_{j,k,l}\tau_{j,k}\nu_{l,k}A_j^\dagger N_lA_k-\sum_{j,k,m}\tau_{j,k}\nu_{j,m}A_j^\dagger N_mA_k-\sum_{j,k}\tau_{j,k}\nu_{j,j}A_j^\dagger A_k-\sum_{j,k,l}\tau_{j,k}\nu_{l,j}A_j^\dagger N_lA_k$$
--   (Eq. (61)).
--
--   Differences from the source:
--   - generalization: the identity (61) for the coefficient matrices τ, ν of an interacting-electronic Hamiltonian (Hermitian) → arbitrary complex τ, ν ∈ ℂ^{n×n}; reason: the identity follows from the commutation relations of Proposition 2 alone, which hold for any complex coefficients; Hermitian τ, ν are a special case
-- source:
--   Su, Huang, Campbell, Nearly tight Trotterization of interacting electrons, arXiv:2012.09194v2, Proposition 7 (p. 18)

import Mathlib
import Definitions.hex_13.hex_b8.Def_RealTsirelson_Fermion
import Definitions.hex_91.hex_87.Def_FermiTrotter_Basic

open scoped Matrix ComplexOrder InnerProductSpace

namespace FermiTrotter

/-- **Proposition 7** (structure of the single-layer commutator, p. 18). For
`T = Σ_{j,k} τ_{j,k}A†_jA_k` and `V = Σ_{l,m} ν_{l,m}N_lN_m` (Eq. (1)),
`[T, V] = Σ_{j,k,m} τ_{j,k}ν_{k,m}A†_jN_mA_k + Σ_{j,k} τ_{j,k}ν_{k,k}A†_jA_k + Σ_{j,k,l} τ_{j,k}ν_{l,k}A†_jN_lA_k
 − Σ_{j,k,m} τ_{j,k}ν_{j,m}A†_jN_mA_k − Σ_{j,k} τ_{j,k}ν_{j,j}A†_jA_k − Σ_{j,k,l} τ_{j,k}ν_{l,j}A†_jN_lA_k`
(Eq. (61)). -/
theorem proposition_7 (n : ℕ) (τ ν : Matrix (Fin n) (Fin n) ℂ) :
    comm (kinetic τ) (interaction ν) =
      (∑ j, ∑ k, ∑ m, (τ j k * ν k m) • (cre j * num m * ann k)) +
      (∑ j, ∑ k, (τ j k * ν k k) • (cre j * ann k)) +
      (∑ j, ∑ k, ∑ l, (τ j k * ν l k) • (cre j * num l * ann k)) -
      (∑ j, ∑ k, ∑ m, (τ j k * ν j m) • (cre j * num m * ann k)) -
      (∑ j, ∑ k, (τ j k * ν j j) • (cre j * ann k)) -
      (∑ j, ∑ k, ∑ l, (τ j k * ν l j) • (cre j * num l * ann k)) := by sorry

end FermiTrotter
