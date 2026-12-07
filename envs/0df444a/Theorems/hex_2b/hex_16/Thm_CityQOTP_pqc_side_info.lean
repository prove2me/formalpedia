-- Prove2me | Theorems.hex_2b.hex_16.Thm_CityQOTP_pqc_side_info
-- name    : CityQOTP.pqc_side_info
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:33:43.984104+00:00
-- url     : https://prove2.me/theorems/2b16835d-260b-563e-a63c-b8da5693d562
-- title:
--   Private quantum channels remain private for inputs entangled with a reference system
-- statement:
--   A channel $P=(K,p,U)$ on a finite register $A$ consists of a finite key set $K$, weights $p_k$ and operators $U_k$ on $\mathbb{C}^A$; it is *valid* if $p$ is a probability distribution and every $U_k$ is unitary. It encrypts by $\mathcal{E}_P(M)=\sum_k p_kU_kMU_k^\dagger$ (and $\mathcal{E}^R_P$ acts as $U_k\otimes 1$ on $A\otimes R$), and is *perfectly private with output* $\rho_0$ if $\mathcal{E}_P(\rho)=\rho_0$ for every density matrix $\rho$ on $A$.
--
--   Let $P=(K,p,U)$ be a channel on a finite register $A$ (not necessarily valid) that is perfectly private with output $\rho_0$. Then for every finite set $R$ and every operator $M$ on $\mathbb{C}^A\otimes\mathbb{C}^R$,
--
--   $$\mathcal{E}_P^{R}(M)=\rho_0\otimes\operatorname{tr}_AM .$$
-- source:
--   Ambainis–Mosca–Tapp–de Wolf, Private quantum channels, FOCS 2000, https://arxiv.org/abs/quant-ph/0003101, Section 3

import Mathlib
import Definitions.hex_fa.hex_16.Def_CityQOTP

namespace CityQOTP

open scoped BigOperators Matrix ComplexOrder

/-- **Privacy implies privacy with side information.** If `∑ₖ pₖ Uₖ ρ Uₖ† = ρ₀` for every
density matrix `ρ` on `A`, then for every finite register `R` and every operator `M` on
`A ⊗ R`, `∑ₖ pₖ (Uₖ ⊗ 1) M (Uₖ ⊗ 1)† = ρ₀ ⊗ tr_A M`. (Linearity: the density matrices span the
operators on `A`. Neither unitarity of the `Uₖ` nor normalisation of `p` is needed.) -/
theorem pqc_side_info {A : Type} [Fintype A] [DecidableEq A] (P : PQC A)
    (ρ₀ : Matrix A A ℂ) (hpriv : P.IsPrivate ρ₀)
    (R : Type) [Fintype R] [DecidableEq R] (M : Matrix (A × R) (A × R) ℂ) :
    P.encL R M = tens ρ₀ (ptrA M) := by
  sorry

end CityQOTP
