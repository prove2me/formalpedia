-- Prove2me | Theorems.hex_18.hex_54.Thm_CityQOTP_pqc_iff_one_design
-- name    : CityQOTP.pqc_iff_one_design
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:33:47.479371+00:00
-- url     : https://prove2.me/theorems/18543728-3711-508e-8072-d37fd5697ea2
-- title:
--   Private quantum channels are exactly the unitary 1-designs
-- statement:
--   A channel $P=(K,p,U)$ on a finite register $A$ consists of a finite key set $K$, weights $p_k$ and operators $U_k$ on $\mathbb{C}^A$; it is *valid* if $p$ is a probability distribution and every $U_k$ is unitary. It encrypts by $\mathcal{E}_P(M)=\sum_k p_kU_kMU_k^\dagger$ (and $\mathcal{E}^R_P$ acts as $U_k\otimes 1$ on $A\otimes R$), and is *perfectly private with output* $\rho_0$ if $\mathcal{E}_P(\rho)=\rho_0$ for every density matrix $\rho$ on $A$.
--
--   (Cf. BR00, Lemma 5.1, which fixes the output to $1/2^n$ and tests on the Pauli basis; combined with AMTW00, Theorem 4.3.) Let $P=(K,p,U)$ be a valid channel on a finite register $A$. Then there is an operator $\rho_0$ such that $P$ is perfectly private with output $\rho_0$ if and only if for every operator $M$ on $\mathbb{C}^A$,
--
--   $$\mathcal{E}_P(M)=\frac{\operatorname{tr}M}{|A|}\cdot 1 .$$
-- source:
--   Boykin–Roychowdhury, Optimal encryption of quantum bits, https://arxiv.org/abs/quant-ph/0003059, cf. Lemma 5.1; Ambainis–Mosca–Tapp–de Wolf, Private quantum channels, FOCS 2000, https://arxiv.org/abs/quant-ph/0003101, Theorem 4.3

import Mathlib
import Definitions.hex_fa.hex_16.Def_CityQOTP

namespace CityQOTP

open scoped BigOperators Matrix ComplexOrder

/-- **Private quantum channels are exactly the unitary 1-designs** (cf. BR00 Lemma 5.1, which fixes the output to `1/2^n` and tests on the Pauli basis; combined with AMTW00 Theorem 4.3). For a
probability distribution over unitaries on `A`: some `ρ₀` is the encryption of every density
matrix iff `∑ₖ pₖ Uₖ M Uₖ† = (tr M / |A|) · 1` for every operator `M` on `A`. -/
theorem pqc_iff_one_design {A : Type} [Fintype A] [DecidableEq A] (P : PQC A)
    (hP : P.IsValid) :
    (∃ ρ₀ : Matrix A A ℂ, P.IsPrivate ρ₀) ↔
      ∀ M : Matrix A A ℂ, P.enc M = (M.trace / (Fintype.card A : ℂ)) • (1 : Matrix A A ℂ) := by
  sorry

end CityQOTP
