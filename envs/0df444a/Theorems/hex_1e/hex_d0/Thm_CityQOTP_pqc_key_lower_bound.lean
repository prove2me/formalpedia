-- Prove2me | Theorems.hex_1e.hex_d0.Thm_CityQOTP_pqc_key_lower_bound
-- name    : CityQOTP.pqc_key_lower_bound
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:33:47.471063+00:00
-- url     : https://prove2.me/theorems/1ed05c78-57d9-545d-83cb-d6bf08a9e0cc
-- title:
--   A private quantum channel on dimension $|A|$ needs at least $|A|^2$ keys
-- statement:
--   A channel $P=(K,p,U)$ on a finite register $A$ consists of a finite key set $K$, weights $p_k$ and operators $U_k$ on $\mathbb{C}^A$; it is *valid* if $p$ is a probability distribution and every $U_k$ is unitary. It encrypts by $\mathcal{E}_P(M)=\sum_k p_kU_kMU_k^\dagger$ (and $\mathcal{E}^R_P$ acts as $U_k\otimes 1$ on $A\otimes R$), and is *perfectly private with output* $\rho_0$ if $\mathcal{E}_P(\rho)=\rho_0$ for every density matrix $\rho$ on $A$.
--
--   (BR00, Lemma 6.2.) Let $P=(K,p,U)$ be a valid channel on a finite register $A$ that is perfectly private with some output $\rho_0$. Then
--
--   $$|A|^2\le\big|\{k\in K : p_k>0\}\big| .$$
--
--   For $A=\{0,1\}^n$ this reads $4^n\le|\{k:p_k>0\}|\le|K|$.
-- source:
--   Boykin–Roychowdhury, Optimal encryption of quantum bits, https://arxiv.org/abs/quant-ph/0003059, Lemma 6.2

import Mathlib
import Definitions.hex_fa.hex_16.Def_CityQOTP

namespace CityQOTP

open scoped BigOperators Matrix ComplexOrder

/-- **Key-size lower bound for private quantum channels** (BR00 Lemma 6.2; AMTW00 Theorem 5.1
gives the entropy form). A perfectly private quantum channel on a register `A` uses at least
`|A|²` keys of nonzero probability. For `A` = `n` qubits: at least `4^n` keys, i.e. `2n` bits
of key. -/
theorem pqc_key_lower_bound {A : Type} [Fintype A] [DecidableEq A] (P : PQC A)
    (hP : P.IsValid) (ρ₀ : Matrix A A ℂ) (hpriv : P.IsPrivate ρ₀) :
    Fintype.card A ^ 2 ≤ Set.ncard {k : P.K | 0 < P.p k} := by
  sorry

end CityQOTP
