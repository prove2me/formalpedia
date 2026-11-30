-- Prove2me | Theorems.hex_1c.hex_6c.Thm_SublinearPauli_Fidelity_depolarized_purity
-- name    : SublinearPauli.Fidelity.depolarized_purity
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:06:54.293614+00:00
-- url     : https://prove2.me/theorems/1c6c579e-717c-5df8-8a03-9d39dcc9fb39
-- title:
--   Purity after single-qubit depolarization
-- statement:
--   Let $\sigma$ be an $N$-qubit density matrix with normalized Pauli coefficients $\hat\sigma(Z)$ and let $0\le t\le1$. Then
--
--   $$\sum_{Z\in\{I,X,Y,Z\}^N}t^{\,w(Z)}\,\hat\sigma(Z)^2\le\Big(\frac{1+t}2\Big)^N.$$
--
--   With $t=s^2$ the left side is the purity $\|D_s^{\otimes N}(\sigma)\|_2^2$ of $\sigma$ after the single-qubit depolarizing channel $D_s(W)=sW+(1-s)\operatorname{Tr}[W]\frac I2$ on every qubit, and $\frac{1+t}2=\max_{\rho\in D(\mathbb C^2)}\|D_s(\rho)\|_2^2$. For $t=\frac15$ this is the bound $\|D^{\otimes N}_{1/\sqrt5}(\sigma)\|_2^2\le(\frac35)^N$ used to prove Lemma 4, which the source derives from King's multiplicativity theorem (Lemma 5).
-- source:
--   Dharmavarapu, Acharya, Yu, Liu, Sublinear Copies Suffice for Fidelity Estimation with Pauli Measurements, STOC 2027 submission #230, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/230.pdf, proof of Lemma 4, p.16 (bound ‖D^{⊗N}_{1/√5}(σ)‖₂² ≤ (3/5)^N)

import Mathlib
import Definitions.hex_d6.hex_fd.Def_SublinearPauli_Fidelity_Protocol

open ClassicalShadow.Linear

namespace SublinearPauli.Fidelity

/-- Purity of a state after independent single-qubit depolarization (proof of Lemma 4, p.16):
for every density matrix `σ` and `0 ≤ t ≤ 1`, `Σ_Z t^{w(Z)} σ̂(Z)² ≤ ((1+t)/2)^N`; with
`t = s²` the left side is `‖D_s^{⊗N}(σ)‖₂²`. -/
theorem depolarized_purity {N : ℕ} (σ : Op N) (hσ : WildeQIT.IsDensityOperator σ) (t : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∑ Z : PauliString N, t ^ (weight Z) * coeff σ Z ^ 2 ≤ ((1 + t) / 2) ^ N := by sorry

end SublinearPauli.Fidelity
