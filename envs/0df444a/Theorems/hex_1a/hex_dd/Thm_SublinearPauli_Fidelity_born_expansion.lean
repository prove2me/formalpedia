-- Prove2me | Theorems.hex_1a.hex_dd.Thm_SublinearPauli_Fidelity_born_expansion
-- name    : SublinearPauli.Fidelity.born_expansion
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:06:55.310631+00:00
-- url     : https://prove2.me/theorems/1addbfbf-8911-52b6-a549-bf21e35a3998
-- title:
--   Born rule for Pauli basis measurements in Pauli coefficients
-- statement:
--   Let $\sigma$ be a $2^N\times 2^N$ complex matrix, $B\in\{X,Y,Z\}^{N}$ a Pauli basis and $x\in\{-1,1\}^N$ an outcome, with measurement effect $M_x^B=\bigotimes_{j=1}^N\frac{I+x_jB_j}{2}$. Then
--
--   $$\operatorname{Re}\operatorname{Tr}\big(\sigma M_x^B\big)=\frac{1}{\sqrt d}\sum_{S\subseteq[N]}\hat\sigma(B^S)\,\chi_S(x),$$
--
--   where $d=2^N$, $B^S$ keeps the letter $B_j$ for $j\in S$ and puts $I$ elsewhere, $\chi_S(x)=\prod_{j\in S}x_j$, and $\hat\sigma(Q)=\operatorname{Re}\operatorname{Tr}(\sigma Q)/\sqrt d$.
--
--   For a density matrix the left side is the Born probability $\Pr[X_B=x]$; the identity shows that one basis measurement reveals the $2^N$ coefficients $\hat\sigma(B^S)$ through parities of the outcome.
-- source:
--   Dharmavarapu, Acharya, Yu, Liu, Sublinear Copies Suffice for Fidelity Estimation with Pauli Measurements, STOC 2027 submission #230, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/230.pdf, §4.2, p.9 (display 'Pr[X_B = x] = ...')

import Mathlib
import Definitions.hex_d6.hex_fd.Def_SublinearPauli_Fidelity_Protocol

open ClassicalShadow.Linear

namespace SublinearPauli.Fidelity

/-- Born rule for Pauli basis measurements in Pauli coefficients (§4.2, p.9):
`Pr[X_B = x] = (1/√d) Σ_{S ⊆ [N]} σ̂(B^S) χ_S(x)`. -/
theorem born_expansion {N : ℕ} (σ : Op N) (B : PauliBasis N) (x : PSDPolyApprox.Cube N) :
    bornProb σ B x = (1 / Real.sqrt ((2 : ℝ) ^ N)) *
      ∑ S : Finset (Fin N), coeff σ (restrict B S) * PSDPolyApprox.chi S x := by sorry

end SublinearPauli.Fidelity
