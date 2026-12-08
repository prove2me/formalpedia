-- Prove2me | Theorems.hex_2c.hex_10.Thm_UnifiedStrongConverse_lemma_5
-- name    : UnifiedStrongConverse.lemma_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:32:24.657728+00:00
-- url     : https://prove2.me/theorems/2c10de50-78e6-56bd-9397-c62a397753ed
-- title:
--   Lemma 5 — $\mathrm{Tr}\,P\rho[f(\rho)-f(\sigma)]\ge0$ for operator monotone $f$, and $\mathrm{Tr}\,P\rho(\log\rho-\log\sigma)\ge0$
-- statement:
--   Let $f$ be operator monotone on $(0,\infty)$. For positive definite $\rho,\sigma$ and $P=P\{\rho-\sigma\ge0\}$: $\mathrm{Tr}\,P\rho[f(\rho)-f(\sigma)]\ge0$ (A6), i.e. the trace is a nonnegative real number. In particular $\mathrm{Tr}\,P\rho(\log\rho-\log\sigma)\ge0$ (A11).
--
--   Differences from the source:
--   - reading: $f:\mathbb R_+\to\mathbb R$ operator monotone, $\rho,\sigma\ge0$ → $f$ operator monotone on $(0,\infty)$, $\rho,\sigma$ positive definite; reason: $\mathbb R_+=(0,\infty)$ is the reading under which the stated instance $f=\log$ (A11) is covered; $f(\rho)$, $\log\rho$ need positive definite arguments
--   - reading: "$\ge0$" for the trace of a non-Hermitian product → $0\le z$ in the order of $\mathbb C$ (real part $\ge0$, imaginary part $0$); reason: the paper compares the trace with $0$; it is real
-- source:
--   N. Sharma and N. A. Warsi, On the strong converses for the quantum channel capacity theorems, arXiv:1205.1712v3, Lemma 5, pp. 18-19, Eqs. (A6), (A11)

import Mathlib
import Definitions.hex_47.hex_49.Def_RegChannelRenyi_Quantum
import Definitions.hex_ef.hex_79.Def_UnifiedStrongConverse_Basic
import Definitions.hex_93.hex_cf.Def_UnifiedStrongConverse_GenDiv
import Definitions.hex_23.hex_a8.Def_UnifiedStrongConverse_Codes

set_option autoImplicit false

open Matrix MatrixMap RegChannelRenyi Filter
open scoped ComplexOrder Kronecker Topology

namespace UnifiedStrongConverse

/-- **Lemma 5** (arXiv:1205.1712v3, Lemma 5, pp. 18-19, Eqs. (A6) and (A11)). Let `f` be operator
monotone on `(0, ∞)`. For positive definite `ρ, σ` and `P = P{ρ − σ ≥ 0}`:
`Tr Pρ[f(ρ) − f(σ)] ≥ 0` (A6), a nonnegative real number; in particular `Tr Pρ(log ρ − log σ) ≥ 0`
(A11). -/
theorem lemma_5 :
    (∀ f : ℝ → ℝ, IsOperatorMonotonePos f → ∀ (d : Type) [Fintype d] [DecidableEq d]
      (ρ σ : Matrix d d ℂ), ρ.PosDef → σ.PosDef →
        0 ≤ (projNonneg (ρ - σ) * ρ * (cfc f ρ - cfc f σ)).trace) ∧
    (∀ (d : Type) [Fintype d] [DecidableEq d] (ρ σ : Matrix d d ℂ), ρ.PosDef → σ.PosDef →
        0 ≤ (projNonneg (ρ - σ) * ρ * (mlog ρ - mlog σ)).trace) := by sorry

end UnifiedStrongConverse
