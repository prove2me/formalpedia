-- Prove2me | Theorems.hex_23.hex_a2.Thm_QCTradeoff_theorem_3_5
-- name    : QCTradeoff.theorem_3_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:25:56.141352+00:00
-- url     : https://prove2.me/theorems/23a2c691-d0c6-5b79-98c9-07474d244cd5
-- title:
--   Theorem 3.5 — converse: visible compression to $(R,Q)$ forces $Q\ge M(E,R)$, so $Q^*(R)\ge M(E,R)$
-- statement:
--   Let $E$ be a valid ensemble and $R\ge0$. If $E$ can be visibly compressed to $Q$ qubits per signal and $R$ classical bits per signal then $Q\ge M(E,R)$. Equivalently, $Q^*(R)\ge M(E,R)$.
--
--   Differences from the source:
--   - encoding: R a classical rate → hypothesis 0 ≤ R; reason: rates are nonnegative throughout the paper; for R < 0 the defining sets are empty
--   - encoding: visible encoder "an arbitrary association of input states to output states" (p. 7) of the form (9), CPTP decoder → cq encoding I ↦ Σ_j p(j|I) ω_{I,j} ⊗ |j⟩⟨j| on registers Fin d_B, Fin d_C of any size; decoder a Kraus-form channel; reason: Eq. (9) is the most general encoder output with a classical register; every CPTP map has a finite Kraus form
--   - encoding: squared fidelity F(ρ, ω) of Eq. (6) → ⟨ϕ|ρ|ϕ⟩ against the pure state |ϕ⟩ (Eq. (7)); reason: every fidelity in the statement has a pure second argument, where (6) and (7) agree
--   - encoding: finite alphabet J of any size in M(E, R) → J = Fin k for every k; reason: every finite alphabet is in bijection with some Fin k
-- source:
--   P. Hayden, R. Jozsa, A. Winter, Trading quantum for classical resources in quantum data compression, arXiv:quant-ph/0204038v1, Theorem 3.5, p. 14

import Mathlib
import Definitions.hex_9f.hex_50.Def_QCTradeoff_VisibleCode

set_option autoImplicit false

open Matrix

namespace QCTradeoff

/-- **Theorem 3.5** (arXiv:quant-ph/0204038v1, p. 14). If a source `E` can be visibly compressed to `Q`
qubits and `R` classical bits per signal then `Q ≥ M(E, R)`; equivalently `Q*(R) ≥ M(E, R)`. -/
theorem theorem_3_5 {ι H : Type} [Fintype ι] [Fintype H] [DecidableEq H] (E : Ensemble ι H)
    (hE : E.IsValid) (R : ℝ) (hR : 0 ≤ R) :
    (∀ Q : ℝ, CanCompress E R Q → Mfun E R ≤ Q) ∧ Mfun E R ≤ Qstar E R := by sorry

end QCTradeoff
