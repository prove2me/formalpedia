-- Prove2me | Theorems.hex_20.hex_71.Thm_QCTradeoff_theorem_6_1
-- name    : QCTradeoff.theorem_6_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:28:00.006841+00:00
-- url     : https://prove2.me/theorems/20719cb2-9e2a-52df-8390-132decd088b8
-- title:
--   Theorem 6.1 — AVS trade-off: $Q^*(R,\mathcal P)=\sup_{p\in\mathrm{conv}(\mathcal P)}M(E,p,R)$
-- statement:
--   Let $E=\{|\phi_i\rangle\}_{i\in\iota}$ be a finite set of pure states, $\mathcal P$ any set of probability distributions on $\iota$, and $R\ge0$. Then the arbitrarily-varying-source trade-off function is
--   $$Q^*(R,\mathcal P)=M(E,\mathcal P,R)=\sup_{p\in\mathrm{conv}(\mathcal P)}M(E,p,R),$$
--   where an AVS code must reach average fidelity $\ge1-\epsilon$ under every product $p_1\otimes\cdots\otimes p_n$ with $p_k\in\mathcal P$.
--
--   Differences from the source:
--   - encoding: R a classical rate → hypothesis 0 ≤ R; reason: rates are nonnegative throughout the paper; for R < 0 the defining sets are empty
--   - encoding: "P ⊂ P_E", a set of distributions on E → P ⊆ stdSimplex ℝ ι (P may be empty); reason: same objects; for P = ∅ both sides are 0
--   - encoding: visible encoder "an arbitrary association of input states to output states" (p. 7) of the form (9), CPTP decoder → cq encoding I ↦ Σ_j p(j|I) ω_{I,j} ⊗ |j⟩⟨j| on registers Fin d_B, Fin d_C of any size; decoder a Kraus-form channel; reason: Eq. (9) is the most general encoder output with a classical register; every CPTP map has a finite Kraus form
--   - encoding: squared fidelity F(ρ, ω) of Eq. (6) → ⟨ϕ|ρ|ϕ⟩ against the pure state |ϕ⟩ (Eq. (7)); reason: every fidelity in the statement has a pure second argument, where (6) and (7) agree
--   - encoding: finite alphabet J of any size in M(E, R) → J = Fin k for every k; reason: every finite alphabet is in bijection with some Fin k
-- source:
--   P. Hayden, R. Jozsa, A. Winter, Trading quantum for classical resources in quantum data compression, arXiv:quant-ph/0204038v1, Theorem 6.1, p. 29

import Mathlib
import Definitions.hex_63.hex_c1.Def_QCTradeoff_AVS

set_option autoImplicit false

open Matrix

namespace QCTradeoff

/-- **Theorem 6.1** (arXiv:quant-ph/0204038v1, p. 29). For a finite set of pure states `ψ : ι → ℂ^H`
and any set `P` of probability distributions on `ι`, the arbitrarily-varying-source trade-off
function is `Q*(R, P) = M(E, P, R) = sup_{p ∈ conv(P)} M(E, p, R)` for every `R ≥ 0`. -/
theorem theorem_6_1 {ι H : Type} [Fintype ι] [Fintype H] [DecidableEq H] (ψ : ι → H → ℂ)
    (hψ : ∀ i, IsUnitVec (ψ i)) (P : Set (ι → ℝ)) (hP : P ⊆ stdSimplex ℝ ι) (R : ℝ)
    (hR : 0 ≤ R) :
    QstarAVS ψ P R = MAVS ψ P R := by sorry

end QCTradeoff
