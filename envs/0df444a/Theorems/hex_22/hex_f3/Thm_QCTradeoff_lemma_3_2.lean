-- Prove2me | Theorems.hex_22.hex_f3.Thm_QCTradeoff_lemma_3_2
-- name    : QCTradeoff.lemma_3_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:25:32.754423+00:00
-- url     : https://prove2.me/theorems/22f3d7a7-c3b1-5bbf-9d97-c602c208dd5e
-- title:
--   Lemma 3.2 — $M_\epsilon(E^{\otimes n},nR)\ge nM_\epsilon(E,R)$
-- statement:
--   For every valid ensemble $E$, numbers $R,\epsilon\ge0$ and every non-negative integer $n$,
--   $$M_\epsilon(E^{\otimes n},nR)\ge n\,M_\epsilon(E,R)\quad(\text{Eq. }(28)).$$
--
--   Differences from the source:
--   - encoding: squared fidelity F(ρ, ω) of Eq. (6) → ⟨ϕ|ρ|ϕ⟩ against the pure state |ϕ⟩ (Eq. (7)); reason: every fidelity in the statement has a pure second argument, where (6) and (7) agree
--   - encoding: S(A : C), S(A : B|C) of the state (17) (Eqs. (18)-(19)) → H(l : j) and Σ_j q_j χ(E_j) (the expressions of p. 10 and Eq. (21)); reason: the paper's own identities for the cq state (17); same values
--   - encoding: visible encoder "an arbitrary association of input states to output states" (p. 7) of the form (9), CPTP decoder → cq encoding I ↦ Σ_j p(j|I) ω_{I,j} ⊗ |j⟩⟨j| on registers Fin d_B, Fin d_C of any size; decoder a Kraus-form channel; reason: Eq. (9) is the most general encoder output with a classical register; every CPTP map has a finite Kraus form
-- source:
--   P. Hayden, R. Jozsa, A. Winter, Trading quantum for classical resources in quantum data compression, arXiv:quant-ph/0204038v1, Lemma 3.2, p. 11

import Mathlib
import Definitions.hex_9f.hex_50.Def_QCTradeoff_VisibleCode

set_option autoImplicit false

open Matrix

namespace QCTradeoff

/-- **Lemma 3.2** (arXiv:quant-ph/0204038v1, p. 11, Eq. (28)). For any valid ensemble `E`, numbers
`R, ε ≥ 0` and every `n ∈ ℕ`, `M_ε(E^{⊗n}, nR) ≥ n M_ε(E, R)`. -/
theorem lemma_3_2 {ι H : Type} [Fintype ι] [Fintype H] [DecidableEq H] (E : Ensemble ι H)
    (hE : E.IsValid) (R ε : ℝ) (hR : 0 ≤ R) (hε : 0 ≤ ε) (n : ℕ) :
    (n : ℝ) * Meps E ε R ≤ Meps (E.pow n) ε (n * R) := by sorry

end QCTradeoff
