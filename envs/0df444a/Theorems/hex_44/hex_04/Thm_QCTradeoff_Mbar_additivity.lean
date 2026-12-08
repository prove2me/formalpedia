-- Prove2me | Theorems.hex_44.hex_04.Thm_QCTradeoff_Mbar_additivity
-- name    : QCTradeoff.Mbar_additivity
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:25:49.972564+00:00
-- url     : https://prove2.me/theorems/4404f5ad-f139-50ce-ad89-a6846128136d
-- title:
--   Additivity of $\bar M_\epsilon$ — $\bar M_\epsilon(E^{\otimes n},nR)=n\bar M_\epsilon(E,R)$
-- statement:
--   Let $E$ be a valid ensemble, $R,\epsilon\ge0$ and $n\ge1$. With the mean letterwise fidelity of Eqs. (55)-(56), $\bar M_\epsilon$ is strictly additive:
--   $$\bar M_\epsilon(E^{\otimes n},nR)=n\,\bar M_\epsilon(E,R)\quad(\text{Eq. }(59)),$$
--   where the single-letter $\bar M_\epsilon(E,R)$ is $\bar M_\epsilon$ at block length 1.
--
--   Differences from the source:
--   - encoding: single-letter M̄_ε(E, R) → M̄_ε of the block ensemble E^{⊗1} (labels Fin 1 → ι); reason: E^{⊗1} is E up to relabeling and the letterwise fidelity of one letter is the fidelity
--   - encoding: block length n of an "n-block coding" → hypothesis 1 ≤ n; reason: the mean letterwise fidelity (1/n) Σ_k is defined for n ≥ 1
--   - encoding: squared fidelity F(ρ, ω) of Eq. (6) → ⟨ϕ|ρ|ϕ⟩ against the pure state |ϕ⟩ (Eq. (7)); reason: every fidelity in the statement has a pure second argument, where (6) and (7) agree
--   - encoding: S(A : C), S(A : B|C) of the state (17) (Eqs. (18)-(19)) → H(l : j) and Σ_j q_j χ(E_j) (the expressions of p. 10 and Eq. (21)); reason: the paper's own identities for the cq state (17); same values
--   - encoding: visible encoder "an arbitrary association of input states to output states" (p. 7) of the form (9), CPTP decoder → cq encoding I ↦ Σ_j p(j|I) ω_{I,j} ⊗ |j⟩⟨j| on registers Fin d_B, Fin d_C of any size; decoder a Kraus-form channel; reason: Eq. (9) is the most general encoder output with a classical register; every CPTP map has a finite Kraus form
-- source:
--   P. Hayden, R. Jozsa, A. Winter, Trading quantum for classical resources in quantum data compression, arXiv:quant-ph/0204038v1, Additivity of M̄_ε (Section 3.4, Eq. (59), p. 16), p. 16

import Mathlib
import Definitions.hex_9f.hex_50.Def_QCTradeoff_VisibleCode

set_option autoImplicit false

open Matrix

namespace QCTradeoff

/-- **Additivity of `M̄_ε`** (arXiv:quant-ph/0204038v1, Section 3.4, Eq. (59), p. 16). With the mean
letterwise fidelity, `M̄_ε(E^{⊗n}, nR) = n M̄_ε(E, R)` for every block length `n ≥ 1`, where the
single-letter `M̄_ε(E, R)` is the case `n = 1`. -/
theorem Mbar_additivity {ι H : Type} [Fintype ι] [Fintype H] [DecidableEq H] (E : Ensemble ι H)
    (hE : E.IsValid) (R ε : ℝ) (hR : 0 ≤ R) (hε : 0 ≤ ε) (n : ℕ) (hn : 1 ≤ n) :
    MbarEps E n ε (n * R) = n * MbarEps E 1 ε R := by sorry

end QCTradeoff
