-- Prove2me | Theorems.hex_2f.hex_5a.Thm_AmortChanDiv_proposition_43
-- name    : AmortChanDiv.proposition_43
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:40:41.846578+00:00
-- url     : https://prove2.me/theorems/2f5ad4e8-021f-59ef-818c-76770f4a0c27
-- title:
--   Proposition 43 — amortization collapse of the Hilbert $\alpha$-divergences
-- statement:
--   For quantum channels $N,M$ and every $\alpha\ge1$: $H^{\mathcal A}_\alpha(N\|M)=H_\alpha(N\|M)$ (A14).
--
--   Differences from the source:
--   - reading: H_α for α ≥ 1 (A1), undefined at α = 1 → H_1 = ‖ρ − σ‖₁/(2 ln 2) (A3); reason: as in Lemma 42
--   - encoding: quantum channels N, M ∈ Q(A→B) between finite systems; reference systems R of arbitrary finite dimension → MatrixMap a b ℂ with IsCPTP; references Fin (k+1) for every k : ℕ, I_R ⊗ N as idTensor; A nonempty; reason: relabelling of finite bases; every finite nonzero dimension occurs; nonzero dimensions are the standing assumption of p. 5
--   - encoding: D(N(ρ)‖M(σ)) − D(ρ‖σ) in (52)/(118), undefined when both terms are +∞ → EReal subtraction (⊤ − ⊤ = ⊥): a pair with D(ρ‖σ) = +∞ never raises the supremum; reason: only excludes the undefined ∞ − ∞ terms
--   - encoding: divergences and exponents with values in ℝ ∪ {±∞} → EReal, with −log₂ 0 = +∞, sup ∅ = −∞, inf ∅ = +∞; reason: Lean convention; same instances
-- source:
--   arXiv:1808.01498v2, Proposition 43, p. 48

import Mathlib
import Definitions.hex_cc.hex_23.Def_AmortChanDiv_ChannelDivergences

set_option autoImplicit false

open Matrix ComplexOrder MatrixMap Filter Topology Kronecker

noncomputable section

open Classical

namespace AmortChanDiv

open RegChannelRenyi

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- **Proposition 43** (p. 48). For every `α ≥ 1`, `H^A_α(N‖M) = H_α(N‖M)` (A14). -/
theorem proposition_43 [Nonempty a] (N M : MatrixMap a b ℂ) (hN : IsCPTP N) (hM : IsCPTP M) (α : ℝ) (hα : 1 ≤ α) :
    amortD (hilbertF α) N M = chanD (hilbertF α) N M := by sorry

end AmortChanDiv
