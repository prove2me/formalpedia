-- Prove2me | Theorems.hex_14.hex_f7.Thm_AmortChanDiv_proposition_4
-- name    : AmortChanDiv.proposition_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:38:27.14023+00:00
-- url     : https://prove2.me/theorems/14f7bff2-2870-5858-a6bf-a26d2881ea52
-- title:
--   Proposition 4 — amortization does not decrease distinguishability (corrected: premise $D(\rho\|\rho)\ge0$ for (54))
-- statement:
--   Let $\mathbf D$ be a faithful generalized divergence and $N,M$ quantum channels $A\to B$. Then $\mathbf D(N\|M)\le\mathbf D^{\mathcal A}(N\|M)$ (53). If moreover $\mathbf D(\rho\|\rho)\ge0$ for every state, then $\mathbf D(N\|M)\ge0$ (54).
--
--   Differences from the source:
--   - correction: D(N‖M) ≥ 0 (54) for every faithful generalized divergence → (54) under the added premise 0 ≤ D(ρ‖ρ) for every state; reason: faithfulness only gives D(ρ‖ρ) ≤ 0: the constant divergence D ≡ −1 obeys data processing and is faithful, yet D(N‖M) = −1 < 0; every example divergence of the paper has D(ρ‖ρ) = 0, and then (54) follows by data processing through the trace map (see DISPROOF.md)
--   - encoding: generalized divergence D : S(A)×S(A) → ℝ∪{+∞} obeying data processing (45) for arbitrary systems and channels → D : DivFamily (a function on every finite system) with IsGenDiv D: never −∞ on states and data processing under every CPTP map between finite systems; reason: same objects; values off states are never used
--   - encoding: quantum channels N, M ∈ Q(A→B) between finite systems; reference systems R of arbitrary finite dimension → MatrixMap a b ℂ with IsCPTP; references Fin (k+1) for every k : ℕ, I_R ⊗ N as idTensor; A nonempty; reason: relabelling of finite bases; every finite nonzero dimension occurs; nonzero dimensions are the standing assumption of p. 5
--   - encoding: D(N(ρ)‖M(σ)) − D(ρ‖σ) in (52)/(118), undefined when both terms are +∞ → EReal subtraction (⊤ − ⊤ = ⊥): a pair with D(ρ‖σ) = +∞ never raises the supremum; reason: only excludes the undefined ∞ − ∞ terms
--   - encoding: divergences and exponents with values in ℝ ∪ {±∞} → EReal, with −log₂ 0 = +∞, sup ∅ = −∞, inf ∅ = +∞; reason: Lean convention; same instances
-- source:
--   arXiv:1808.01498v2, Proposition 4, p. 14

import Mathlib
import Definitions.hex_cc.hex_23.Def_AmortChanDiv_ChannelDivergences

set_option autoImplicit false

open Matrix ComplexOrder MatrixMap Filter Topology Kronecker

noncomputable section

open Classical

namespace AmortChanDiv

open RegChannelRenyi

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- **Proposition 4** (p. 14). For a faithful generalized divergence, `D(N‖M) ≤ D^A(N‖M)` (53);
and, if moreover `D(ρ‖ρ) ≥ 0` for every state (premise added for (54) only, see the item's
`Differences from the source`), `0 ≤ D(N‖M)` (54). -/
theorem proposition_4 [Nonempty a] (D : DivFamily) (hD : IsGenDiv D) (hF : IsFaithful D)
    (N M : MatrixMap a b ℂ) (hN : IsCPTP N) (hM : IsCPTP M) :
    chanD D N M ≤ amortD D N M ∧
    ((∀ (d : Type) [Fintype d] [DecidableEq d] (ρ : Matrix d d ℂ), IsDensity ρ → 0 ≤ D d ρ ρ) →
      0 ≤ chanD D N M) := by sorry

end AmortChanDiv
