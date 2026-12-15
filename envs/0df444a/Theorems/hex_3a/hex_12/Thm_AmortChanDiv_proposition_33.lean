-- Prove2me | Theorems.hex_3a.hex_12.Thm_AmortChanDiv_proposition_33
-- name    : AmortChanDiv.proposition_33
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:39:34.45221+00:00
-- url     : https://prove2.me/theorems/3a128f59-6b26-5343-9f1a-34fa11247bf6
-- title:
--   Proposition 33 — $\mathbf D^{\mathcal A}(N\|M)\le\mathbf D(\theta^N\|\theta^M)$ for environment-parametrized channels
-- statement:
--   For environment-parametrized channels $N=P(\cdot\otimes\theta^N_E)$, $M=P(\cdot\otimes\theta^M_E)$ (239)-(240) with a common channel $P_{AE\to B}$ and every sub-additive generalized divergence: $\mathbf D^{\mathcal A}(N\|M)\le\mathbf D(\theta^N_E\|\theta^M_E)$ (241).
--
--   Differences from the source:
--   - encoding: generalized divergence D : S(A)×S(A) → ℝ∪{+∞} obeying data processing (45) for arbitrary systems and channels → D : DivFamily (a function on every finite system) with IsGenDiv D: never −∞ on states and data processing under every CPTP map between finite systems; reason: same objects; values off states are never used
--   - encoding: quantum channels N, M ∈ Q(A→B) between finite systems; reference systems R of arbitrary finite dimension → MatrixMap a b ℂ with IsCPTP; references Fin (k+1) for every k : ℕ, I_R ⊗ N as idTensor; A nonempty; reason: relabelling of finite bases; every finite nonzero dimension occurs; nonzero dimensions are the standing assumption of p. 5
--   - encoding: D(N(ρ)‖M(σ)) − D(ρ‖σ) in (52)/(118), undefined when both terms are +∞ → EReal subtraction (⊤ − ⊤ = ⊥): a pair with D(ρ‖σ) = +∞ never raises the supremum; reason: only excludes the undefined ∞ − ∞ terms
--   - encoding: divergences and exponents with values in ℝ ∪ {±∞} → EReal, with −log₂ 0 = +∞, sup ∅ = −∞, inf ∅ = +∞; reason: Lean convention; same instances
-- source:
--   arXiv:1808.01498v2, Proposition 33, p. 40

import Mathlib
import Definitions.hex_cc.hex_23.Def_AmortChanDiv_ChannelDivergences

set_option autoImplicit false

open Matrix ComplexOrder MatrixMap Filter Topology Kronecker

noncomputable section

open Classical

namespace AmortChanDiv

open RegChannelRenyi

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- **Proposition 33** (p. 40). For environment-parametrized channels (239)-(240) and every
sub-additive generalized divergence, `D^A(N‖M) ≤ D(θ^N_E‖θ^M_E)` (241). -/
theorem proposition_33 [Nonempty a] {e : Type} [Fintype e] [DecidableEq e]
    (P : MatrixMap (a × e) b ℂ) (hP : IsCPTP P) (θN θM : Matrix e e ℂ) (hθN : IsDensity θN)
    (hθM : IsDensity θM)
    (D : DivFamily) (hD : IsGenDiv D) (hSub : IsSubadditive D) :
    amortD D (envParam P θN) (envParam P θM) ≤ D e θN θM := by sorry

end AmortChanDiv
