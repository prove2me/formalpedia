-- Prove2me | Theorems.hex_05.hex_38.Thm_TomamichelThesis_AEP_corollary_6_5
-- name    : TomamichelThesis.AEP.corollary_6_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T14:34:57.283867+00:00
-- url     : https://prove2.me/theorems/0538749d-dc0c-5a89-88c0-f14431e1da77
-- title:
--   Corollary 6.5 — finite-$n$ conditional AEP: $\frac1nH^\varepsilon_{\min}(A^n|B^n)\ge H(A|B)-\delta/\sqrt n$ and $\frac1nH^\varepsilon_{\max}(A^n|B^n)\le H(A|B)+\delta/\sqrt n$ (6.24)–(6.25)
-- statement:
--   Let $\rho\in\mathcal S_=(\mathcal H_{AB})$ and $0<\varepsilon<1$. Then, for every $n\ge\frac85g(\varepsilon)$, the smooth entropies of the i.i.d. product state $\rho_{A^nB^n}=\rho_{AB}^{\otimes n}$ satisfy both $\frac1nH^\varepsilon_{\min}(A^n|B^n)_\rho\ge H(A|B)_\rho-\frac{\delta(\varepsilon,\upsilon)}{\sqrt n}$ (6.24) and $\frac1nH^\varepsilon_{\max}(A^n|B^n)_\rho\le H(A|B)_\rho+\frac{\delta(\varepsilon,\upsilon)}{\sqrt n}$ (6.25), where $\delta(\varepsilon,\upsilon)=4\log\upsilon\sqrt{g(\varepsilon)}$, $g(\varepsilon)=-\log(1-\sqrt{1-\varepsilon^2})$ and $\upsilon=\Upsilon(\rho_{AB}\|1_A\otimes\rho_B)$.
--
--   Differences from the source:
--   - reading: Corollary 6.5 states no range of n → n : ℕ with (8/5)·g(ε) ≤ n; reason: the corollary is derived from Theorem 6.4 (p. 100, "This implies that ...", and Result 5, "n large enough"), whose range is n ≥ (8/5) g(ε)
--   - encoding: finite-dimensional Hilbert space H, operators L(H), P(H), S=(H), S≤(H) → Matrix ι ι ℂ over a finite index type ι; P(H) = PosSemidef; S=(H) = IsNormalized (PSD, trace 1); S≤(H) = IsSubnormalized (PSD, 0 < tr ≤ 1); reason: Lean convention for finite-dimensional systems; same instances
--   - encoding: S(A‖B) = tr A(log B − log A) (thesis sign, minus the conventional relative entropy), binary log → relEnt / renyi / relMin defined with the thesis sign and Real.logb 2; reason: the thesis convention (6.8)-(6.10), restated literally; no change of instance
--   - encoding: entropies with values in [−∞, +∞] (S_α = −∞ when the limit of Def. 6.1 diverges) → EReal-valued entropies; relEnt and renyi (α > 1) are ⊥ when supp ρ ⊄ supp σ, log₂ 0 = ⊥; reason: the values of the limits of Definition 6.1 (p. 93, p. 96 case (1)); same instances
--   - encoding: generalized fidelity F(ρ,τ) as the supremum over embeddings (Definition 3.2) → genFidelity ρ τ = ‖√ρ√τ‖₁ + √((1 − tr ρ)(1 − tr τ)), the closed form of Lemma 3.1; reason: Lemma 3.1 (p. 49) shows the two agree on S≤(H); a supremum over all embeddings is not expressible without quantifying over universes
--   - encoding: max over the compact ε-ball (6.11) / Definition 5.2 → sSup (sInf for H^ε_max) over the ball in EReal; reason: the thesis notes the extrema are attained (compactness, p. 74), so max = sup and min = inf; the statements are one-sided bounds
--   - encoding: ρ_{AB}^{⊗n} as a state on A^n B^n → jointPow ρ n on (Fin n → a) × (Fin n → b), ∏ᵢ ρ_{(xᵢ,yᵢ),(x′ᵢ,y′ᵢ)}; reason: the regrouped tensor power; same operator
-- source:
--   arXiv:1203.2142v2, Corollary 6.5, p. 100

import Mathlib
import Definitions.hex_ee.hex_70.Def_TomamichelThesis_AEP_Basic
import Definitions.hex_d6.hex_76.Def_TomamichelThesis_AEP_Entropies

set_option autoImplicit false

open Matrix ComplexOrder Filter Topology

namespace TomamichelThesis.AEP

/-- **Corollary 6.5** (Tomamichel, arXiv:1203.2142v2, Eqs. (6.24)–(6.25), p. 100, PDF 106).
Let `ρ ∈ S=(H_AB)` and `0 < ε < 1`. Then the smooth entropies of the i.i.d. product state
`ρ_{AⁿBⁿ} = ρ_AB^{⊗n}` satisfy
`(1/n) H^ε_min(Aⁿ|Bⁿ)_ρ ≥ H(A|B)_ρ − δ(ε, υ)/√n` (6.24) and
`(1/n) H^ε_max(Aⁿ|Bⁿ)_ρ ≤ H(A|B)_ρ + δ(ε, υ)/√n` (6.25),
where `δ(ε, υ) = 4 log υ √g(ε)` is defined in Theorem 6.4 and `υ = Υ(ρ_AB‖1_A ⊗ ρ_B)`.

The range of `n` is read as `n ≥ (8/5) g(ε)`, the range of Theorem 6.4 from which the corollary
is derived (p. 100). -/
theorem corollary_6_5 {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : Matrix (a × b) (a × b) ℂ) (hρ : TomamichelThesis.PurDist.IsNormalized ρ)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (n : ℕ) (hn : (8 / 5 : ℝ) * gfun ε ≤ n) :
    ((condEnt ρ : ℝ) : EReal) - delta ε (upsilon ρ (idTensor a (trA ρ))) *
        (((1 / Real.sqrt n : ℝ)) : EReal) ≤
      (((1 / n : ℝ)) : EReal) * smoothCondMin ε (jointPow ρ n) ∧
    (((1 / n : ℝ)) : EReal) * smoothCondMax ε (jointPow ρ n) ≤
      ((condEnt ρ : ℝ) : EReal) + delta ε (upsilon ρ (idTensor a (trA ρ))) *
        (((1 / Real.sqrt n : ℝ)) : EReal) := by sorry

end TomamichelThesis.AEP
