-- Prove2me | Theorems.hex_29.hex_84.Thm_TomamichelThesis_AEP_lemma_6_1
-- name    : TomamichelThesis.AEP.lemma_6_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T14:34:33.117186+00:00
-- url     : https://prove2.me/theorems/2984e5d9-b068-5ba6-981b-d53f4fc8271d
-- title:
--   Lemma 6.1 — $S^\varepsilon_{\min}(\rho\|\sigma)\ge\lambda$ for $\varepsilon=\sqrt{2\operatorname{tr}\Delta-(\operatorname{tr}\Delta)^2}$, $\Delta=\{\rho-2^{-\lambda}\sigma\}_+$
-- statement:
--   Let $\rho\in\mathcal S_\le(\mathcal H)$, $\sigma\in\mathcal P(\mathcal H)$ and $\lambda\ge S_{\min}(\rho\|\sigma)$ (a real number). Then $S^\varepsilon_{\min}(\rho\|\sigma)\ge\lambda$, where $\varepsilon=\sqrt{2\operatorname{tr}(\Delta)-\operatorname{tr}(\Delta)^2}$ and $\Delta=\{\rho-2^{-\lambda}\sigma\}_+$ is the positive part. As in Definition 5.1, the $\varepsilon$-ball requires $\varepsilon<\sqrt{\operatorname{tr}\rho}$, which is assumed for this $\varepsilon$.
--
--   Differences from the source:
--   - encoding: finite-dimensional Hilbert space H, operators L(H), P(H), S=(H), S≤(H) → Matrix ι ι ℂ over a finite index type ι; P(H) = PosSemidef; S=(H) = IsNormalized (PSD, trace 1); S≤(H) = IsSubnormalized (PSD, 0 < tr ≤ 1); reason: Lean convention for finite-dimensional systems; same instances
--   - encoding: S(A‖B) = tr A(log B − log A) (thesis sign, minus the conventional relative entropy), binary log → relEnt / renyi / relMin defined with the thesis sign and Real.logb 2; reason: the thesis convention (6.8)-(6.10), restated literally; no change of instance
--   - encoding: entropies with values in [−∞, +∞] (S_α = −∞ when the limit of Def. 6.1 diverges) → EReal-valued entropies; relEnt and renyi (α > 1) are ⊥ when supp ρ ⊄ supp σ, log₂ 0 = ⊥; reason: the values of the limits of Definition 6.1 (p. 93, p. 96 case (1)); same instances
--   - encoding: generalized fidelity F(ρ,τ) as the supremum over embeddings (Definition 3.2) → genFidelity ρ τ = ‖√ρ√τ‖₁ + √((1 − tr ρ)(1 − tr τ)), the closed form of Lemma 3.1; reason: Lemma 3.1 (p. 49) shows the two agree on S≤(H); a supremum over all embeddings is not expressible without quantifying over universes
--   - encoding: max over the compact ε-ball (6.11) / Definition 5.2 → sSup (sInf for H^ε_max) over the ball in EReal; reason: the thesis notes the extrema are attained (compactness, p. 74), so max = sup and min = inf; the statements are one-sided bounds
--   - encoding: B^ε(ρ) is defined only for 0 ≤ ε < √tr ρ (Definition 5.1, p. 73) → hypothesis hε: √(2 tr Δ − (tr Δ)²) < √tr ρ on the computed ε; reason: the domain condition of Definition 5.1, which the lemma's ε-ball presupposes; it excludes only instances where the source's ball is undefined (among them σ = 0, where Δ = ρ and ε² = 2 tr ρ − (tr ρ)² ≥ tr ρ, and where the claim would be false since S_min(τ‖0) = −∞ for every τ ∈ S≤)
-- source:
--   arXiv:1203.2142v2, Lemma 6.1, p. 94

import Mathlib
import Definitions.hex_ee.hex_70.Def_TomamichelThesis_AEP_Basic
import Definitions.hex_d6.hex_76.Def_TomamichelThesis_AEP_Entropies

set_option autoImplicit false

open Matrix ComplexOrder Filter Topology

namespace TomamichelThesis.AEP

/-- **Lemma 6.1** (Tomamichel, arXiv:1203.2142v2, p. 94, PDF 100). Let `ρ ∈ S≤(H)`,
`σ ∈ P(H)` and `λ ≥ S_min(ρ‖σ)`. Then `S^ε_min(ρ‖σ) ≥ λ`, where
`ε = √(2 tr(Δ) − tr(Δ)²)` and `Δ = {ρ − 2^{−λ}σ}₊`.

The ε-ball `B^ε(ρ)` is defined by Definition 5.1 (p. 73, PDF 79) only for `ε < √tr ρ`; that
domain condition on the computed `ε` is carried as the hypothesis `hε`. (Without it the claim fails
at `σ = 0`: then `Δ = ρ`, every `τ ∈ S≤(H)` has `S_min(τ‖0) = −∞`, and `ε² = 2 tr ρ − (tr ρ)² ≥ tr ρ`
lies outside the domain of Definition 5.1.) -/
theorem lemma_6_1 {ι : Type} [Fintype ι] [DecidableEq ι]
    (ρ σ : Matrix ι ι ℂ) (hρ : TomamichelThesis.MinMax.IsSubnormalized ρ) (hσ : σ.PosSemidef)
    (l : ℝ) (hl : relMin ρ σ ≤ (l : EReal))
    (hε : Real.sqrt (2 * (posPart (ρ - ((2 : ℝ) ^ (-l)) • σ)).trace.re -
          (posPart (ρ - ((2 : ℝ) ^ (-l)) • σ)).trace.re ^ 2) < Real.sqrt ρ.trace.re) :
    ((l : ℝ) : EReal) ≤
      smoothRelMin
        (Real.sqrt (2 * (posPart (ρ - ((2 : ℝ) ^ (-l)) • σ)).trace.re -
          (posPart (ρ - ((2 : ℝ) ^ (-l)) • σ)).trace.re ^ 2)) ρ σ := by sorry

end TomamichelThesis.AEP
