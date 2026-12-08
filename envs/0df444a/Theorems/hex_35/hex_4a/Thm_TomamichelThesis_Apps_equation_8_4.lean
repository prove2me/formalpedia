-- Prove2me | Theorems.hex_35.hex_4a.Thm_TomamichelThesis_Apps_equation_8_4
-- name    : TomamichelThesis.Apps.equation_8_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:27:03.974628+00:00
-- url     : https://prove2.me/theorems/354aef9c-b113-58f9-aa4f-a4910c28fe68
-- title:
--   Equation (8.4) — direct finite-block bound: $\bar m^\varepsilon(Z|B)\le H(Z|B)+\frac{4\log\upsilon\sqrt{g(\varepsilon/2)}}{\sqrt n}+\frac{2\log\frac1\varepsilon+6}n$
-- statement:
--   Let $\rho_{ZB}$ be a state classical on $Z$ (as in (8.1)) and $0<\varepsilon<1$. For every $n\ge\frac85g(\varepsilon/2)$,
--   $$\bar m^\varepsilon(Z|B)_\rho\le H(Z|B)_\rho+\frac{4\log\upsilon\sqrt{g(\varepsilon/2)}}{\sqrt n}+\frac{2\log\frac1\varepsilon+6}{n},$$
--   where $g(\varepsilon)=-\log(1-\sqrt{1-\varepsilon^2})$ and $\upsilon=\sqrt{2^{-H_{\min}(Z|B)_\rho}}+\sqrt{2^{H_{\max}(Z|B)_\rho}}+1$.
--
--   Differences from the source:
--   - reading: for sufficiently large n → n : ℕ with (8/5)·g(ε/2) ≤ n; reason: (8.4) is derived from (8.3) with Theorem 6.4 and Corollary 6.5 at smoothing parameter ε/2 (p. 130), whose range is n ≥ (8/5) g(ε/2) (Theorem 6.4, p. 99)
--   - reading: ρ_ZB ∈ S≤(H_ZB) classical on Z → IsNormalized ρ (tr ρ = 1) and IsClassicalOn ρ; reason: the setting (8.1) on p. 128 fixes P_Z a probability distribution and ρ^z_B ∈ S=(H_B), and p_err is defined with Σ_z P(z) = 1; for strictly sub-normalized ρ_ZB with 1 − tr ρ > ε every protocol has p_err ≥ 1 − tr ρ > ε, so m^ε = +∞ and the direct bound fails (DISPROOF.md)
--   - encoding: υ = √(2^{−H_min(Z|B)}) + √(2^{H_max(Z|B)}) + 1 and log υ → exp2E (−H_min · 1/2) + exp2E (H_max · 1/2) + 1 and logE in EReal; reason: √(2^x) = 2^{x/2}; H_min and H_max are finite for a state, so the value is the real υ ≥ 1
--   - encoding: finite-dimensional Hilbert spaces H_Z, H_B, H_E, H_M, H_S; operators, P(H), S=(H), S≤(H) → Matrix ι ι ℂ over finite index types (bipartite systems as product index types z × b); P(H) = PosSemidef; S=(H) = IsNormalized (PSD, trace 1); S≤(H) = IsSubnormalized (PSD, 0 < tr ≤ 1); reason: Lean convention for finite-dimensional systems; same instances
--   - encoding: min-, max- and smooth entropies with values in [−∞, +∞], binary log → EReal-valued condMin, condMax, smoothCondMin, smoothCondMax with Real.logb 2 and log₂ 0 = ⊥; reason: Lean convention for extended-real values; for the states of the theorem the entropies are finite, so no instance changes
--   - encoding: generalized fidelity as the supremum over embeddings (Definition 3.2) → genFidelity ρ τ = ‖√ρ√τ‖₁ + √((1 − tr ρ)(1 − tr τ)), the closed form of Lemma 3.1; reason: Lemma 3.1 (p. 49) shows the two agree on S≤(H); every use is on S≤ arguments
--   - encoding: max (min) over the compact ε-ball in Definition 5.2 → sSup (sInf) over the ball in EReal; reason: the extrema are attained (compactness, p. 74), so max = sup and min = inf
--   - encoding: ρ_ZB classical on Z, ρ_ZB = Σ_z P_Z(z)|z⟩⟨z| ⊗ ρ^z_B (8.1) → IsClassicalOn ρ (block diagonal in the standard basis of H_Z), with P_Z(z)ρ^z_B = blockOf ρ z; reason: every block-diagonal state has the form (8.1) (P_Z(z) = tr of the block, ρ^z_B its normalization, arbitrary when P_Z(z) = 0) and conversely; same instances
--   - encoding: protocol P = {e, D} with message register M of dimension d_M, m^ε = min{log d_M : p_err ≤ ε} → msgLen ε ρ = sInf in EReal of log₂ d over d : ℕ, encoders e : Z → Fin d and POVMs D : Z → Matrix (b × Fin d) with errProb ≤ ε; reason: M ≅ ℂ^d; the set of values log₂ d is discrete and nonempty (d = |Z| with perfect decoding), so the infimum is the attained minimum
--   - encoding: ρ_{ZⁿBⁿ} = ρ_ZB^{⊗n} as a state on Zⁿ Bⁿ → jointPow ρ n on (Fin n → z) × (Fin n → b), entries ∏ᵢ ρ_{(xᵢ,yᵢ),(x′ᵢ,y′ᵢ)}; reason: the regrouped tensor power; same operator
-- source:
--   arXiv:1203.2142v2, Equation (8.4), p. 130

import Mathlib
import Definitions.hex_8c.hex_79.Def_TomamichelThesis_Apps_Basic
import Definitions.hex_04.hex_9c.Def_TomamichelThesis_Apps_Protocols

set_option autoImplicit false

open Matrix ComplexOrder Filter

namespace TomamichelThesis.Apps

/-- **Equation (8.4)** (Tomamichel, arXiv:1203.2142v2, p. 130, PDF 136). Let `ρ_ZB` be a state
classical on `Z` (as in (8.1)) and `0 < ε < 1`. For `n ≥ (8/5) g(ε/2)` (the range of Theorem 6.4
and Corollary 6.5 at smoothing parameter `ε/2`, the reading of "for sufficiently large n"),
`m̄^ε(Z|B)_ρ ≤ H(Z|B)_ρ + 4 log υ √g(ε/2)/√n + (2 log(1/ε) + 6)/n`, where
`g(ε) = −log(1 − √(1 − ε²))` and `υ = √(2^{−H_min(Z|B)_ρ}) + √(2^{H_max(Z|B)_ρ}) + 1`. -/
theorem equation_8_4 {z b : Type} [Fintype z] [DecidableEq z] [Fintype b] [DecidableEq b]
    (ρ : Matrix (z × b) (z × b) ℂ) (hρ : IsNormalized ρ) (hcl : IsClassicalOn ρ)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (n : ℕ) (hn : (8 / 5 : ℝ) * gfun (ε / 2) ≤ n) :
    perRoundMsgLen ε ρ n ≤
      ((condEnt ρ : ℝ) : EReal) +
        ((4 : ℝ) : EReal) *
          logE (exp2E (-(condMin ρ) * ((1 / 2 : ℝ) : EReal)) +
            exp2E (condMax ρ * ((1 / 2 : ℝ) : EReal)) + 1) *
          ((Real.sqrt (gfun (ε / 2)) / Real.sqrt n : ℝ) : EReal) +
        (((2 * Real.logb 2 (1 / ε) + 6) / n : ℝ) : EReal) := by sorry

end TomamichelThesis.Apps
