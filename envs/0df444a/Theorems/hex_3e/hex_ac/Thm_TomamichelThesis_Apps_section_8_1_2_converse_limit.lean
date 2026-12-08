-- Prove2me | Theorems.hex_3e.hex_ac.Thm_TomamichelThesis_Apps_section_8_1_2_converse_limit
-- name    : TomamichelThesis.Apps.section_8_1_2_converse_limit
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:27:05.839344+00:00
-- url     : https://prove2.me/theorems/3eacd9b5-f92c-5633-b0fe-d92028211d41
-- title:
--   Section 8.1.2 converse limit — $\lim_{n\to\infty}\bar m^{1-\varepsilon}(Z|B)_\rho\ge H(Z|B)_\rho$ for all $0<\varepsilon<1$ (as lim inf)
-- statement:
--   Let $\rho_{ZB}$ be a state classical on $Z$ (as in (8.1)). For all $0<\varepsilon<1$ (here $\varepsilon$ is the success probability and $1-\varepsilon$ the error probability), $\liminf_{n\to\infty}\bar m^{1-\varepsilon}(Z|B)_\rho\ge H(Z|B)_\rho$: even with an arbitrarily small success probability, asymptotically at least $H(Z|B)_\rho$ bits per round must be transmitted.
--
--   Differences from the source:
--   - reading: lim_{n→∞} m̄^{1−ε}(Z|B)_ρ ≥ H(Z|B)_ρ → H(Z|B)_ρ ≤ liminf (fun n => m̄^{1−ε}(Z|B)_ρ) atTop; reason: the source does not show that the limit exists; lim inf is the strongest reading and equals lim when it exists
--   - reading: ρ_ZB ∈ S≤(H_ZB) classical on Z → IsNormalized ρ (tr ρ = 1) and IsClassicalOn ρ; reason: the setting (8.1) on p. 128 fixes P_Z a probability distribution and ρ^z_B ∈ S=(H_B), and p_err is defined with Σ_z P(z) = 1; for strictly sub-normalized ρ_ZB with 1 − tr ρ > ε every protocol has p_err ≥ 1 − tr ρ > ε, so m^ε = +∞ and the direct bound fails (DISPROOF.md)
--   - encoding: finite-dimensional Hilbert spaces H_Z, H_B, H_E, H_M, H_S; operators, P(H), S=(H), S≤(H) → Matrix ι ι ℂ over finite index types (bipartite systems as product index types z × b); P(H) = PosSemidef; S=(H) = IsNormalized (PSD, trace 1); S≤(H) = IsSubnormalized (PSD, 0 < tr ≤ 1); reason: Lean convention for finite-dimensional systems; same instances
--   - encoding: min-, max- and smooth entropies with values in [−∞, +∞], binary log → EReal-valued condMin, condMax, smoothCondMin, smoothCondMax with Real.logb 2 and log₂ 0 = ⊥; reason: Lean convention for extended-real values; for the states of the theorem the entropies are finite, so no instance changes
--   - encoding: ρ_ZB classical on Z, ρ_ZB = Σ_z P_Z(z)|z⟩⟨z| ⊗ ρ^z_B (8.1) → IsClassicalOn ρ (block diagonal in the standard basis of H_Z), with P_Z(z)ρ^z_B = blockOf ρ z; reason: every block-diagonal state has the form (8.1) (P_Z(z) = tr of the block, ρ^z_B its normalization, arbitrary when P_Z(z) = 0) and conversely; same instances
--   - encoding: protocol P = {e, D} with message register M of dimension d_M, m^ε = min{log d_M : p_err ≤ ε} → msgLen ε ρ = sInf in EReal of log₂ d over d : ℕ, encoders e : Z → Fin d and POVMs D : Z → Matrix (b × Fin d) with errProb ≤ ε; reason: M ≅ ℂ^d; the set of values log₂ d is discrete and nonempty (d = |Z| with perfect decoding), so the infimum is the attained minimum
--   - encoding: ρ_{ZⁿBⁿ} = ρ_ZB^{⊗n} as a state on Zⁿ Bⁿ → jointPow ρ n on (Fin n → z) × (Fin n → b), entries ∏ᵢ ρ_{(xᵢ,yᵢ),(x′ᵢ,y′ᵢ)}; reason: the regrouped tensor power; same operator
-- source:
--   arXiv:1203.2142v2, Section 8.1.2 converse limit, p. 131

import Mathlib
import Definitions.hex_8c.hex_79.Def_TomamichelThesis_Apps_Basic
import Definitions.hex_04.hex_9c.Def_TomamichelThesis_Apps_Protocols

set_option autoImplicit false

open Matrix ComplexOrder Filter

namespace TomamichelThesis.Apps

/-- **Section 8.1.2, converse limit** (Tomamichel, arXiv:1203.2142v2, p. 131, PDF 137). Let
`ρ_ZB` be a state classical on `Z` (as in (8.1)). For all `0 < ε < 1` (`ε` the success
probability, `1 − ε` the error probability), `lim_{n→∞} m̄^{1−ε}(Z|B)_ρ ≥ H(Z|B)_ρ`, with the
printed `lim` read as `lim inf` (its existence is not shown in the source). -/
theorem section_8_1_2_converse_limit {z b : Type} [Fintype z] [DecidableEq z] [Fintype b]
    [DecidableEq b] (ρ : Matrix (z × b) (z × b) ℂ) (hρ : IsNormalized ρ) (hcl : IsClassicalOn ρ)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ((condEnt ρ : ℝ) : EReal) ≤ liminf (fun n : ℕ => perRoundMsgLen (1 - ε) ρ n) atTop := by sorry

end TomamichelThesis.Apps
