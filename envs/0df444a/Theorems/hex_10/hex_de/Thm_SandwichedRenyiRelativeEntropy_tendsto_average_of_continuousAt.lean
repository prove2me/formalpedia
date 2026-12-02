-- Prove2me | Theorems.hex_10.hex_de.Thm_SandwichedRenyiRelativeEntropy_tendsto_average_of_continuousAt
-- name    : SandwichedRenyiRelativeEntropy.tendsto_average_of_continuousAt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T02:45:04.787987+00:00
-- url     : https://prove2.me/theorems/10de0356-1a83-5ed0-8939-3c198f6874f5
-- title:
--   Sandwiched Renyi Relative Entropy: tendsto average of continuous At
-- statement:
--   **Averaging lemma** (general real analysis): if `g` is jointly continuous at `(a, a)`
--       with value `L` and each `g α` is interval-integrable on `[a, α]`, then the average
--       `(α − a)⁻¹ ∫_a^α g α s ds` tends to `L` as `α → a`.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/Umegaki/AlphaOneLinear.lean#L193-L232
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/Umegaki/AlphaOneLinear.lean#L193-L232

import Definitions.hex_de.hex_0a.Def_Quantum_QuantumEntropy_SandwichedRenyiNonNeg
import Definitions.hex_91.hex_12.Def_Quantum_QuantumEntropy_CFCTransport
import Definitions.hex_47.hex_6c.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneDefinitions
import Definitions.hex_e5.hex_4e.Def_Quantum_QuantumMechanics_BridgeCertificates
import Definitions.hex_e9.hex_28.Def_Quantum_QuantumEntropy_SandwichedRenyi_Umegaki_AlphaOneLinear
set_option autoImplicit true
open SandwichedRenyiRelativeEntropy
open GeneralizedPerspectiveFunction QuantumState QuantumChannel MeasureTheory
open scoped ComplexOrder NNReal Topology
universe u
variable {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]

theorem SandwichedRenyiRelativeEntropy.tendsto_average_of_continuousAt {g : ℝ → ℝ → ℝ} {a L : ℝ}
    (hcont : Filter.Tendsto (fun p : ℝ × ℝ => g p.1 p.2) (𝓝 (a, a)) (𝓝 L))
    (hint : ∀ α : ℝ, IntervalIntegrable (g α) volume a α) :
    Filter.Tendsto (fun α => (α - a)⁻¹ * ∫ s in a..α, g α s) (𝓝[≠] a) (𝓝 L) := by sorry
