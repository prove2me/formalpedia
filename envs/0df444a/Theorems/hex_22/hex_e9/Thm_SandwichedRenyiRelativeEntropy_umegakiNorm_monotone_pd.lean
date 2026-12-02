-- Prove2me | Theorems.hex_22.hex_e9.Thm_SandwichedRenyiRelativeEntropy_umegakiNorm_monotone_pd
-- name    : SandwichedRenyiRelativeEntropy.umegakiNorm_monotone_pd
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T02:45:11.864881+00:00
-- url     : https://prove2.me/theorems/22e935be-27c6-5e3b-98e4-417ed5696896
-- title:
--   Sandwiched Renyi Relative Entropy: umegaki Norm monotone pd
-- statement:
--   **Data-processing for the Umegaki relative entropy, positive-definite case.**
--
--       Fully reduced to `tendsto_sandwichedRenyiDiv_umegakiNorm_right`: the finite-`α`
--       monotonicity `sandwichedRenyiDivNN_monotone` holds for every `α > 1`, and both
--       sides converge to `umegakiNorm` as `α → 1⁺`, so the inequality passes to the
--       limit.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/Umegaki/AlphaOneLinear.lean#L539-L563
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/Umegaki/AlphaOneLinear.lean#L539-L563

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

theorem SandwichedRenyiRelativeEntropy.umegakiNorm_monotone_pd
    {𝒦 : Type u} [Qudit 𝒦] [Nontrivial 𝒦]
    (Φ : CPTP ℋ 𝒦)
    {ρ σ : L ℋ} (hρ : ρ ∈ pdSetLM (ℋ := ℋ)) (hσ : σ ∈ pdSetLM (ℋ := ℋ))
    (hΦρ : Φ.toFun ρ ∈ pdSetLM (ℋ := 𝒦))
    (hΦσ : Φ.toFun σ ∈ pdSetLM (ℋ := 𝒦)) :
    umegakiNorm (Φ.toFun ρ) (Φ.toFun σ) ≤ umegakiNorm ρ σ := by sorry
