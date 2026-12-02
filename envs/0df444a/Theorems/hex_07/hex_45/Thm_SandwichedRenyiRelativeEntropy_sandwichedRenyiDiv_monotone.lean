-- Prove2me | Theorems.hex_07.hex_45.Thm_SandwichedRenyiRelativeEntropy_sandwichedRenyiDiv_monotone
-- name    : SandwichedRenyiRelativeEntropy.sandwichedRenyiDiv_monotone
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T02:40:38.197885+00:00
-- url     : https://prove2.me/theorems/07452ffa-91a8-500e-afe8-62cdff13b54f
-- title:
--   Sandwiched Renyi Relative Entropy: sandwiched Renyi Div monotone
-- statement:
--   Monotonicity of the sandwiched Rényi divergence under a CPTP map.
--
--   Source: this paper, arXiv:2607.05492v1, formalization of the main results in §4 (no individual paper
--   theorem number is assigned).
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/NonNeg/Monotonicity.lean#L308-L319
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/NonNeg/Monotonicity.lean#L308-L319

import Definitions.hex_21.hex_fd.Def_Quantum_QuantumEntropy_SandwichedRenyi_NonNeg_ContinuityCore
import Definitions.hex_80.hex_d8.Def_Quantum_QuantumEntropy_SandwichedRenyi_NonNeg_Monotonicity
set_option autoImplicit true
open SandwichedRenyiRelativeEntropy
open GeneralizedPerspectiveFunction QuantumState QuantumChannel MeasureTheory TensorProduct
open scoped ComplexOrder NNReal Topology
universe u

theorem SandwichedRenyiRelativeEntropy.sandwichedRenyiDiv_monotone
    {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]
    {𝒦 : Type u} [Qudit 𝒦] [Nontrivial 𝒦]
    (Φ : CPTP ℋ 𝒦)
    {α : ℝ} (hα_ge : (1 : ℝ) / 2 ≤ α) (hα_ne1 : α ≠ 1)
    {ρ σ : L ℋ}
    (hρ : ρ ∈ pdSetLM) (hσ : σ ∈ pdSetLM)
    (hΦρ : Φ.toFun ρ ∈ pdSetLM)
    (hΦσ : Φ.toFun σ ∈ pdSetLM) :
    sandwichedRenyiDiv α (Φ.toFun ρ) (Φ.toFun σ) ≤
      sandwichedRenyiDiv α ρ σ := by sorry
