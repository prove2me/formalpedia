-- Prove2me | Theorems.hex_22.hex_f4.Thm_SandwichedRenyiRelativeEntropy_QuasiJensenSupport_concavity_rightTwirl_quasi_invariant
-- name    : SandwichedRenyiRelativeEntropy.QuasiJensenSupport.concavity_rightTwirl_quasi_invariant
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T02:35:33.508998+00:00
-- url     : https://prove2.me/theorems/22f45dea-fdf4-5975-8519-9506c1e6a71c
-- title:
--   Quasi Jensen Support: concavity right Twirl quasi invariant
-- statement:
--   The Quasi Jensen Support construction uses the concavity right Twirl quasi invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/QuasiJensen/ConcavitySupportCore.lean#L687-L718
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/QuasiJensen/ConcavitySupportCore.lean#L687-L718

import Definitions.hex_a9.hex_ab.Def_Quantum_QuantumEntropy_HaarTwirl
import Definitions.hex_58.hex_87.Def_Quantum_QuantumEntropy_Common_RpowContinuity
import Definitions.hex_d2.hex_5e.Def_Quantum_QuantumEntropy_SandwichedRenyi_QuasiJensen_Cone
import Definitions.hex_ea.hex_a6.Def_Quantum_QuantumEntropy_SandwichedRenyi_QuasiJensen_ConcavitySupportCore
set_option autoImplicit true
open SandwichedRenyiRelativeEntropy
open QuantumState QuantumChannel MeasureTheory TensorProduct
open GeneralizedPerspectiveFunction
open scoped ComplexOrder NNReal Topology
universe u
open SandwichedRenyiRelativeEntropy.QuasiJensenSupport
attribute [local irreducible] sandwichedQuasi quasiVar

theorem SandwichedRenyiRelativeEntropy.QuasiJensenSupport.concavity_rightTwirl_quasi_invariant
    {𝒦 ℋ_env : Type u} [Qudit 𝒦] [Qudit ℋ_env] [Nontrivial 𝒦] [Nontrivial ℋ_env]
    [Nontrivial (𝒦 ⊗[ℂ] ℋ_env)] (α : ℝ)
    (Xρ Xσ : L (𝒦 ⊗[ℂ] ℋ_env)) (u : unitary (B ℋ_env)) :
    (sandwichedQuasi α
      ((concavityRightTwirlCLM Xρ.toContinuousLinearMap u :
        B (𝒦 ⊗[ℂ] ℋ_env)) : L (𝒦 ⊗[ℂ] ℋ_env))
      ((concavityRightTwirlCLM Xσ.toContinuousLinearMap u :
        B (𝒦 ⊗[ℂ] ℋ_env)) : L (𝒦 ⊗[ℂ] ℋ_env))).re =
      (sandwichedQuasi α Xρ Xσ).re := by sorry
