-- Prove2me | Theorems.hex_44.hex_6b.Thm_SandwichedRenyiRelativeEntropy_faithfulApprox_pdSetLM
-- name    : SandwichedRenyiRelativeEntropy.faithfulApprox_pdSetLM
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:54:28.932509+00:00
-- url     : https://prove2.me/theorems/446b5075-80dc-51c2-b6dd-48521a89f728
-- title:
--   Sandwiched Renyi Relative Entropy: faithful Approx pd Set LM
-- statement:
--   For `0 < λ ≤ 1` and `ρ ≠ 0` non-negative, `F_λ ρ` is positive definite:
--       `F_λ ρ = (1−λ)·Eρ + λ·(Tr ρ / d)·1`, where the second summand is `(positive
--         real)·1 ∈ pdSetLM`
--       (since `Tr ρ > 0`) and the first is non-negative.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/Common/FaithfulApproximation.lean#L269-L314
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/Common/FaithfulApproximation.lean#L269-L314

import Definitions.hex_00.hex_b7.Def_Quantum_QuantumEntropy_Common_SupportOrder
import Definitions.hex_38.hex_5a.Def_Quantum_QuantumEntropy_Common_PositiveDefinitePerturbation
import Definitions.hex_8f.hex_b1.Def_Quantum_QuantumMechanics_Channel_Basic
import Definitions.hex_10.hex_b8.Def_Quantum_QuantumEntropy_Common_TraceReCore
import Definitions.hex_b5.hex_85.Def_Quantum_QuantumEntropy_Common_FaithfulApproximation
set_option autoImplicit true
open SandwichedRenyiRelativeEntropy
open GeneralizedPerspectiveFunction QuantumState QuantumChannel MeasureTheory TensorProduct
open scoped ComplexOrder NNReal Topology
universe u

theorem SandwichedRenyiRelativeEntropy.faithfulApprox_pdSetLM
    {ℋ 𝒦 : Type u} [Qudit ℋ] [Nontrivial ℋ] [Qudit 𝒦] [Nontrivial 𝒦]
    (Φ : QuantumChannel.CPTP ℋ 𝒦)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    {ρ : L ℋ} (hρ : 0 ≤ ρ) (hρ0 : ρ ≠ 0) :
    (faithfulApprox Φ lam hlam0.le hlam1).toFun ρ ∈ pdSetLM (ℋ := 𝒦) := by sorry
