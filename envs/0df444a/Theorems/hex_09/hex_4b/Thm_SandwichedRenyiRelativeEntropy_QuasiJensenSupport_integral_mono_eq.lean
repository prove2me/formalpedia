-- Prove2me | Theorems.hex_09.hex_4b.Thm_SandwichedRenyiRelativeEntropy_QuasiJensenSupport_integral_mono_eq
-- name    : SandwichedRenyiRelativeEntropy.QuasiJensenSupport.integral_mono_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T02:35:32.77539+00:00
-- url     : https://prove2.me/theorems/094b83ce-c6c0-5d4b-b24f-3cd1de41be23
-- title:
--   Quasi Jensen Support: integral mono eq
-- statement:
--   The Quasi Jensen Support construction uses the integral mono eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/QuasiJensen/ConcavitySupportCore.lean#L681-L685
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/QuasiJensen/ConcavitySupportCore.lean#L681-L685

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

theorem SandwichedRenyiRelativeEntropy.QuasiJensenSupport.integral_mono_eq
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℝ} {c : ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hfg : ∀ x, f x ≤ g x)
    (hg_eq : (∫ x, g x ∂μ) = c) : (∫ x, f x ∂μ) ≤ c := by sorry
