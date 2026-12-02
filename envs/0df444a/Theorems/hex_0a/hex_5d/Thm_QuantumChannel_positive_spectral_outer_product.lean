-- Prove2me | Theorems.hex_0a.hex_5d.Thm_QuantumChannel_positive_spectral_outer_product
-- name    : QuantumChannel.positive_spectral_outer_product
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:38:24.310954+00:00
-- url     : https://prove2.me/theorems/0a5d0f3f-1c70-5557-ae4e-3ca2124ffc02
-- title:
--   Quantum Channel: positive spectral outer product
-- statement:
--   The Quantum Channel construction uses the positive spectral outer product property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/Representations.lean#L109-L136
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/Representations.lean#L109-L136

import Definitions.hex_41.hex_6a.Def_Quantum_QuantumMechanics_Channel_TensorModel
import Definitions.hex_4a.hex_85.Def_Quantum_QuantumMechanics_Channel_Representations
set_option autoImplicit true
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
open QuantumChannel
open QuantumState
open TensorProduct
universe u v w
variable {ℋ₁ : Type u} {ℋ₂ : Type v} [Qudit ℋ₁] [Qudit ℋ₂]
variable {ι : Type*} [DecidableEq ι] [Fintype ι]

theorem QuantumChannel.positive_spectral_outer_product
    {E : Type*} [Qudit E] (T : L E) (hT : 0 ≤ T) :
    let n := Module.finrank ℂ E
    let hTpos : T.IsPositive := (LinearMap.nonneg_iff_isPositive T).mp hT
    let hSym : T.IsSymmetric := hTpos.isSymmetric
    ∃ u : { i : Fin n // hSym.eigenvalues rfl i ≠ 0 } → E,
      T = ∑ a, outer_product (u a) (u a) := by sorry
