-- Prove2me | Theorems.hex_21.hex_93.Thm_HaarUnitaryL_stinespring_haar_eq
-- name    : HaarUnitaryL.stinespring_haar_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:56:55.830357+00:00
-- url     : https://prove2.me/theorems/2193f2d8-4b04-59c5-9e70-27dd4f212e2f
-- title:
--   Haar Unitary L: stinespring haar eq
-- statement:
--   The Stinespring–Haar identity for linear maps: the maximally mixed first factor tensored
--   with the left partial trace of `U (τ ⊗ γ) U†` equals its first-factor Haar average.
--   Explicitly, `((finrank ℂ ℋ₁)⁻¹ • 1) ⊗ Tr_{ℋ₁} (U (τ ⊗ γ) U†) = twirlLeft (U (τ ⊗ γ) U†)`,
--   where `Tr_{ℋ₁}` (`QuantumChannel.traceOutLeft`) traces out the first tensor factor.
--
--   Source: arXiv:1306.5358v3, chapter-level reference (no numbered correspondence).
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/HaarTwirl.lean#L469-L476
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/HaarTwirl.lean#L469-L476

import Definitions.hex_b7.hex_8d.Def_Quantum_QuantumEntropy_HaarUnitaryMeasureCore
import Definitions.hex_a9.hex_ab.Def_Quantum_QuantumEntropy_HaarTwirl
set_option autoImplicit true
open QuantumState MeasureTheory TensorCFC
open HaarUnitaryCLM
open scoped TensorProduct
open HaarUnitaryL
universe u
variable {ℋ₁ ℋ₂ : Type u} [Qudit ℋ₁] [Qudit ℋ₂] [Nontrivial ℋ₁]

theorem HaarUnitaryL.stinespring_haar_eq
    (U : unitary (L (ℋ₁ ⊗[ℂ] ℋ₂))) (τ : L ℋ₁) (γ : L ℋ₂) :
    TensorProduct.map ((Module.finrank ℂ ℋ₁ : ℂ)⁻¹ • (1 : L ℋ₁))
      (QuantumChannel.traceOutLeft
        ((U : L (ℋ₁ ⊗[ℂ] ℋ₂)) * TensorProduct.map τ γ * star (U : L (ℋ₁ ⊗[ℂ] ℋ₂)))) =
    twirlLeft
      ((U : L (ℋ₁ ⊗[ℂ] ℋ₂)) * TensorProduct.map τ γ * star (U : L (ℋ₁ ⊗[ℂ] ℋ₂))) := by sorry
