-- Prove2me | solution 1 for GlobalTheory.Sieg.Gal.Rel.inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:22:19.731415+00:00
-- url     : https://prove2.me/submissions/b5b538ea-cf00-49c3-9f0e-c6c883d69150

import Mathlib
import Definitions.hex_bd.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Imports
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_39.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MultipliableAndSgNeZero
import Definitions.hex_9a.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelFunctionHolomorphic
import Definitions.hex_77.hex_21.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HasQExpansionModularForm
import Definitions.hex_28.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedSiegelUnitCoeffGaloisLevel
import Theorems.hex_94.hex_b7.Thm_GlobalTheory_Sieg_Gal_q_ne
import Theorems.hex_b7.hex_eb.Thm_GlobalTheory_Sieg_Gal_of_pow_mul
import Theorems.hex_62.hex_62.Thm_GlobalTheory_Sieg_Gal_exists_inv
import Theorems.hex_17.hex_f3.Thm_GlobalTheory_Sieg_Gal_Cj_congr
import Theorems.hex_bf.hex_9d.Thm_GlobalTheory_Sieg_Gal_Cj_mul
import Theorems.hex_91.hex_23.Thm_GlobalTheory_Sieg_Gal_Cj_qpow
import Theorems.hex_00.hex_fe.Thm_GlobalTheory_Sieg_Gal_Rel_congr
import Theorems.hex_46.hex_06.Thm_GlobalTheory_Sieg_Gal_Rel_mul
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_00.hex_d6.Thm_GlobalTheory_HasQExpansion_unique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped UpperHalfPlane MatrixGroups Manifold
open GlobalTheory.Sieg GlobalTheory.QFam GlobalTheory.Sieg.Model GlobalTheory.Sieg.Hol PowerSeries
open GlobalTheory GlobalTheory.Sieg GlobalTheory.Sieg.Gal
local notation "𝕢" => Function.Periodic.qParam
variable {σ : ℂ ≃+* ℂ} {h : ℝ} {f f' g g' : ℍ → ℂ}
namespace GlobalTheory.Sieg.Gal
namespace Rel
theorem _root_.solution (hh : 0 < h) (hf : Rel σ h f f') (hz : ∀ τ, f τ ≠ 0) (hz' : ∀ τ, f' τ ≠ 0) :
    Rel σ h (fun τ => (f τ)⁻¹) fun τ => (f' τ)⁻¹ := by
  obtain ⟨k, φ, a, b⟩ := hf
  have hφ : φ ≠ 0 := by
    rintro rfl
    have := a UpperHalfPlane.I
    simp only [map_zero, zero_mul] at this
    exact mul_ne_zero (pow_ne_zero k (q_ne h _)) (hz _) (this.unique hasSum_zero)
  obtain ⟨n, u, hu, rfl⟩ : ∃ (n : ℕ) (u : PowerSeries ℂ), coeff 0 u ≠ 0 ∧ φ = X ^ n * u := by
    refine ⟨φ.order.toNat, divXPowOrder φ, ?_, X_pow_order_mul_divXPowOrder.symm⟩
    rw [coeff_zero_eq_constantCoeff_apply, Ne, constantCoeff_divXPowOrder_eq_zero_iff]
    exact hφ
  rw [map_mul, map_pow, map_X] at b
  have a1 : HasQExpansion h (fun τ => (𝕢 h τ ^ n)⁻¹ * (𝕢 h τ ^ k * f τ)) u :=
    of_pow_mul n (a.congr fun τ => mul_inv_cancel_left₀ (pow_ne_zero _ (q_ne h τ)) _)
  have b1 : HasQExpansion h (fun τ => (𝕢 h τ ^ n)⁻¹ * (𝕢 h τ ^ k * f' τ)) (PowerSeries.map (σ : ℂ →+* ℂ) u) :=
    of_pow_mul n (b.congr fun τ => mul_inv_cancel_left₀ (pow_ne_zero _ (q_ne h τ)) _)
  obtain ⟨ψ, a2, e⟩ := exists_inv hh a1 hu fun τ =>
    mul_ne_zero (inv_ne_zero (pow_ne_zero _ (q_ne h τ))) (mul_ne_zero (pow_ne_zero _ (q_ne h τ)) (hz τ))
  obtain ⟨ψ', b2, e'⟩ := exists_inv hh b1 (by simpa using hu) fun τ =>
    mul_ne_zero (inv_ne_zero (pow_ne_zero _ (q_ne h τ))) (mul_ne_zero (pow_ne_zero _ (q_ne h τ)) (hz' τ))
  have e2 : ψ' = PowerSeries.map (σ : ℂ →+* ℂ) ψ := by
    have e3 := congrArg (PowerSeries.map (σ : ℂ →+* ℂ)) e
    rw [map_mul, map_one] at e3
    calc ψ' = ψ' * (PowerSeries.map (σ : ℂ →+* ℂ) u * PowerSeries.map (σ : ℂ →+* ℂ) ψ) := by rw [e3, mul_one]
      _ = (PowerSeries.map (σ : ℂ →+* ℂ) u * ψ') * PowerSeries.map (σ : ℂ →+* ℂ) ψ := by ring
      _ = _ := by rw [e', one_mul]
  subst e2
  refine ⟨n, ((Cj.qpow k).mul ⟨ψ, a2, b2⟩).congr (fun τ => ?_) fun τ => ?_⟩
  · have := q_ne h τ; have := hz τ; field_simp
  · have := q_ne h τ; have := hz' τ; field_simp
end Rel
end GlobalTheory.Sieg.Gal
