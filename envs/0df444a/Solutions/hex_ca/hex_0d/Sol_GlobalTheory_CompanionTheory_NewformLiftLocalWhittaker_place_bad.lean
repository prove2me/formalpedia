-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NewformLiftLocalWhittaker.place_bad
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:08:39.858556+00:00
-- url     : https://prove2.me/submissions/e929d170-23e1-42e8-a953-4547a68ad423

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_93.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftLocalWhittaker
import Theorems.hex_b5.hex_f2.Thm_GlobalTheory_CompanionTheory_NewformLiftLocalWhittaker_unrC_unif
import Theorems.hex_f9.hex_ac.Thm_GlobalTheory_CompanionTheory_NewformLiftLocalWhittaker_unrC_unram
import Theorems.hex_89.hex_2f.Thm_GlobalTheory_CompanionTheory_NewformLiftLocalWhittaker_unrC_unit
import Theorems.hex_43.hex_f9.Thm_GlobalTheory_CompanionTheory_NewformLiftLocalWhittaker_conductor_twist
import Theorems.hex_d4.hex_93.Thm_GlobalTheory_CompanionTheory_NewformLiftLocalWhittaker_typeU_sub
import Theorems.hex_b0.hex_5b.Thm_GlobalTheory_CompanionTheory_NewformLiftLocalWhittaker_local_whittaker_transformation_law
import Theorems.hex_68.hex_d9.Thm_GlobalTheory_CompanionTheory_NewformLiftLocalWhittaker_typeU_A
import Theorems.hex_4d.hex_62.Thm_GlobalTheory_CompanionTheory_NewformLiftLocalWhittaker_fac_gen
import Theorems.hex_cd.hex_ed.Thm_GroundTheory_Automorphic_HeckeAlgebra_mul_apply
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_ca.hex_2c.Thm_GroundTheory_Automorphic_Spherical_Bdd_mul
import Theorems.hex_5a.hex_0f.Thm_GroundTheory_Automorphic_Spherical_MBdd_mul
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_af.hex_3d.Thm_GroundTheory_LocalField_IsCharacter_mul
import Theorems.hex_66.hex_21.Thm_GroundTheory_LocalField_continuous_quasiChar_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt restrictedTensor2 godementSection archSection partialLFunction modPow)
open GroundTheory.Automorphic.GL2Classical (realEmb realPart Gamma0Level archLift)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NewformLiftLocalWhittaker
open Ad3 Ad3.R
namespace GlobalTheory.CompanionTheory.NewformLiftLocalWhittaker
theorem _root_.solution (hL : Loc2) (hU1 : U1) (hM1 : M1) (hB : B0) {φ : G2 → ℂ} (hφ : Continuous φ)
    {ω : HeckeCharacter ℚ}
    (hW : ∀ x g, Wh φ (uni2 x * g) = (adelicChar ℚ x : ℂ) * Wh φ g)
    (hZ : ∀ (z : Jd) g, Wh φ (dg2 z z * g) = (ω.toIdele z : ℂ) * Wh φ g)
    {v : Pl} {n : ℕ} {lam : ℂ} (hn : 1 ≤ n) (hc : quasiCharConductor (localChar ω v) = n)
    (hl : ‖lam‖ ^ 2 = (pOf v : ℝ))
    (hbad : ∀ g W, LocFn v φ g W → TypeU (localChar ω v) n lam W) :
    ∃ (μ₁ μ₂ : (Qv v)ˣ →* ℂˣ) (φ₀ : (Fin 2 → Qv v) → ℂ), IsUnit1 μ₁ ∧ IsUnit1 μ₂ ∧
      μ₁ * μ₂ = localChar ω v ∧ SB φ₀ ∧ W2 (localAdelicChar ℚ v) μ₁ μ₂ φ₀ 1 = 1 ∧
      ∀ g, finAt v g = 1 → ∀ x h, IsLoc2 v x h →
        Wh φ (g * h) = Wh φ g * W2 (localAdelicChar ℚ v) μ₁ μ₂ φ₀ x := by
  obtain ⟨hψ, hq, hp, -, -, -, hω⟩ := hB.1 v
  have hω' := hω ω
  have hp0 : (0 : ℝ) < pOf v := by exact_mod_cast hp.pos
  have hs0 : Real.sqrt (pOf v) ≠ 0 := (Real.sqrt_pos.2 hp0).ne'
  have hln : ‖lam‖ = Real.sqrt (pOf v) := by rw [← hl, Real.sqrt_sq (norm_nonneg _)]
  have hlam : lam ≠ 0 := by
    intro h
    rw [h, norm_zero] at hln
    exact hs0 hln.symm
  have hr : ((Real.sqrt (pOf v) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs0
  obtain ⟨z, hzv⟩ : ∃ z : ℂˣ, (z : ℂ) = lam / ((Real.sqrt (pOf v) : ℝ) : ℂ) :=
    ⟨Units.mk0 _ (div_ne_zero hlam hr), rfl⟩
  have hz : ‖(z : ℂ)‖ = 1 := by
    rw [hzv, norm_div, hln, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_self hs0]
  obtain ⟨μ₂, hμ₂⟩ : ∃ μ₂ : (Qv v)ˣ →* ℂˣ, μ₂ = unrC z := ⟨_, rfl⟩
  obtain ⟨μ₁, hμ₁⟩ : ∃ μ₁ : (Qv v)ˣ →* ℂˣ, μ₁ = localChar ω v * μ₂⁻¹ := ⟨_, rfl⟩
  have un₂ : IsUnramifiedChar μ₂ := hμ₂ ▸ unrC_unram z
  have u₂ : IsUnit1 μ₂ := hμ₂ ▸ unrC_unit hz
  have u₁ : IsUnit1 μ₁ := by
    refine ⟨hμ₁ ▸ hω'.1.mul (continuous_quasiChar_inv u₂.1), fun x => ?_⟩
    have h1 := hω'.2 x
    have h2 := u₂.2 x
    rw [hμ₁, MonoidHom.mul_apply, MonoidHom.inv_apply, Units.val_mul, norm_mul, Units.val_inv_eq_inv_val,
      norm_inv, h1, h2]
    norm_num
  have e : μ₁ * μ₂ = localChar ω v := by rw [hμ₁]; exact inv_mul_cancel_right _ _
  have hcond : quasiCharConductor μ₁ = n := by rw [hμ₁, conductor_twist un₂, hc]
  obtain ⟨φ₀, hs, h1, hT⟩ := hM1 (Qv v) _ hψ μ₁ μ₂ u₁ u₂ un₂ (by omega)
  have hv : ((Real.sqrt (residueCard (Qv v)) : ℝ) : ℂ) * ((μ₂ (unifUnit (Qv v)) : ℂˣ) : ℂ) = lam := by
    rw [hq, hμ₂, unrC_unif, hzv]
    field_simp
  rw [hcond, e, hv] at hT
  refine ⟨μ₁, μ₂, φ₀, u₁, u₂, e, hs, h1, ?_⟩
  have hlaw := local_whittaker_transformation_law hL hψ u₁ u₂ hs
  rw [e] at hlaw
  exact fac_gen hB hW hZ (TypeU (localChar ω v) n lam) h1 hlaw (fun A c hA => typeU_sub c hA hT)
    (fun D hD hT' h0 => hU1 (Qv v) _ hψ _ n lam D hn hlam hD hT' h0)
    (fun hh hhl g => typeU_A hB hφ hbad hhl g)
end GlobalTheory.CompanionTheory.NewformLiftLocalWhittaker
