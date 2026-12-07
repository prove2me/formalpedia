-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NewformLiftLocalWhittaker.place_good
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:08:40.654841+00:00
-- url     : https://prove2.me/submissions/c6a44ffe-f087-47b1-851f-6c1f542c6c5b

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_93.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftLocalWhittaker
import Theorems.hex_b5.hex_f2.Thm_GlobalTheory_CompanionTheory_NewformLiftLocalWhittaker_unrC_unif
import Theorems.hex_f9.hex_ac.Thm_GlobalTheory_CompanionTheory_NewformLiftLocalWhittaker_unrC_unram
import Theorems.hex_89.hex_2f.Thm_GlobalTheory_CompanionTheory_NewformLiftLocalWhittaker_unrC_unit
import Theorems.hex_4e.hex_3c.Thm_GlobalTheory_CompanionTheory_NewformLiftLocalWhittaker_unram_ext
import Theorems.hex_dd.hex_1b.Thm_GlobalTheory_CompanionTheory_NewformLiftLocalWhittaker_unram_mul
import Theorems.hex_59.hex_26.Thm_GlobalTheory_CompanionTheory_NewformLiftLocalWhittaker_typeT_sub
import Theorems.hex_b0.hex_5b.Thm_GlobalTheory_CompanionTheory_NewformLiftLocalWhittaker_local_whittaker_transformation_law
import Theorems.hex_04.hex_da.Thm_GlobalTheory_CompanionTheory_NewformLiftLocalWhittaker_typeT_A
import Theorems.hex_4d.hex_62.Thm_GlobalTheory_CompanionTheory_NewformLiftLocalWhittaker_fac_gen
import Theorems.hex_b1.hex_e5.Thm_GlobalTheory_CompanionTheory_NewformLiftLocalWhittaker_sqrt_eq_mul
import Theorems.hex_cd.hex_ed.Thm_GroundTheory_Automorphic_HeckeAlgebra_mul_apply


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
theorem _root_.solution (hL : Loc2) (hU0 : U0) (hM0 : M0) (hB : B0) {φ : G2 → ℂ} (hφ : Continuous φ)
    {ω : HeckeCharacter ℚ}
    (hW : ∀ x g, Wh φ (uni2 x * g) = (adelicChar ℚ x : ℂ) * Wh φ g)
    (hZ : ∀ (z : Jd) g, Wh φ (dg2 z z * g) = (ω.toIdele z : ℂ) * Wh φ g)
    {v : Pl} {k : ℕ} (hk : 1 ≤ k) {A c : ℂ} (hcn : ‖c‖ = 1)
    (hpure : ∀ α β : ℂ, α + β = A → α * β = c * (pOf v : ℂ) ^ (k - 1) → ‖α‖ = ‖β‖)
    (hun : IsUnramifiedChar (localChar ω v)) (hωv : ((localChar ω v (unifUnit (Qv v)) : ℂˣ) : ℂ) = c)
    (hgood : ∀ g W, LocFn v φ g W → TypeT (A * (((pOf v : ℝ) ^ (1 - (k : ℝ) / 2) : ℝ) : ℂ)) W) :
    ∃ (μ₁ μ₂ : (Qv v)ˣ →* ℂˣ) (φ₀ : (Fin 2 → Qv v) → ℂ), IsUnit1 μ₁ ∧ IsUnit1 μ₂ ∧
      μ₁ * μ₂ = localChar ω v ∧ SB φ₀ ∧ W2 (localAdelicChar ℚ v) μ₁ μ₂ φ₀ 1 = 1 ∧
      (∀ g, finAt v g = 1 → ∀ x h, IsLoc2 v x h →
        Wh φ (g * h) = Wh φ g * W2 (localAdelicChar ℚ v) μ₁ μ₂ φ₀ x) ∧
      IsUnramifiedChar μ₁ ∧ IsUnramifiedChar μ₂ ∧ φ₀ = ind0 ∧
      ∃ α β : ℂˣ, (α : ℂ) + β = A ∧ (α : ℂ) * β = c * (pOf v : ℂ) ^ (k - 1) ∧
        (μ₁ * μ₂⁻¹) (unifUnit (Qv v)) = α / β := by
  obtain ⟨hψ, hq, hp, -, -, -, -⟩ := hB.1 v
  have hp0 : (0 : ℝ) < pOf v := by exact_mod_cast hp.pos
  have hpc : (pOf v : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hc0 : c ≠ 0 := by
    intro h
    rw [h, norm_zero] at hcn
    exact zero_ne_one hcn
  have hC0 : c * (pOf v : ℂ) ^ (k - 1) ≠ 0 := mul_ne_zero hc0 (pow_ne_zero _ hpc)
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (A ^ 2 - 4 * (c * (pOf v : ℂ) ^ (k - 1))) (n := 2) (by norm_num)
  obtain ⟨α, hα⟩ : ∃ α : ℂ, α = (A + d) / 2 := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℂ, β = (A - d) / 2 := ⟨_, rfl⟩
  have hs : α + β = A := by rw [hα, hβ]; ring
  have hm : α * β = c * (pOf v : ℂ) ^ (k - 1) := by
    rw [hα, hβ]
    linear_combination (-1 / 4 : ℂ) * hd
  have hα0 : α ≠ 0 := left_ne_zero_of_mul (hm ▸ hC0)
  have hβ0 : β ≠ 0 := right_ne_zero_of_mul (hm ▸ hC0)
  have hnorm := hpure α β hs hm
  obtain ⟨r, hrv⟩ : ∃ r : ℝ, r = ‖α‖ := ⟨_, rfl⟩
  have hr0 : 0 < r := hrv ▸ norm_pos_iff.2 hα0
  have hr2 : r ^ 2 = (pOf v : ℝ) ^ (k - 1) := by
    have h := congrArg norm hm
    rw [norm_mul, norm_mul, ← hnorm, hcn, one_mul, norm_pow, Complex.norm_natCast] at h
    rw [hrv, sq]
    exact h
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  have hr2c : (r : ℂ) ^ 2 = (pOf v : ℂ) ^ (k - 1) := by exact_mod_cast hr2
  obtain ⟨αU, hαU⟩ : ∃ αU : ℂˣ, (αU : ℂ) = α := ⟨Units.mk0 α hα0, rfl⟩
  obtain ⟨βU, hβU⟩ : ∃ βU : ℂˣ, (βU : ℂ) = β := ⟨Units.mk0 β hβ0, rfl⟩
  obtain ⟨rU, hrU⟩ : ∃ rU : ℂˣ, (rU : ℂ) = r := ⟨Units.mk0 _ hrc, rfl⟩
  have hz₁ : ‖((αU / rU : ℂˣ) : ℂ)‖ = 1 := by
    rw [Units.val_div_eq_div_val, hαU, hrU, norm_div, Complex.norm_real, Real.norm_of_nonneg hr0.le, ← hrv,
      div_self hr0.ne']
  have hz₂ : ‖((βU / rU : ℂˣ) : ℂ)‖ = 1 := by
    rw [Units.val_div_eq_div_val, hβU, hrU, norm_div, Complex.norm_real, Real.norm_of_nonneg hr0.le, ← hnorm, ← hrv,
      div_self hr0.ne']
  obtain ⟨μ₁, hμ₁⟩ : ∃ μ₁ : (Qv v)ˣ →* ℂˣ, μ₁ = unrC (αU / rU) := ⟨_, rfl⟩
  obtain ⟨μ₂, hμ₂⟩ : ∃ μ₂ : (Qv v)ˣ →* ℂˣ, μ₂ = unrC (βU / rU) := ⟨_, rfl⟩
  have un₁ : IsUnramifiedChar μ₁ := hμ₁ ▸ unrC_unram _
  have un₂ : IsUnramifiedChar μ₂ := hμ₂ ▸ unrC_unram _
  have u₁ : IsUnit1 μ₁ := hμ₁ ▸ unrC_unit hz₁
  have u₂ : IsUnit1 μ₂ := hμ₂ ▸ unrC_unit hz₂
  have v₁ : μ₁ (unifUnit (Qv v)) = αU / rU := by rw [hμ₁, unrC_unif]
  have v₂ : μ₂ (unifUnit (Qv v)) = βU / rU := by rw [hμ₂, unrC_unif]
  have e : μ₁ * μ₂ = localChar ω v := by
    refine unram_ext (unram_mul un₁ un₂) hun (Units.ext ?_)
    rw [hωv, MonoidHom.mul_apply, v₁, v₂, Units.val_mul, Units.val_div_eq_div_val, Units.val_div_eq_div_val,
      hαU, hβU, hrU, div_mul_div_comm, hm, ← sq, hr2c]
    field_simp
  obtain ⟨hs', h1, hT⟩ := hM0 (Qv v) _ hψ μ₁ μ₂ u₁ u₂ un₁ un₂
  have hv : ((Real.sqrt (residueCard (Qv v)) : ℝ) : ℂ) *
      (((μ₁ (unifUnit (Qv v)) : ℂˣ) : ℂ) + ((μ₂ (unifUnit (Qv v)) : ℂˣ) : ℂ)) =
      A * (((pOf v : ℝ) ^ (1 - (k : ℝ) / 2) : ℝ) : ℂ) := by
    rw [hq, v₁, v₂, Units.val_div_eq_div_val, Units.val_div_eq_div_val, hαU, hβU, hrU,
      sqrt_eq_mul hp0 hk hr0.le hr2, ← add_div, hs]
    push_cast
    field_simp
  rw [hv] at hT
  have hlaw := local_whittaker_transformation_law hL hψ u₁ u₂ hs'
  rw [e] at hlaw
  refine ⟨μ₁, μ₂, ind0, u₁, u₂, e, hs', h1, ?_, un₁, un₂, rfl, αU, βU, ?_, ?_, ?_⟩
  · exact fac_gen hB hW hZ (TypeT _) h1 hlaw (fun A c hA => typeT_sub c hA hT)
      (fun D hD hT' h0 => hU0 (Qv v) _ hψ _ _ D hD hT' h0)
      (fun hh hhl g => typeT_A hB hφ hgood hhl g)
  · rw [hαU, hβU, hs]
  · rw [hαU, hβU, hm]
  · rw [MonoidHom.mul_apply, MonoidHom.inv_apply, v₁, v₂, ← div_eq_mul_inv, div_div_div_cancel_right]
end GlobalTheory.CompanionTheory.NewformLiftLocalWhittaker
