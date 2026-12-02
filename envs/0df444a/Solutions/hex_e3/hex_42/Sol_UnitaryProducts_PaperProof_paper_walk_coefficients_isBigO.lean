-- Prove2me | solution 1 for UnitaryProducts.PaperProof.paper_walk_coefficients_isBigO
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:32:46.185237+00:00
-- url     : https://prove2.me/submissions/feee6d53-cae9-48a0-8c36-0cb7e384510d

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_5d.hex_ce.Def_UnitaryProducts_PaperProof_UnifiedProducts
public import Definitions.hex_d7.hex_0a.Def_UnitaryProducts_Spectral_TrackedCircularBand
public import Definitions.hex_a9.hex_8c.Def_UnitaryProducts_PaperProof_CorProducts
public import Theorems.hex_a9.hex_19.Thm_UnitaryProducts_PaperProof_paperWalkSquare_eq_series
public import Theorems.hex_32.hex_c2.Thm_UnitaryProducts_PaperProof_cellConstant_eq_frameBound
public import Theorems.hex_0b.hex_07.Thm_UnitaryProducts_PaperProof_walk_coefficient_limits
public import Theorems.hex_b0.hex_23.Thm_UnitaryProducts_Paper_paperFrameMult_eq_series
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
public import Theorems.hex_c5.hex_7d.Thm_UnitaryProducts_walkLogSlope_closed
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter MeasureTheory
open UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.Paper.UnitStepsProse
open scoped Topology Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution :
    let κ : ℝ → ℝ := fun w ↦ if w = 0 then 1 else (w / 2) / Real.sin (w / 2)
    Asymptotics.IsBigO (𝓝[>] 0)
      (fun θ ↦ cellConstant (2 * π - θ) * κ (2 * π - θ))
      (fun θ : ℝ ↦ 1 / θ ^ 3) ∧
    Asymptotics.IsBigO (𝓝[>] 0)
      (fun θ ↦ (1 / 24 + frameMult (2 * π - θ)) * κ (2 * π - θ))
      (fun θ : ℝ ↦ 1 / θ ^ 3) ∧
    Asymptotics.IsBigO (𝓝[>] 0) (fun θ ↦ paperWalkSquare (2 * π - θ))
      (fun θ : ℝ ↦ 1 / θ ^ 3) := by
  intro κ
  have of_scaled_limit (f : ℝ → ℝ) (c : ℝ)
      (h : Tendsto (fun θ ↦ f θ * θ ^ 3) (𝓝[>] 0) (𝓝 c)) :
      Asymptotics.IsBigO (𝓝[>] 0) f (fun θ : ℝ ↦ 1 / θ ^ 3) := by
    refine Asymptotics.isBigO_of_div_tendsto_nhds ?_ c ?_
    · filter_upwards [self_mem_nhdsWithin] with θ hθ
      exact fun hzero ↦ False.elim ((one_div_ne_zero (pow_ne_zero _ (ne_of_gt hθ))) hzero)
    · simpa only [Pi.div_def, div_div_eq_mul_div, div_one] using h
  obtain ⟨hend, hsecond, hsquare⟩ := walk_coefficient_limits
  have hid : Tendsto (fun θ : ℝ ↦ θ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hev : ∀ᶠ θ in 𝓝[>] (0 : ℝ), θ ∈ Ioo 0 π := Ioo_mem_nhdsGT pi_pos
  refine ⟨of_scaled_limit _ 0 ?_, of_scaled_limit _ 0 ?_,
    of_scaled_limit _ (8 / π + 5 * π / 2 + 2) ?_⟩
  · have h := hend.mul hid
    rw [mul_zero] at h
    apply h.congr'
    filter_upwards [hev] with θ hθ
    have hw0 : 0 ≤ 2 * π - θ := by linarith [hθ.2, pi_pos]
    have hw : 2 * π - θ < 2 * π := by linarith [hθ.1]
    dsimp only [κ]
    rw [walkLogSlope_closed hw0 hw, cellConstant_eq_frameBound hw0 hw]
    dsimp only [uniform_c0]
    ring
  · have h := hsecond.mul hid
    rw [mul_zero] at h
    apply h.congr'
    filter_upwards [hev] with θ hθ
    have hw0 : 0 ≤ 2 * π - θ := by linarith [hθ.2, pi_pos]
    have hw : 2 * π - θ < 2 * π := by linarith [hθ.1]
    dsimp only [κ]
    rw [walkLogSlope_closed hw0 hw, paperFrameMult_eq_series hw0 hw]
    dsimp only [walkUniformSecond]
    ring
  · apply hsquare.congr'
    filter_upwards [hev] with θ hθ
    rw [paperWalkSquare_eq_series (by linarith [hθ.2, pi_pos]) (by linarith [hθ.1])]
end UnitaryProducts.PaperProof
