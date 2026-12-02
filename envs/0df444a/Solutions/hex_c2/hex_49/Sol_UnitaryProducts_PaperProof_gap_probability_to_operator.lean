-- Prove2me | solution 1 for UnitaryProducts.PaperProof.gap_probability_to_operator
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:19:34.985785+00:00
-- url     : https://prove2.me/submissions/74adc1f8-05c9-4bd8-887f-69a336fb20dd

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Definitions.hex_40.hex_43.Def_UnitaryProducts_Spectral_Weyl
public import Definitions.hex_bc.hex_3c.Def_UnitaryProducts_PaperProof_UniformConsequences
public import Definitions.hex_9c.hex_25.Def_UnitaryProducts_PaperProof_GapAdapted
public import Theorems.hex_d4.hex_4a.Thm_UnitaryProducts_PaperProof_gap_projection_probability
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology
open Real Set Matrix MeasureTheory Filter
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Corrector
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ
local notation "𝒯" => Matrix.toEuclideanCLM (n := Fin (d + 1)) (𝕜 := ℂ)
namespace UnitaryProducts.PaperProof
theorem _root_.solution {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {P Q U : E →L[ℂ] E}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (hU : U ∈ unitary (E →L[ℂ] E)) {η : ℝ} (hη : 0 ≤ η)
    (hGA : ∀ ψ : E, ‖ψ‖ = 1 → P ψ = ψ → 1 - ‖Q (U ψ)‖ ^ 2 ≤ η ^ 2) :
    ‖(1 - Q) * U * P‖ ≤ η := by
  have hvbound : ∀ v : E, P v = v → ‖(1 - Q) (U v)‖ ≤ η * ‖v‖ := by
    intro v hPv
    by_cases hv : v = 0
    · simp [hv]
    let c : ℂ := (‖v‖ : ℂ)⁻¹
    let ψ := c • v
    have hψ : ‖ψ‖ = 1 := norm_smul_inv_norm (𝕜 := ℂ) hv
    have hPψ : P ψ = ψ := by simp only [ψ, map_smul, hPv]
    have hsq : ‖(1 - Q) (U ψ)‖ ^ 2 ≤ η ^ 2 := by
      rw [gap_projection_probability hQ, ContinuousLinearMap.norm_map_of_mem_unitary hU, hψ,
        one_pow]
      exact hGA ψ hψ hPψ
    have hle := (sq_le_sq₀ (norm_nonneg _) hη).mp hsq
    have hc : ‖c‖ = ‖v‖⁻¹ := by simp [c]
    have hscaled : ‖(1 - Q) (U ψ)‖ = ‖v‖⁻¹ * ‖(1 - Q) (U v)‖ := by
      rw [show ψ = c • v from rfl, map_smul, map_smul, norm_smul, hc]
    rw [hscaled] at hle
    calc
      _ = ‖v‖ * (‖v‖⁻¹ * ‖(1 - Q) (U v)‖) := by rw [← mul_assoc, mul_inv_cancel₀
        (norm_ne_zero_iff.mpr hv), one_mul]
      _ ≤ ‖v‖ * η := mul_le_mul_of_nonneg_left hle (norm_nonneg _)
      _ = _ := mul_comm _ _
  obtain ⟨K, hK, hPK⟩ := isStarProjection_iff_eq_starProjection.mp hP
  letI := hK
  apply ContinuousLinearMap.opNorm_le_of_unit_norm hη
  intro x hx
  have hPx : P (P x) = P x := congrArg (fun A : E →L[ℂ] E ↦ A x) hP.isIdempotentElem.eq
  have hcontract : ‖P x‖ ≤ 1 := by
    rw [hPK]
    exact (K.norm_starProjection_apply_le x).trans_eq hx
  exact (hvbound (P x) hPx).trans ((mul_le_mul_of_nonneg_left hcontract hη).trans_eq (mul_one _))
end UnitaryProducts.PaperProof
