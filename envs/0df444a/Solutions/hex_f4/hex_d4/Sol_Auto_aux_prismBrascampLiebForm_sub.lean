-- Prove2me | solution 1 for Auto.aux_prismBrascampLiebForm_sub
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:03:38.027141+00:00
-- url     : https://prove2.me/submissions/f1486419-e7b9-4217-a3c8-2686fb46f15e

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_d6.hex_3e.Thm_Auto_aux_integrable_prismIntegrand
public import Theorems.hex_93.hex_6d.Thm_Auto_aux_memW0_sub

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (n l : ℕ) (hl : 1 ≤ l) (hln : l ≤ n)
    (K₁ K₂ : KKernel l) (hK₁ : MemW0 K₁) (hK₂ : MemW0 K₂)
    (F : Fin n → SchwartzMap (RealVector n) ℝ) :
    prismBrascampLiebForm n l hl hln K₁ (fun i x => F i x) -
      prismBrascampLiebForm n l hl hln K₂ (fun i x => F i x) =
      prismBrascampLiebForm n l hl hln (fun u => K₁ u - K₂ u) (fun i x => F i x) := by
  let P : KKernel l → ((RealVector l × RealVector l) × RealVector (n - l + 1)) → ℝ :=
    fun K p => K (p.1.2 - p.1.1, coordinateSum p.1.1 + coordinateSum p.2) *
      ∏ h : Fin l → Fin 2, ∏ i : Fin (n - l + 1),
        F (prismIndex hl hln i) (prismPoint hl hln p.1 p.2 h i)
  have hP₁ : Integrable (P K₁) := by
    simpa [P] using aux_integrable_prismIntegrand n l hl hln K₁ hK₁ F
  have hP₂ : Integrable (P K₂) := by
    simpa [P] using aux_integrable_prismIntegrand n l hl hln K₂ hK₂ F
  have hKsub : MemW0 (fun u => K₁ u - K₂ u) := aux_memW0_sub hK₁ hK₂
  have hPsub : Integrable (P (fun u => K₁ u - K₂ u)) := by
    simpa [P] using
      aux_integrable_prismIntegrand n l hl hln (fun u => K₁ u - K₂ u) hKsub F
  change (∫ y : RealVector l × RealVector l, ∫ x : RealVector (n - l + 1), P K₁ (y, x)) -
      (∫ y : RealVector l × RealVector l, ∫ x : RealVector (n - l + 1), P K₂ (y, x)) =
      ∫ y : RealVector l × RealVector l, ∫ x : RealVector (n - l + 1),
        P (fun u => K₁ u - K₂ u) (y, x)
  calc
    _ = (∫ p, P K₁ p) - (∫ p, P K₂ p) := by
      rw [show (∫ y : RealVector l × RealVector l, ∫ x : RealVector (n - l + 1),
          P K₁ (y, x)) = ∫ p, P K₁ p by
        simpa only [Measure.volume_eq_prod] using (integral_prod (P K₁) hP₁).symm]
      rw [show (∫ y : RealVector l × RealVector l, ∫ x : RealVector (n - l + 1),
          P K₂ (y, x)) = ∫ p, P K₂ p by
        simpa only [Measure.volume_eq_prod] using (integral_prod (P K₂) hP₂).symm]
    _ = ∫ p, P K₁ p - P K₂ p := (integral_sub hP₁ hP₂).symm
    _ = ∫ p, P (fun u => K₁ u - K₂ u) p := by
      apply integral_congr_ae
      filter_upwards [] with p
      dsimp [P]
      ring
    _ = ∫ y : RealVector l × RealVector l, ∫ x : RealVector (n - l + 1),
        P (fun u => K₁ u - K₂ u) (y, x) := by
      simpa only [Measure.volume_eq_prod] using
        (integral_prod (P (fun u => K₁ u - K₂ u)) hPsub)
end Auto
