-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.Core.ThetaBound.add_le_mul_pow_of_sq_le_of_le_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:54:30.415653+00:00
-- url     : https://prove2.me/submissions/354826d1-0b3a-4a82-91ed-27d53013e133

import Mathlib
import Definitions.hex_48.hex_97.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_CountData
import Definitions.hex_46.hex_a1.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteAdeleTopologyStatement
import Definitions.hex_e9.hex_90.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GaussianSumOfCounting
import Definitions.hex_b2.hex_bb.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ThetaAverageExpectedCount
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology GlobalTheory.CompanionTheory.SW.Core
open scoped ENNReal NNReal MatrixGroups
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.Core GlobalTheory.CompanionTheory.SW.Core.ThetaBound
variable {F : Type} [Field F] [NumberField F] {ι : Type} [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.CompanionTheory.SW.Core.ThetaBound
theorem _root_.solution {w T κ C₀ C' : ℝ} {n : ℕ} (hT : 0 < T) (hκ : 0 < κ) (hC₀ : 0 ≤ C₀) (hw0 : 0 ≤ w)
    (hw : w ≤ Real.sqrt (T / κ) ^ n) :
    w * (C₀ * (C' * (Real.sqrt T ^ n)⁻¹)) ≤ C₀ * |C'| * Real.sqrt κ⁻¹ ^ n := by
  have hs : Real.sqrt (T / κ) = Real.sqrt T * Real.sqrt κ⁻¹ := by
    rw [div_eq_mul_inv, Real.sqrt_mul hT.le]
  have hsT : 0 < Real.sqrt T ^ n := pow_pos (Real.sqrt_pos.mpr hT) n
  have h1 : w * (Real.sqrt T ^ n)⁻¹ ≤ Real.sqrt κ⁻¹ ^ n := by
    rw [← div_eq_mul_inv, div_le_iff₀ hsT, mul_comm (Real.sqrt κ⁻¹ ^ n), ← mul_pow, ← hs]
    exact hw
  have h2 : 0 ≤ w * (Real.sqrt T ^ n)⁻¹ := by positivity
  calc w * (C₀ * (C' * (Real.sqrt T ^ n)⁻¹)) = C₀ * C' * (w * (Real.sqrt T ^ n)⁻¹) := by ring
    _ ≤ C₀ * |C'| * (w * (Real.sqrt T ^ n)⁻¹) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_abs_self _) hC₀) h2
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
end GlobalTheory.CompanionTheory.SW.Core.ThetaBound
