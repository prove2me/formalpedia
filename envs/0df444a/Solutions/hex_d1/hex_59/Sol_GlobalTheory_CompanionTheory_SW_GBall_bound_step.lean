-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.GBall.bound_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T23:54:13.823266+00:00
-- url     : https://prove2.me/submissions/4cd08450-8cb1-40c3-ad3d-7768392e9fb0

import Mathlib
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_16.hex_2f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LocalQuadraticDensityNearOneStatement
import Definitions.hex_d5.hex_a4.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_StandardLocalHaarPropertiesStatement
import Definitions.hex_06.hex_03.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CompletionIsLocalRingStatement
import Definitions.hex_75.hex_2b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LocalQuadraticDensityBoundNonzero
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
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
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.GBall
variable {F : Type} [Field F] [NumberField F]
variable {v : HeightOneSpectrum (𝓞 F)} {ι : Type} [Fintype ι]
namespace GlobalTheory.CompanionTheory.SW.GBall
theorem _root_.solution {q : ℝ} {M : ℕ} (hq : 2 ≤ q) (hM : 3 ≤ M) {Dp D' : ℝ}
    (hD' : |D' - 1| ≤ 2 / q ^ (M - 1))
    (hDp : |Dp - 1| ≤ 1 / q ^ (M - 1) + 1 / q ^ (2 * M - 1)) :
    |Dp + q ^ 2 / q ^ (2 * M) * D' - 1| ≤ 2 / q ^ (M - 1) := by
  have hq0 : 0 < q := by linarith
  obtain ⟨k, rfl⟩ : ∃ k, M = k + 3 := ⟨M - 3, by omega⟩
  have e1 : k + 3 - 1 = k + 2 := by omega
  have e2 : 2 * (k + 3) - 1 = 2 * (k + 2) + 1 := by omega
  have e3 : 2 * (k + 3) = 2 * (k + 2) + 2 := by omega
  rw [e1] at hD' hDp ⊢
  rw [e2] at hDp
  rw [e3]
  have f1 : q ^ (2 * (k + 2) + 1) = (q ^ (k + 2)) ^ 2 * q := by rw [pow_succ, pow_mul']
  have f2 : q ^ (2 * (k + 2) + 2) = (q ^ (k + 2)) ^ 2 * q ^ 2 := by rw [pow_add, pow_mul']
  rw [f1] at hDp
  rw [f2]
  have ht4 : 4 ≤ q ^ (k + 2) := by
    have h1 : q ^ 2 ≤ q ^ (k + 2) := pow_le_pow_right₀ (by linarith) (by omega)
    nlinarith
  generalize q ^ (k + 2) = t at ht4 hD' hDp ⊢
  have htpos : 0 < t := by linarith
  have hqr : q ^ 2 / (t ^ 2 * q ^ 2) * D' = (1 / t) ^ 2 * D' := by
    field_simp
  have hf1 : 1 / (t ^ 2 * q) = (1 / t) ^ 2 * (1 / q) := by field_simp
  have hf2 : 2 / t = 2 * (1 / t) := by ring
  rw [hqr, hf2]
  rw [hf2] at hD'
  rw [hf1] at hDp
  have hu0 : 0 < 1 / t := by positivity
  have hu4 : 1 / t ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) ht4
  have hr0 : 0 < 1 / q := by positivity
  have hr2 : 1 / q ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hq
  generalize 1 / t = u at hu0 hu4 hD' hDp ⊢
  generalize 1 / q = r at hr0 hr2 hDp
  rw [abs_le] at hD' hDp ⊢
  obtain ⟨hb1, hb2⟩ := hD'
  obtain ⟨ha1, ha2⟩ := hDp
  have p1 := mul_le_mul_of_nonneg_left hb2 (sq_nonneg u)
  have p2 := mul_le_mul_of_nonneg_left hb1 (sq_nonneg u)
  have p3 := mul_le_mul_of_nonneg_left hr2 (sq_nonneg u)
  have p4 := mul_le_mul_of_nonneg_left hu4 hu0.le
  have p5 := mul_le_mul_of_nonneg_left hu4 (sq_nonneg u)
  have p6 := mul_nonneg (sq_nonneg u) hr0.le
  constructor <;> nlinarith
end GlobalTheory.CompanionTheory.SW.GBall
