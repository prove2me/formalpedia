-- Prove2me | solution 1 for OAI.TriangularHilbert.exists_cubic_approximation
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-19T04:28:22.132328+00:00
-- url     : https://prove2.me/submissions/89f15537-db2f-4738-a407-236454ab8b6a

import Mathlib
import Definitions.hex_7e.hex_52.Def_TriangularHilbert
import Definitions.hex_a9.hex_bb.Def_OAI_Analysis_TriangularHilbert_Gaussian
import Definitions.hex_3c.hex_48.Def_OAI_Analysis_TriangularHilbert_MeshMass
import Definitions.hex_d6.hex_ef.Def_OAI_Analysis_TriangularHilbert_GaussianMoments
import Definitions.hex_36.hex_9d.Def_OAI_Analysis_TriangularHilbert_SignedWindowScalar
import Definitions.hex_4d.hex_c5.Def_OAI_Analysis_TriangularHilbert_MatrixSupport
import Definitions.hex_11.hex_d8.Def_OAI_Analysis_TriangularHilbert_Support
import Definitions.hex_91.hex_b7.Def_OAI_Analysis_TriangularHilbert_WeightedGram
import Definitions.hex_ee.hex_c8.Def_OAI_Analysis_TriangularHilbert_WeightedStar
import Definitions.hex_0e.hex_86.Def_OAI_Analysis_TriangularHilbert_GroupedGaussian
import Definitions.hex_e8.hex_ac.Def_OAI_Analysis_TriangularHilbert_HeatStar
import Definitions.hex_fc.hex_f4.Def_OAI_Analysis_TriangularHilbert_HeatCost
import Definitions.hex_50.hex_0a.Def_OAI_Analysis_TriangularHilbert_NormBounds
import Definitions.hex_fa.hex_50.Def_OAI_Analysis_TriangularHilbert_HeatInsert
import Definitions.hex_fc.hex_fc.Def_OAI_Analysis_TriangularHilbert_GaussianDom
import Definitions.hex_ab.hex_d4.Def_OAI_Analysis_TriangularHilbert_PlaneChart
import Definitions.hex_8d.hex_19.Def_OAI_Analysis_TriangularHilbert_PlaneDom
import Definitions.hex_a0.hex_04.Def_OAI_Analysis_TriangularHilbert_HeatBound
import Definitions.hex_19.hex_7b.Def_OAI_Analysis_TriangularHilbert_GramDeriv
import Definitions.hex_c4.hex_6a.Def_OAI_Analysis_TriangularHilbert_PlaneIntegral
import Definitions.hex_51.hex_1c.Def_OAI_Analysis_TriangularHilbert_PlaneDissipation
import Definitions.hex_6f.hex_e3.Def_OAI_Analysis_TriangularHilbert_SignedTraceOrder
import Definitions.hex_6b.hex_83.Def_OAI_Analysis_TriangularHilbert_MassPlane
import Definitions.hex_22.hex_0b.Def_OAI_Analysis_TriangularHilbert_SignedConvolution
import Definitions.hex_04.hex_e1.Def_OAI_Analysis_TriangularHilbert_RankJump
import Definitions.hex_47.hex_92.Def_OAI_Analysis_TriangularHilbert_ZeroStar
import Definitions.hex_dc.hex_55.Def_OAI_Analysis_TriangularHilbert_StarJump
import Definitions.hex_bc.hex_d8.Def_OAI_Analysis_TriangularHilbert_InitialAlgebra
import Definitions.hex_c2.hex_82.Def_OAI_Analysis_TriangularHilbert_InitialPlane
import Definitions.hex_aa.hex_58.Def_OAI_Analysis_TriangularHilbert_TotalJump
import Definitions.hex_e1.hex_8b.Def_OAI_Analysis_TriangularHilbert_IntWeak
import Definitions.hex_00.hex_b5.Def_OAI_Analysis_TriangularHilbert_StrongLayer
import Definitions.hex_09.hex_81.Def_OAI_Analysis_TriangularHilbert_IntMax
import Definitions.hex_0d.hex_95.Def_OAI_Analysis_TriangularHilbert_FiniteLineMax
import Definitions.hex_6f.hex_9b.Def_OAI_Analysis_TriangularHilbert_MeshJump
import Definitions.hex_4c.hex_06.Def_OAI_Analysis_TriangularHilbert_JumpScalar
import Definitions.hex_b2.hex_2b.Def_OAI_Analysis_TriangularHilbert_Switch
import Definitions.hex_52.hex_db.Def_OAI_Analysis_TriangularHilbert_MaskedDissipation
import Definitions.hex_9d.hex_0a.Def_OAI_Analysis_TriangularHilbert_SortedWindows
import Definitions.hex_dc.hex_ea.Def_OAI_Analysis_TriangularHilbert_MaskedActual
import Definitions.hex_24.hex_2c.Def_OAI_Analysis_TriangularHilbert_SignedCenter
import Definitions.hex_1f.hex_62.Def_OAI_Analysis_TriangularHilbert_SelectedScale
import Definitions.hex_67.hex_16.Def_OAI_Analysis_TriangularHilbert_DiscretePairing
import Definitions.hex_8a.hex_c7.Def_OAI_Analysis_TriangularHilbert_SmoothFormula
import Definitions.hex_90.hex_56.Def_OAI_Analysis_TriangularHilbert_ErrorEnvelope
import Definitions.hex_de.hex_b0.Def_OAI_Analysis_TriangularHilbert_ErrorPairing
import Definitions.hex_64.hex_5b.Def_OAI_Analysis_TriangularHilbert_HardPairing
import Definitions.hex_46.hex_64.Def_OAI_Analysis_TriangularHilbert_GridCell
import Definitions.hex_16.hex_1f.Def_OAI_Analysis_TriangularHilbert_Quantization
import Definitions.hex_b1.hex_3d.Def_OAI_Analysis_TriangularHilbert_GridLine
import Definitions.hex_a4.hex_84.Def_OAI_Analysis_TriangularHilbert_BoundedBox
import Definitions.hex_4f.hex_fc.Def_OAI_Analysis_TriangularHilbert_SampledOutput
import Definitions.hex_e4.hex_6a.Def_OAI_Analysis_TriangularHilbert_CyclicSlice
import Definitions.hex_e5.hex_73.Def_OAI_Analysis_TriangularHilbert_RationalSup
import Definitions.hex_52.hex_e1.Def_OAI_Analysis_TriangularHilbert_FiniteMoment
import Definitions.hex_ce.hex_80.Def_OAI_Analysis_TriangularHilbert_SampledMoment
import Definitions.hex_41.hex_fa.Def_OAI_Analysis_TriangularHilbert_FiniteDual
import Definitions.hex_62.hex_54.Def_OAI_Analysis_TriangularHilbert_DiscreteMax

open OAI OAI.TriangularHilbert
universe uα
open MeasureTheory Filter
open scoped Topology ENNReal NNReal


theorem solution (f : ℝ×ℝ → ℂ) (hf : MemLp f 3 volume) :
    ∃ g : ℕ → ℝ×ℝ → ℂ, (∀ n, Continuous (g n) ∧ HasCompactSupport (g n) ∧ MemLp (g n) 3 volume) ∧
      ∃ D : ℝ×ℝ → ℝ, Integrable D ∧ (∀ z, 0 ≤ D z) ∧
        (∀ᵐ z : ℝ×ℝ, (∀ n, ‖g n z‖^3 ≤ D z) ∧ Tendsto (fun n => g n z) atTop (𝓝 (f z))) := by
  have hex : ∀ n : ℕ, ∃ g : ℝ×ℝ → ℂ, HasCompactSupport g ∧ eLpNorm (f - g) 3 volume ≤ (1/2 : ℝ≥0∞)^n ∧
      Continuous g ∧ MemLp g 3 volume := fun n =>
    hf.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num) (by simp)
  choose g hgc hgL hgcont hgm using hex
  set e : ℕ → ℝ×ℝ → ℝ≥0∞ := fun n z => ‖f z - g n z‖ₑ ^ (3:ℝ) with he
  have hem : ∀ n, AEMeasurable (e n) := fun n =>
    ((hf.1.sub (hgm n).1).enorm).pow_const _
  have hI : ∀ n, ∫⁻ z, e n z ≤ (1/2 : ℝ≥0∞)^n := by
    intro n
    have h1 : ∫⁻ z, e n z = eLpNorm (f - g n) 3 volume ^ (3:ℝ) := by
      rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num), ENNReal.toReal_ofNat,
        ← lintegral_rpow_enorm_eq_rpow_eLpNorm' (by norm_num)]
      rfl
    rw [h1]
    calc eLpNorm (f - g n) 3 volume ^ (3:ℝ) ≤ ((1/2 : ℝ≥0∞)^n) ^ (3:ℝ) :=
          ENNReal.rpow_le_rpow (hgL n) (by norm_num)
      _ ≤ ((1/2 : ℝ≥0∞)^n) ^ (1:ℝ) := by
          apply ENNReal.rpow_le_rpow_of_exponent_ge
          · exact pow_le_one₀ (by norm_num) (by norm_num)
          · norm_num
      _ = (1/2 : ℝ≥0∞)^n := ENNReal.rpow_one _
  set T : ℝ×ℝ → ℝ≥0∞ := fun z => ∑' n, e n z with hT
  have hTm : AEMeasurable T := AEMeasurable.ennreal_tsum hem
  have hTI : ∫⁻ z, T z ≠ ⊤ := by
    rw [hT, lintegral_tsum hem]
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hI)
    rw [ENNReal.tsum_geometric]
    norm_num
  have hTfin := ae_lt_top' hTm hTI
  refine ⟨g, fun n => ⟨hgcont n, hgc n, hgm n⟩, fun z => 4 * ‖f z‖ ^ (3:ℝ) + 4 * (T z).toReal, ?_, ?_, ?_⟩
  · have h1 : Integrable (fun z => ‖f z‖ ^ (3:ℝ)) := by
      have := hf.integrable_norm_rpow (by norm_num) (by norm_num)
      simpa using this
    exact (h1.const_mul 4).add ((integrable_toReal_of_lintegral_ne_top hTm hTI).const_mul 4)
  · intro z; positivity
  · filter_upwards [hTfin] with z hz
    have hz' : T z ≠ ⊤ := hz.ne
    have hconv : ∀ n, (e n z).toReal = ‖f z - g n z‖ ^ (3:ℕ) := by
      intro n
      simp only [he]
      rw [← ENNReal.toReal_rpow, toReal_enorm, ← Real.rpow_natCast]
      norm_num
    refine ⟨fun n => ?_, ?_⟩
    · have hle : (e n z).toReal ≤ (T z).toReal :=
        ENNReal.toReal_mono hz' (ENNReal.le_tsum (f := fun n => e n z) n)
      rw [hconv] at hle
      have hf3 : ‖f z‖ ^ (3:ℝ) = ‖f z‖ ^ (3:ℕ) := by rw [← Real.rpow_natCast]; norm_num
      rw [hf3]
      have ha := norm_nonneg (f z)
      have hb := norm_nonneg (f z - g n z)
      have htri : ‖g n z‖ ≤ ‖f z‖ + ‖f z - g n z‖ := by
        have := norm_sub_le (f z) (f z - g n z)
        simp only [sub_sub_cancel] at this
        exact this
      have h4 : ‖g n z‖ ^ 3 ≤ (‖f z‖ + ‖f z - g n z‖) ^ 3 := pow_le_pow_left₀ (norm_nonneg _) htri 3
      nlinarith [mul_nonneg (add_nonneg ha hb) (sq_nonneg (‖f z‖ - ‖f z - g n z‖))]
    · have h0 : Tendsto (fun n => e n z) atTop (𝓝 0) := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hz'
      have h1 : Tendsto (fun n => (e n z).toReal) atTop (𝓝 0) := by
        have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h0
        rw [ENNReal.toReal_zero] at this
        exact this
      simp_rw [hconv] at h1
      have h2 : Tendsto (fun n => (‖f z - g n z‖ ^ (3:ℕ)) ^ ((3:ℕ)⁻¹ : ℝ)) atTop (𝓝 0) := by
        have := h1.rpow_const (p := ((3:ℕ)⁻¹ : ℝ)) (Or.inr (by norm_num))
        simpa [Real.zero_rpow] using this
      have h3 : Tendsto (fun n => ‖g n z - f z‖) atTop (𝓝 0) := by
        refine h2.congr (fun n => ?_)
        rw [Real.pow_rpow_inv_natCast (norm_nonneg _) (by norm_num), norm_sub_rev]
      exact tendsto_iff_norm_sub_tendsto_zero.mpr h3

