-- Prove2me | solution 2 for OAI.TriangularHilbert.exists_cubic_approximation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-10-19T05:27:01.180845+00:00
-- url     : https://prove2.me/submissions/d2d4b50e-87ea-428f-b74e-1b82e770047a

-- Generated from openai/math@1581d4c lean/OAI/Analysis/TriangularHilbert/CubicApprox.lean:L41-L76
-- (upload_full_project.md Phase 4): solution for node OAI.TriangularHilbert.exists_cubic_approximation. The node keeps its source
-- declaration (inside its namespace, so name resolution is unchanged) next to the proof-only
-- helpers it needs; the top-level `theorem solution` has its type (`type_of%`) and is proved by it.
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

-- ---- from OAI.Analysis.TriangularHilbert.CubicApprox ----
namespace OAI

universe uα

section
namespace TriangularHilbert
open MeasureTheory Filter
open scoped Topology ENNReal NNReal
noncomputable section

lemma lintegral_enorm_cube {α : Type uα} [MeasurableSpace α] (f : α → ℂ) (μ : Measure α)
    (hf : AEStronglyMeasurable f μ) :
    (∫⁻ x, ‖f x‖ₑ^3 ∂μ) = eLpNorm f 3 μ ^ (3:ℕ) := by
  simpa only [ENNReal.rpow_ofNat,NNReal.coe_ofNat,ENNReal.coe_ofNat] using
    (eLpNorm_nnreal_pow_eq_lintegral (f := f) (μ := μ) (p := (3:ℝ≥0)) (by norm_num)).symm

lemma norm_cube_le_four_sub (u v : ℂ) : ‖u‖^3 ≤ 4*(‖v‖^3+‖u-v‖^3) := by
  have ht : ‖u‖ ≤ ‖v‖+‖u-v‖ := by
    calc
      ‖u‖ = ‖(u-v)+v‖ := by rw [sub_add_cancel]
      _ ≤ ‖u-v‖+‖v‖ := norm_add_le _ _
      _ = ‖v‖+‖u-v‖ := add_comm _ _
  have hp := pow_le_pow_left₀ (norm_nonneg u) ht 3
  have hn := mul_nonneg (sq_nonneg (‖v‖-‖u-v‖)) (add_nonneg (norm_nonneg v) (norm_nonneg (u-v)))
  nlinarith

lemma tendsto_of_enorm_cube {α : Type uα} {l : Filter α} {f : α → ℂ} {z : ℂ}
    (h : Tendsto (fun n => ‖f n-z‖ₑ^3) l (𝓝 0)) : Tendsto f l (𝓝 z) := by
  have he : Tendsto (fun n => ‖f n-z‖ₑ) l (𝓝 0) := by
    have ht := ((ENNReal.continuous_rpow_const (y := (1:ℝ)/3)).tendsto (0:ℝ≥0∞)).comp h
    have hp (x : ℝ≥0∞) : (x^(3:ℕ))^((1:ℝ)/3) = x := by
      rw [← ENNReal.rpow_natCast,← ENNReal.rpow_mul]
      norm_num
    simpa only [Function.comp_def,hp,ENNReal.zero_rpow_of_pos (by norm_num : 0 < (1:ℝ)/3)] using ht
  have hr := (ENNReal.continuousAt_toReal (by simp : (0:ℝ≥0∞) ≠ ⊤)).tendsto.comp he
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Function.comp_def,ENNReal.toReal_zero,enorm_eq_nnnorm,ENNReal.coe_toReal,coe_nnnorm] using hr

lemma exists_cubic_approximation (f : ℝ×ℝ → ℂ) (hf : MemLp f 3 volume) :
    ∃ g : ℕ → ℝ×ℝ → ℂ, (∀ n, Continuous (g n) ∧ HasCompactSupport (g n) ∧ MemLp (g n) 3 volume) ∧
      ∃ D : ℝ×ℝ → ℝ, Integrable D ∧ (∀ z, 0 ≤ D z) ∧
        (∀ᵐ z : ℝ×ℝ, (∀ n, ‖g n z‖^3 ≤ D z) ∧ Tendsto (fun n => g n z) atTop (𝓝 (f z))) := by
  have hex (n : ℕ) : ∃ g : ℝ×ℝ → ℂ, HasCompactSupport g ∧
      eLpNorm (f-g) 3 volume ≤ (2⁻¹:ℝ≥0∞)^n ∧ Continuous g ∧ MemLp g 3 volume :=
    hf.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num) (by simp)
  choose g hgs hge hgc hgm using hex
  let S (z : ℝ×ℝ) : ℝ≥0∞ := ∑' n, ‖f z-g n z‖ₑ^3
  have hm (n : ℕ) : AEMeasurable (fun z => ‖f z-g n z‖ₑ^3) volume :=
    ((hf.aestronglyMeasurable.sub (hgc n).aestronglyMeasurable).enorm).pow_const 3
  have hS : AEMeasurable S volume := AEMeasurable.tsum hm
  have hSint : (∫⁻ z, S z) < ⊤ := by
    rw [show (∫⁻ z, S z) = ∑' n, ∫⁻ z, ‖f z-g n z‖ₑ^3 from lintegral_tsum hm]
    apply lt_of_le_of_lt (ENNReal.tsum_le_tsum (fun n => ?_))
      ((tsum_geometric_lt_top).mpr (show ((2⁻¹:ℝ≥0∞)^3) < 1 by
        apply pow_lt_one₀ zero_le _ (by norm_num)
        exact ENNReal.inv_lt_one.mpr (show (1:ℝ≥0∞) < 2 by norm_num)))
    rw [lintegral_enorm_cube (fun point => f point - g n point) _
      (hf.aestronglyMeasurable.sub (hgc n).aestronglyMeasurable)]
    exact (ENNReal.pow_le_pow_left (hge n)).trans_eq (by rw [← pow_mul,← pow_mul,Nat.mul_comm])
  have hSfinite : ∀ᵐ z, S z < ⊤ := ae_lt_top' hS hSint.ne
  let D (z : ℝ×ℝ) : ℝ := 4*(‖f z‖^3+(S z).toReal)
  refine ⟨g,fun n => ⟨hgc n,hgs n,hgm n⟩,D,?_,?_,?_⟩
  · exact ((hf.integrable_norm_pow (by norm_num : (3:ℕ) ≠ 0)).add
      (integrable_toReal_of_lintegral_ne_top hS hSint.ne)).const_mul 4
  · intro z; exact mul_nonneg (by norm_num) (add_nonneg (by positivity) ENNReal.toReal_nonneg)
  · filter_upwards [hSfinite] with z hz
    refine ⟨fun n => ?_,?_⟩
    · have he : ‖g n z-f z‖^3 ≤ (S z).toReal := by
        have hh := ENNReal.toReal_mono hz.ne
          (ENNReal.le_tsum (f := fun index => ‖f z-g index z‖ₑ^3) n : ‖f z-g n z‖ₑ^3 ≤ S z)
        simpa only [ENNReal.toReal_pow,enorm_eq_nnnorm,ENNReal.coe_toReal,coe_nnnorm,norm_sub_rev] using hh
      exact (norm_cube_le_four_sub (g n z) (f z)).trans (by dsimp [D]; linarith)
    · apply tendsto_of_enorm_cube
      simpa only [enorm_sub_rev] using ENNReal.tendsto_atTop_zero_of_tsum_ne_top hz.ne
end
end TriangularHilbert
end

end OAI

-- ---- platform node ----
open OAI OAI.TriangularHilbert
open MeasureTheory Filter
open scoped Topology ENNReal NNReal


theorem solution : type_of% @_root_.OAI.TriangularHilbert.exists_cubic_approximation := @_root_.OAI.TriangularHilbert.exists_cubic_approximation
