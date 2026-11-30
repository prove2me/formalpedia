-- Prove2me | solution 2 for OAI.TriangularHilbert.hardKernel_eq_indicator_ae
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-10-19T05:34:32.582877+00:00
-- url     : https://prove2.me/submissions/8e80d509-4d36-4115-9beb-3977f04fce82

-- Generated from openai/math@1581d4c lean/OAI/Analysis/TriangularHilbert/Coordinates.lean:L45-L65
-- (upload_full_project.md Phase 4): solution for node OAI.TriangularHilbert.hardKernel_eq_indicator_ae. The node keeps its source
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
import Definitions.hex_39.hex_86.Def_OAI_Analysis_TriangularHilbert_CyclicMaxMoment
import Definitions.hex_62.hex_db.Def_OAI_Analysis_TriangularHilbert_CyclicHomogeneity
import Definitions.hex_f0.hex_ea.Def_OAI_Analysis_TriangularHilbert_CyclicNorm
import Definitions.hex_7e.hex_40.Def_OAI_Analysis_TriangularHilbert_Coordinates

-- ---- from OAI.Analysis.TriangularHilbert.Coordinates ----
namespace OAI

section
namespace TriangularHilbert
open MeasureTheory MeasureTheory.Measure Heat
open scoped ENNReal
noncomputable section

lemma hardKernel_eq_indicator_ae {r R : ℝ} (hR : r ≤ R) :
    (fun t => hardKernel r R t) =ᵐ[volume]
      (annulus r R).indicator (fun t : ℝ => 1/t) := by
  have hne (x : ℝ) : ∀ᵐ t : ℝ, t ≠ x := by simp [ae_iff]
  filter_upwards [hne R,hne (-R)] with t ht1 ht2
  have ht : |t| ≠ R := by
    intro he
    rcases eq_or_eq_neg_of_abs_eq he with he|he
    · exact ht1 he
    · exact ht2 he
  classical
  by_cases h1 : r < |t|
  · by_cases h2 : |t| < R
    · simp only [hardKernel,h1,ite_true,not_lt.mpr h2.le,ite_false,sub_zero,
        Set.indicator_of_mem (show t ∈ annulus r R from ⟨h1,h2⟩)]
    · have h3 : R < |t| := lt_of_le_of_ne (le_of_not_gt h2) (Ne.symm ht)
      simp only [hardKernel,h1,h3,ite_true,sub_self,zero_div,
        Set.indicator_of_notMem (show t ∉ annulus r R from fun h => h2 h.2)]
  · have h2 : ¬ R < |t| := not_lt.mpr ((le_of_not_gt h1).trans hR)
    simp only [hardKernel,h1,h2,ite_false,sub_self,zero_div,
      Set.indicator_of_notMem (show t ∉ annulus r R from fun h => h1 h.1)]

end
end TriangularHilbert
end

end OAI

-- ---- platform node ----
open OAI OAI.TriangularHilbert
open MeasureTheory MeasureTheory.Measure Heat
open scoped ENNReal


theorem solution : type_of% @_root_.OAI.TriangularHilbert.hardKernel_eq_indicator_ae := @_root_.OAI.TriangularHilbert.hardKernel_eq_indicator_ae
