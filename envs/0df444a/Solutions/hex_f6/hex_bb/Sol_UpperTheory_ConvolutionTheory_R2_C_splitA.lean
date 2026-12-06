-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.R2.C.splitA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:31:03.671391+00:00
-- url     : https://prove2.me/submissions/28c243b1-4431-4715-86bd-b2a2ee895131

import Definitions.hex_53.hex_52.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_GaussianForms_NApply
import Definitions.hex_9e.hex_5a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_GaussianForms_SplitA
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_df.hex_fc.Thm_GlobalTheory_Doubling_IsRightSmooth_continuous
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_b5.hex_96.Thm_GlobalTheory_SplitWeil_HasConductor_continuous
import Theorems.hex_46.hex_10.Thm_GroundTheory_Global_addChar_map_finsetSum
import Theorems.hex_00.hex_3d.Thm_GroundTheory_Global_adelicChar_infiniteAdeleInl
import Theorems.hex_3d.hex_62.Thm_GroundTheory_Global_finiteAdelicChar_apply
import Theorems.hex_48.hex_6c.Thm_GroundTheory_Global_infiniteAdeleInl_add_finiteAdeleInr
import Theorems.hex_30.hex_2d.Thm_GroundTheory_Global_infiniteAdelicChar_apply_of_isReal
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Reformulated.AutPerF.Bst.map_id


section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Published GroundTheory.Global GroundTheory.Automorphic.GJMatrix
open UpperTheory.ConvolutionTheory.R2
open scoped Classical
open UpperTheory.ConvolutionTheory.R2.C
private theorem map_inf (F : Type) [Field F] [NumberField F] [IsTotallyReal F] :
    ∃ c : ENNReal, (infiniteAdeleMeasure F).map (hI F).symm =
      c • (volume : Measure (InfinitePlace F → ℝ)) := by
  have hH : ((infiniteAdeleMeasure F).map (hI F).symm).IsAddHaarMeasure :=
    (TR.infEq F).symm.toAddEquiv.isAddHaarMeasure_map (infiniteAdeleMeasure F)
      (hI F).symm.continuous (hI F).continuous
  have h := Measure.isAddLeftInvariant_eq_smul ((infiniteAdeleMeasure F).map (hI F).symm)
    (volume : Measure (InfinitePlace F → ℝ))
  obtain ⟨c, hν⟩ : ∃ c : NNReal, (infiniteAdeleMeasure F).map (hI F).symm =
      c • (volume : Measure (InfinitePlace F → ℝ)) := ⟨_, h⟩
  refine ⟨(c : ENNReal), hν.trans ?_⟩
  ext s _
  rw [Measure.smul_apply, Measure.smul_apply, ENNReal.smul_def]
private theorem psi_inf (F : Type) [Field F] [NumberField F] [IsTotallyReal F]
    (y : InfinitePlace F → ℝ) :
    adelicChar F (infiniteAdeleInl (TR.infEq F y)) = Real.fourierChar (-∑ w, y w) := by
  rw [adelicChar_infiniteAdeleInl, ← Finset.sum_neg_distrib, addChar_map_finsetSum]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [infiniteAdelicChar_apply_of_isReal (IsTotallyReal.isReal w)]
  have e2 : InfinitePlace.Completion.extensionEmbeddingOfIsReal (IsTotallyReal.isReal w)
      (TR.infEq F y w) = y w :=
    (InfinitePlace.Completion.ringEquivRealOfIsReal (IsTotallyReal.isReal w)).apply_symm_apply (y w)
  rw [e2]
end

set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Published GroundTheory.Global GroundTheory.Automorphic.GJMatrix
open UpperTheory.ConvolutionTheory.R2
open scoped Classical
open UpperTheory.ConvolutionTheory.R2.C
namespace UpperTheory.ConvolutionTheory.R2.C
theorem _root_.solution :
    ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F], (∃ (e : A F ≃ᵐ (InfinitePlace F → ℝ) × FiniteAdeleRing (𝓞 F) F) (c : ENNReal), (∀ x, e x = (TR.pInf F x, x.2)) ∧
      (adeleMeasure F).map e = c • (volume : Measure (InfinitePlace F → ℝ)).prod (finiteAdeleMeasure F)) ∧
    ∀ x : A F, ψ x = (∏ w, Complex.exp (-(2 * Real.pi * Complex.I) * ((TR.pInf F x w : ℝ) : ℂ))) * ((finiteAdelicChar F x.2 : Circle) : ℂ) := by
  intro F _ _ _
  refine ⟨?_, fun x => ?_⟩
  · obtain ⟨c, hc⟩ := map_inf F
    let e : A F ≃ᵐ (InfinitePlace F → ℝ) × FiniteAdeleRing (𝓞 F) F :=
      MeasurableEquiv.prodCongr (hI F).symm.toMeasurableEquiv (MeasurableEquiv.refl _)
    refine ⟨e, c, fun x => rfl, ?_⟩
    have h1 : ((infiniteAdeleMeasure F).map (hI F).symm).prod
        ((finiteAdeleMeasure F).map id) =
        ((infiniteAdeleMeasure F).prod (finiteAdeleMeasure F)).map (Prod.map (hI F).symm id) :=
      Measure.map_prod_map _ _ (hI F).symm.measurable measurable_id
    rw [Measure.map_id, hc, Measure.prod_smul_left] at h1
    exact h1.symm
  · have hx : x = infiniteAdeleInl (TR.infEq F (TR.pInf F x)) + finiteAdeleInr x.2 := by
      have h0 : TR.infEq F (TR.pInf F x) = x.1 := (TR.infEq F).apply_symm_apply x.1
      rw [h0]
      exact (infiniteAdeleInl_add_finiteAdeleInr x).symm
    have h1 : ψ x = ((Real.fourierChar (-∑ w, TR.pInf F x w) : Circle) : ℂ) *
        ((finiteAdelicChar F x.2 : Circle) : ℂ) := by
      rw [ψ]
      conv_lhs => rw [hx]
      rw [AddChar.map_add_eq_mul, Circle.coe_mul, psi_inf, finiteAdelicChar_apply]
    rw [h1, Real.fourierChar_apply, ← Complex.exp_sum]
    congr 2
    push_cast
    rw [← Finset.mul_sum]
    ring_nf
end UpperTheory.ConvolutionTheory.R2.C
