-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.K.ropAdj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T00:09:36.179972+00:00
-- url     : https://prove2.me/submissions/ace58c53-0110-4f0d-b447-18689814117e

import Definitions.hex_ff.hex_0b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_GalTwistEx
import Definitions.hex_ab.hex_36.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_RopAdj
import Theorems.hex_93.hex_55.Thm_GroundTheory_Automorphic_CuspidalProjection_ccToL1_ccStar
import Theorems.hex_10.hex_a4.Thm_GroundTheory_Automorphic_IsHilbertSchmidt_adjoint
import Theorems.hex_0f.hex_26.Thm_GroundTheory_Automorphic_IsTraceClass_adjoint
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_47.hex_91.Thm_GroundTheory_Automorphic_UnitaryRep_adjoint_integrated
import Theorems.hex_c8.hex_72.Thm_GroundTheory_Automorphic_isInvInvariant_of_isMulRightInvariant


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField GroundTheory.Automorphic GroundTheory.Automorphic.CuspidalSpectrum GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.CuspidalProjection PositivityTheory.Rg.Tf.Core UpperTheory.ConvolutionTheory.K
open scoped InnerProductSpace
namespace UpperTheory.ConvolutionTheory.K
theorem _root_.solution :
    ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (μ : Measure (G1 K n)) [μ.IsHaarMeasure] (f : CC K n),
      ContinuousLinearMap.adjoint (Rop μ f) = Rop μ (ccStar f) := by
  intro K _ _ n μ _ f
  have := isInvInvariant_of_isMulRightInvariant μ
  exact ((rightRegularRep (Gam K n) μ).adjoint_integrated μ (UnitaryRep.ccToL1 μ f)).trans
      (congrArg _ (ccToL1_ccStar μ f).symm)
end UpperTheory.ConvolutionTheory.K
