-- Prove2me | solution 1 for GlobalTheory.SourceOperatorLemmas.span_deriv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:36:57.127669+00:00
-- url     : https://prove2.me/submissions/86fc794d-8069-44de-9b3c-d5742596fb9d

import Mathlib
import Definitions.hex_71.hex_02.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChosenSeries
import Definitions.hex_ea.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowestKTypesJointShapeBlockUnitaryStatement
import Definitions.hex_52.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRealIntertwinerOfCompactGroupIntertwiner
import Definitions.hex_fa.hex_a2.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CompactExponentialSurjective
import Definitions.hex_d6.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GluingLawHoldsStatement
import Definitions.hex_c1.hex_88.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFockPolynomialIsoUnitaryPairStatement
import Definitions.hex_82.hex_07.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsContractionIsometricDiscreteSeriesFockStatement
import Definitions.hex_3e.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLocalFockIntertwinerRealPlaceOfCoverContraStatement
import Definitions.hex_c9.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsGlobalFockIntertwinerTensorRealPlacesStatement
import Definitions.hex_97.hex_48.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DiscreteSeriesPureInnerProductsTensorProductStatement
import Definitions.hex_d0.hex_55.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NotLocallyFiniteQuadraticMulAddDegreeNonraisingStatement
import Definitions.hex_b6.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockSourceGlActionEqQuadraticAddNonRaisingStatement
import Definitions.hex_b4.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockTargetGlActionEqQuadraticAddNonRaisingStatement
import Definitions.hex_8a.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EquivariantOfGeneratorOneParameterGroupStatement
import Definitions.hex_c1.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemMaximalCompactOfMapsFockVectorToFockStatement
import Definitions.hex_90.hex_85.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SubstitutionTotalDegreeLeStatement
import Definitions.hex_e0.hex_97.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompactActionPreservesPolynomialDegree
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_a4.hex_48.Thm_GlobalTheory_Grow_IsQuotIntL1_add
import Theorems.hex_ea.hex_2c.Thm_GlobalTheory_Grow_IsQuotIntL1_smul
import Theorems.hex_49.hex_5d.Thm_GlobalTheory_Grow_IsQuotIntL1_zero
import Theorems.hex_61.hex_dd.Thm_GlobalTheory_Grow_ModGrowthExp_add
import Theorems.hex_e3.hex_a4.Thm_GlobalTheory_Grow_ModGrowth_add
import Theorems.hex_0c.hex_49.Thm_GlobalTheory_Grow_RapidDec_add
import Theorems.hex_af.hex_f2.Thm_GlobalTheory_Grow_RapidDec_smul
import Theorems.hex_72.hex_cc.Thm_GlobalTheory_Grow_RapidDec_zero
import Theorems.hex_08.hex_2c.Thm_GlobalTheory_Size_RapidDecSm_add
import Theorems.hex_fa.hex_91.Thm_GlobalTheory_Size_RapidDecSm_smul
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open Matrix GlobalTheory.Chain GlobalTheory.Chain.RealIt GlobalTheory.IndefiniteRowSideFullHecke.RaisingLoweringOperators
open scoped TensorProduct InnerProductSpace
open GlobalTheory GlobalTheory.SourceOperatorLemmas
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.SourceOperatorLemmas
theorem _root_.solution {E Z : Type} [AddCommGroup E] [Module ℂ E] (e : Z → E →ₗ[ℂ] ℂ) (c : ℝ → E) (y : E)
    (h : ∀ z, HasDerivAt (fun t => e z (c t)) (e z y) 0) (l : E →ₗ[ℂ] ℂ)
    (hl : l ∈ Submodule.span ℂ (Set.range e)) : HasDerivAt (fun t => l (c t)) (l y) 0 := by
  induction hl using Submodule.span_induction with
  | mem l hl => obtain ⟨z, rfl⟩ := hl; exact h z
  | zero => exact hasDerivAt_const (0 : ℝ) (0 : ℂ)
  | add l l' _ _ h h' => exact h.fun_add h'
  | smul a l _ h => exact h.const_mul a
end GlobalTheory.SourceOperatorLemmas
