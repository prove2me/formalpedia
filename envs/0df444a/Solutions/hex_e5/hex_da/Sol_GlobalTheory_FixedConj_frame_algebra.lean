-- Prove2me | solution 1 for GlobalTheory.FixedConj.frame_algebra
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T03:59:01.962841+00:00
-- url     : https://prove2.me/submissions/4c92956f-8ef7-444e-abac-48a7c97bca3c

import Mathlib
import Definitions.hex_a0.hex_52.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SerFixOne
import Definitions.hex_c0.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ConcreteLevelAdelicSubset
import Definitions.hex_ef.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsReductionActionChosenPlaces
import Definitions.hex_66.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsReduction
import Definitions.hex_e7.hex_c6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RowDictPf
import Definitions.hex_1c.hex_97.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RedBasicsPf
import Definitions.hex_73.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GoodAtReductionConjugatedUnitaryElement
import Definitions.hex_22.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAddEquivOfCard
import Definitions.hex_f8.hex_96.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicLatticeSelfDualHermitian
import Definitions.hex_7f.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InstCMHostS
import Definitions.hex_0d.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WBEqPrimeComap
import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
import Definitions.hex_04.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommTensCastRSymmMap
import Definitions.hex_63.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SurjectiveReductionOntoFiniteLevelGroup
import Definitions.hex_ac.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RestrictedBlockUnipotentSymmetric
import Definitions.hex_50.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSplitPlaceEqFixedTypePrimePlace
import Definitions.hex_13.hex_73.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAdelesCmFieldEqZeroOfComponentsStatement
import Definitions.hex_e9.hex_10.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SplitPlaceProjectionEqZeroOfPlaceComponentEqZeroStatement
import Definitions.hex_21.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIntegralIdempotentSplitPlaceCmFiniteAdelesStatement
import Definitions.hex_42.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemMaximalCompactUnitaryOfSplitPlaceLiftStatement
import Definitions.hex_5a.hex_45.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryConjugatorOfSplitIdempotentsStatement
import Definitions.hex_ab.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CmFieldFiniteAdeleTensorEquivMemIntegralAdelesStatement
import Definitions.hex_40.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ResidueCmFieldFiniteAdeleTensorEquivEqNatCastStatement
import Definitions.hex_e4.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsRectangularConjInstanceMatrixStandardPsiStatement
import Definitions.hex_3a.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemMaximalCompactOfTrivialOffSplitPairStatement
import Definitions.hex_2e.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsDegreeOnePrimeFrameReducedMatricesStatement
import Definitions.hex_6d.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SplitPlaceBaseNeOfDistinctTypePrimesStatement
import Definitions.hex_7c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFixedPlaceConjugatorLiftsActByReductions
import Theorems.hex_38.hex_7d.Thm_GlobalTheory_FixedConj_castMatrix_mul_mul_castMatrix_apply
import Theorems.hex_fe.hex_3f.Thm_GlobalTheory_FixedConj_castMatrix_mul_castMatrix
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_fa.hex_20.Thm_PI_PolynomialProperness_GN_inv_mul
import Theorems.hex_3f.hex_90.Thm_PI_PolynomialProperness_GN_mul_inv
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.MainNotions.ArithmeticCylinders Formalism.L2.Theta Formalism.IndefR.Mult Formalism.IndefR.Links Formalism.IndefR.AutomorphicEvaluation Formalism.IndefR.principalLevelFrame Formalism.L2.DIV Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting MeasureTheory NumberField ReciprocityTheory.Aut Formalism.AUTREP GlobalTheory.Mem.SRe GlobalTheory.LabPin
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LabPin.instCM
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LabPin.instCM
noncomputable section
open GlobalTheory GlobalTheory.FixedConj
open ReciprocityTheory.Aut
namespace GlobalTheory.FixedConj
theorem _root_.solution {R : Type} [CommRing R] {m n : ℕ} (h : m = n) (U : Matrix (Fin m) (Fin n) R)
    (U' : Matrix (Fin n) (Fin m) R) (hUU : U * U' = 1) (hU'U : U' * U = 1) (β : GL (Fin m) R) :
    ∃ (Z P : Matrix (Fin m) (Fin n) R) (Z' P' : Matrix (Fin n) (Fin m) R), Z * Z' = 1 ∧ Z' * Z = 1 ∧ P * P' = 1 ∧
      P' * P = 1 ∧ Z = ((β⁻¹ : GL (Fin m) R) : Matrix (Fin m) (Fin m) R) * U ∧ Z' = U' * (β : Matrix (Fin m) (Fin m) R) ∧
      ∀ (X : Matrix (Fin n) (Fin n) R) (i j : Fin m), (P * X * P') i j = X (Fin.cast h i) (Fin.cast h j) := by
  refine ⟨_, Matrix.of fun (i : Fin m) (j : Fin n) => if (i : ℕ) = (j : ℕ) then (1 : R) else 0, _,
    Matrix.of fun (i : Fin n) (j : Fin m) => if (i : ℕ) = (j : ℕ) then (1 : R) else 0, ?_, ?_, castMatrix_mul_castMatrix h,
    castMatrix_mul_castMatrix h.symm, rfl, rfl, castMatrix_mul_mul_castMatrix_apply h⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc U, hUU, Matrix.one_mul, β.inv_mul]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (β : Matrix (Fin m) (Fin m) R), β.mul_inv, Matrix.one_mul, hU'U]
end GlobalTheory.FixedConj
