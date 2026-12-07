-- Prove2me | Theorems.hex_33.hex_e7.Thm_GlobalTheory_RealLift_Main_i_expact
-- name    : GlobalTheory.RealLift.Main.i_expact
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:14:36.23108+00:00
-- url     : https://prove2.me/theorems/33e74307-1879-5237-ae2a-2e2d4acf4bda
-- title:
--   Main: i expact
-- statement:
--   The Main construction uses the i expact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaKernelReal.lean#L105-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaKernelReal.lean#L105-L105

import Mathlib
import Definitions.hex_a2.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MatchingOfParts
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_49.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockPolynomialsLocallyFiniteRationalWeights
import Definitions.hex_04.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplicityOneStatement
import Definitions.hex_bb.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormExistsStatement
import Definitions.hex_6b.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasFormNegOfPairBoundsStatement
import Definitions.hex_bf.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNontrivialLiftModuleStatement
import Definitions.hex_96.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsJointShapeGeneratedStatement
import Definitions.hex_b2.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHarmonicHighestWeightStatement
import Definitions.hex_5e.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CasimirLtAddRootStatement
import Definitions.hex_f3.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CasimirLtAddRootNegStatement
import Definitions.hex_83.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JointShapeForcedLambdaStatement
import Definitions.hex_3c.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonIrreducibleQuotientStatement
import Definitions.hex_c2.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorIrreducibleModules
import Definitions.hex_5f.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyFinitePiTensorSumOfFactorOperatorsStatement
import Definitions.hex_88.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeakExponentialActionOnFockVectorsStatement
import Definitions.hex_9e.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchActionReadingsCompatibleStatement
import Definitions.hex_fa.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchHeisenbergDerivativesExistStatement
import Definitions.hex_fa.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockToSchrodingerMapExistsOfArchHeisenbergDerivaStatement
import Definitions.hex_44.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzFockVacuumLineUniqueOfHeisenbergDerivatiStatement
import Definitions.hex_61.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockPolynomialSpaceEqFockImageOfArchLawsStatement
import Definitions.hex_8e.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneParamSubgroupGeneratorsExistStatement
import Definitions.hex_fb.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLieElementsGenerateOneParamLinesStatement
import Definitions.hex_a5.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaximalCompactOneParameterLinesOfLieLinesStatement
import Definitions.hex_a7.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieScalarStatement
import Definitions.hex_23.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieSecondOfPrintsStatement
import Definitions.hex_85.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieFirstOfLieSecondStatement
import Definitions.hex_88.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartanEigenOrthonormalFrameExistsStatement
import Definitions.hex_6f.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AtAlgebraMapSgnAdSubOneStatement
import Definitions.hex_0f.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKernelReal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Classical
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift
open GlobalTheory GlobalTheory.RealLift GlobalTheory.RealLift.Main
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.RealLift.Main.i_expact : ∀ (F : Type) [Field F] [NumberField F] (κ V : Type) [Fintype κ] [AddCommGroup V] [Module ℂ V] (Φ : V →ₗ[ℂ] GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.SInf F κ) (L : Module.End ℂ V) (om : Multiplicative ℝ →* Module.End ℂ ((κ → Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.AF F) → ℂ)), GlobalTheory.RealLift.LocFin L → (∀ t, ∀ l ∈ (GlobalTheory.WeilM.adeleClass F).adm κ, l ∘ₗ om t ∈ (GlobalTheory.WeilM.adeleClass F).adm κ) → (∀ T, GlobalTheory.RealLift.SD (fun t => om (Multiplicative.ofAdd t)) (Φ T) (Φ (L T))) → ∃ U : Module.End ℂ V, GlobalTheory.RealLift.IsExp L U ∧ ∀ T, GlobalTheory.RealLift.SA (om (Multiplicative.ofAdd 1)) (Φ T) (Φ (U T)) := by sorry
