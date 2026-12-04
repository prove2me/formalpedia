-- Prove2me | solution 1 for GlobalTheory.DefFree.gam_last
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T15:29:48.534008+00:00
-- url     : https://prove2.me/submissions/23d4bdcd-58ab-4e03-a9f2-3132eb9c4f0d

import Mathlib
import Definitions.hex_99.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FactTypePrime
import Definitions.hex_be.hex_18.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryGroupAdelicClassesViaFiniteAdelicPartStatement
import Definitions.hex_25.hex_76.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RealPointActsLinearlyOnMultiplicityValuesPosDefStatement
import Definitions.hex_8f.hex_72.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCoefficientSpaceDualDiscreteSeriesModelPosStatement
import Definitions.hex_78.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsMultiplicityMapPrescribedValueDefiniteStatement
import Definitions.hex_3b.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FinrankEqCardMulAndTraceEqZeroOfFreeValuesStatement
import Definitions.hex_3e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqOneOfFiniteOrderUnipotentReductionLargePrimeStatement
import Definitions.hex_1d.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsOfFinOrderOfConjMemSelfDualLatticeStabilizerStatement
import Definitions.hex_a0.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsDefiniteSelfDualOfBaseFramePosDefStatement
import Definitions.hex_39.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FreeMonoidAlgebraOfCharacterVanishesOffOneStatement
import Definitions.hex_15.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CardMulFinrankSubgroupEigenspaceOfTraceVanishesStatement
import Definitions.hex_db.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsGenericSeriesSquarefreeLabelsStatement
import Definitions.hex_64.hex_70.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GoodProjectorCoeffEqProdAtTwoTypePrimesStatement
import Definitions.hex_1b.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelsReadOnProductPrimeFieldGLStatement
import Definitions.hex_91.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RangeLevelIdempotentProductAndCentralProductStatement
import Definitions.hex_6a.hex_86.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TypePrimeLargeAndOneModSixteenQDStatement
import Definitions.hex_43.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowsOfLevelOnObjects
import Definitions.hex_76.hex_49.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UpperLeftBlockEqSubmatrixOfRankEq
import Definitions.hex_c7.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GoodTupleProjectorIsProjCentral
import Definitions.hex_bc.hex_ee.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_GreenSeriesSt
import Definitions.hex_28.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FamPSizesRecord
import Definitions.hex_9d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteSmoothIrreducible
import Definitions.hex_da.hex_d8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GreenCuspidalIff_7e75138a724f7143
import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_ea.hex_2a.Def_Development_AutomorphicArithmetic_ExponentialBounds_BadShareWin
import Definitions.hex_7c.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsNilpotentSubOneOfFullBlockUnipotent
import Theorems.hex_94.hex_30.Thm_GlobalTheory_DefFree_eq_one_of_unipotent
import Theorems.hex_c1.hex_73.Thm_GlobalTheory_DefFree_rank_weight_component_eq
import Theorems.hex_26.hex_3f.Thm_GlobalTheory_DefFree_unimod_last
import Theorems.hex_d8.hex_8e.Thm_GlobalTheory_DefFree_unipAt_one
import Theorems.hex_38.hex_0c.Thm_Formalism_HC_Der_cm
import Theorems.hex_27.hex_1a.Thm_GlobalTheory_DefLift_AllPlus_gram
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Cx Formalism.IndefR.Links
open Formalism.IndefR.Datum (InfFam)
open GlobalTheory.DefLift GlobalTheory.IndefiniteRowSideFullHecke.DegreeClassification Polynomial
open scoped TensorProduct
open GlobalTheory GlobalTheory.DefFree
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks} {F : Face D A}
namespace GlobalTheory.DefFree
theorem _root_.solution (h : HidaSetting R F) (hbig : ∀ k, Module.finrank ℚ D.host.E * D.R.r + 1 < D.host.g k) {i : Fin D.R.m}
    (hi : (i : ℕ) + 1 = D.R.m) (c : Cls R i) : Gam c = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).2 fun u hu => ?_
  obtain ⟨k, PP, hc, hn⟩ := unipAt_one h
  have h2 : rTup (R.βW i) (R.datWp i R.triv) (conjIn D.sp.cm (Wc D i).gram (rep c : UA D.sp.cm (Wc D i).gram) u) = 1 := hu.2
  exact eq_one_of_unipotent (L := R.datWp i R.triv) (unimod_last h hi).1 (unimod_last h hi).2 (rank_weight_component_eq i).symm PP
    (D.host.g_prime k) hc (by rw [rank_weight_component_eq]; exact hbig k) u (rep c) hu.1 (by rw [h2]; exact hn)
end GlobalTheory.DefFree
