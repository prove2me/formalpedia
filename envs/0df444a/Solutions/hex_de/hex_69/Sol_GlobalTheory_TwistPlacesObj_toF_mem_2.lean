-- Prove2me | solution 2 for GlobalTheory.TwistPlacesObj.toF_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:26:32.737208+00:00
-- url     : https://prove2.me/submissions/e17f11af-62ae-4dda-aabe-c01def62f7fb

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_d4.hex_eb.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_DepthCond
import Definitions.hex_ec.hex_37.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_LocLenEqZero
import Definitions.hex_b0.hex_b6.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_LidxFinite
import Definitions.hex_2d.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HformSingleApply
import Definitions.hex_8a.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsTerFurther
import Definitions.hex_a5.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformScalar
import Definitions.hex_a0.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsTerExtra
import Definitions.hex_e4.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RationalZeroIffRationalSubspace
import Definitions.hex_45.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LMLatOfLIntegral
import Definitions.hex_26.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EOpEqAsAlgebraHom
import Definitions.hex_81.hex_bb.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_GoodLiftPhase
import Definitions.hex_b0.hex_04.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaTranslateRangeGap
import Definitions.hex_90.hex_ff.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TranslateRepresentations
import Definitions.hex_e4.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraicFormsBasisInjective
import Theorems.hex_6c.hex_ea.Thm_Formalism_L2_DIV_BlockDat_mem_goodPart_iff
import Theorems.hex_f7.hex_00.Thm_Formalism_L2_DIV_BlockDat_zE_mem
import Theorems.hex_07.hex_8b.Thm_Formalism_MainNotions_WeightFamilies_AdmFK_toF
import Theorems.hex_10.hex_fe.Thm_Formalism_MainNotions_WeightFamilies_MeanLogSupLowerBoundFamilyGivenPolynomial_toF


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Module NumberField IsDedekindDomain
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.TwistPlacesObj
open GlobalTheory.QPosCompare
open Formalism.DivisionValues Formalism.L2.DIV Formalism.IndefR.Cx
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 : Type}
  (B : BlockDat K G Pl0) (ℓ : Lvl K G)
  {E W : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [NormedAddCommGroup W]
  [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {σ : K →+* ℂ} {j : B.S.Forms →ₛₗ[σ] E} (θ : E →ₗ[ℂ] W)
  (ρ : G → W →ₗ[ℂ] W)
namespace GlobalTheory.TwistPlacesObj
theorem _root_.solution (Z : Submodule K B.S.Forms) (y : Fin (B.dZ ℓ Z) → K) : B.toF ℓ Z y ∈ Z :=
  (B.mem_goodPart_iff ℓ Z _).1 (B.zE_mem ℓ Z y)
end GlobalTheory.TwistPlacesObj
