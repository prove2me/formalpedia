-- Prove2me | Theorems.hex_1c.hex_81.Thm_GlobalTheory_HeightCounting_TameGrp_prod_rootsBar_X_sub_one_pow
-- name    : GlobalTheory.HeightCounting.TameGrp.prod_rootsBar_X_sub_one_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:36:37.760564+00:00
-- url     : https://prove2.me/theorems/1c816b4d-a92a-5262-a822-edd5d899a7e9
-- title:
--   Tame Grp: prod roots Bar X sub one pow
-- statement:
--   The Tame Grp construction uses the prod roots Bar X sub one pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsTameGeneratorsGreenCuspidalLabelling.lean#L30-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsTameGeneratorsGreenCuspidalLabelling.lean#L30-L35

import Mathlib
import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_a9.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TypeIdempotentCoeffAcrossLayers
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_da.hex_d8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GreenCuspidalIff_7e75138a724f7143
import Definitions.hex_3e.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPlaceIsTeichmullerLiftFbarStatement
import Definitions.hex_e4.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCoupledTameInertiaGeneratorStatement
import Definitions.hex_a7.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseChangeNonempty
import Definitions.hex_70.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodTupleConditionOfIdempotentZero
import Definitions.hex_01.hex_9b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapSplit
import Definitions.hex_e3.hex_52.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CuspParamOfGreenParametrisationStatement
import Definitions.hex_c0.hex_87.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEquivariantLabelMapTwistCuspidalLabelStatement
import Definitions.hex_5f.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GreenSeriesIdempotentEqClassFunctionIdempotentStatement
import Definitions.hex_ec.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InertiaTwoPlacesOverSamePrimeTrivialMeetStatement
import Definitions.hex_15.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TameInertiaRepresentativeResidueStatement
import Definitions.hex_00.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MuZeroCharLocKCongruentRationalIntegerStatement
import Definitions.hex_52.hex_71.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTameGeneratorsGreenCuspidalLabelling
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
noncomputable section
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.TameGrp

theorem GlobalTheory.HeightCounting.TameGrp.prod_rootsBar_X_sub_one_pow {g : ℕ} [Fact g.Prime] (t : Formalism.CyclotomicNorms.Fbar g →* ℂ) (n : ℕ) :
    ((Formalism.CyclotomicNorms.rootsBar ((X - 1 : (ZMod g)[X]) ^ n)).map fun x => X - Polynomial.C (t x)).prod = (X - 1 : ℂ[X]) ^ n := by sorry
