-- Prove2me | Theorems.hex_43.hex_38.Thm_GlobalTheory_FlagPush_Gen_spMap_comp
-- name    : GlobalTheory.FlagPush.Gen.spMap_comp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T20:17:05.538088+00:00
-- url     : https://prove2.me/theorems/4338f2c3-e9b2-54fa-9685-916e272ff686
-- title:
--   Gen: sp Map comp
-- statement:
--   The Gen construction uses the sp Map comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGenericPairFlagsDifferingOneStep.lean#L22-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGenericPairFlagsDifferingOneStep.lean#L22-L25

import Mathlib
import Definitions.hex_73.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsDominantOfSection
import Definitions.hex_79.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsValuationSubringRatFuncXResidueZeroStatement
import Definitions.hex_ac.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLiftValuativeCriterionVarietiesStatement
import Definitions.hex_07.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShearedGenericFlagEqGenericFlagAtSpecialStatement
import Definitions.hex_fd.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagOfDominantPointAsTriangularMatrixStatement
import Definitions.hex_1a.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockMatrixElementaryShearPropertiesStatement
import Definitions.hex_e4.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FullFlagCommonClosedPointOfGeneric
import Definitions.hex_bc.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAlgHomFunctionFieldOfSpecializesGenericPoi
import Definitions.hex_91.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGenericPairFlagsDifferingOneStep
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ZH GlobalTheory.CechPic GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.FlagPush
open Classical
open GlobalTheory GlobalTheory.FlagPush GlobalTheory.FlagPush.Gen

theorem GlobalTheory.FlagPush.Gen.spMap_comp {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (g : A →+* B) (h : B →+* C) :
    spMap h ≫ spMap g = spMap (h.comp g) := by sorry
