-- Prove2me | Theorems.hex_32.hex_44.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_bijective
-- name    : GlobalTheory.AbLaw.ExtProd.secMulHom_bijective
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T09:43:27.305201+00:00
-- url     : https://prove2.me/theorems/32441dd5-d59d-5bd5-91cf-90c51d767c69
-- title:
--   Ext Prod: sec Mul Hom bijective
-- statement:
--   The Ext Prod construction uses the sec Mul Hom bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/ExistsSecOnRTensorEquiv.lean#L102-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/ExistsSecOnRTensorEquiv.lean#L102-L130

import Mathlib
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_57.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_ExistsAwayFracOfMemHomLoc
import Definitions.hex_df.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubeTotalComplexAcyclicOfSlicesInductionOnCard
import Definitions.hex_cf.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsLocalizedModuleResBasicOpenOfQcqs
import Definitions.hex_01.hex_72.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsSecOnRTensorEquiv
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry DirectSum TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbLaw
noncomputable section
open GlobalTheory GlobalTheory.AbLaw GlobalTheory.AbLaw.ExtProd
open GlobalTheory.LB GlobalTheory.AbLaw.SecOn
variable {X : Scheme.{0}} {M H : LB X} {V W : X.Opens}

theorem GlobalTheory.AbLaw.ExtProd.secMulHom_bijective (hM : M.IsLB) (hH : H.IsLB) (hV : IsAffineOpen V) :
    Function.Bijective (secMulHom M H V) := by sorry
