-- Prove2me | Theorems.hex_15.hex_6a.Thm_GlobalTheory_T_hasGlobalOneFormFrame_of_smooth_groupScheme
-- name    : GlobalTheory.T.hasGlobalOneFormFrame_of_smooth_groupScheme
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:36:56.880874+00:00
-- url     : https://prove2.me/theorems/156a6884-026f-548e-a12a-4396fbefbc60
-- title:
--   T: has Global One Form Frame of smooth group Scheme
-- statement:
--   The T construction uses the has Global One Form Frame of smooth group Scheme property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasGlobalOneFormFrameOfSmoothGroupSchemeStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasGlobalOneFormFrameOfSmoothGroupSchemeStatement.lean#L11-L12

import Mathlib
import Definitions.hex_22.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasGlobalOneFormFrameOfSmoothGroupScheme
import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AxesVanishingStructureSheafDegOne
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_59.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasGlobalOneFormFrameOfSmoothGroupSchemeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry KaehlerDifferential MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.AbCoh
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.hasGlobalOneFormFrame_of_smooth_groupScheme : ∀ (R : Type) [CommRing R] (A : Over (Sp R)) [GrpObj A], Smooth A.hom → HasFrame (OAff A.hom) := by sorry
