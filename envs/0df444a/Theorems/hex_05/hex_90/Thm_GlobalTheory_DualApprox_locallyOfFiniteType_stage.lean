-- Prove2me | Theorems.hex_05.hex_90.Thm_GlobalTheory_DualApprox_locallyOfFiniteType_stage
-- name    : GlobalTheory.DualApprox.locallyOfFiniteType_stage
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T06:35:40.707656+00:00
-- url     : https://prove2.me/theorems/059067ce-6d3c-5aa3-9dd7-6a91575376f8
-- title:
--   Dual Approx: locally Of Finite Type stage
-- statement:
--   The Dual Approx construction uses the locally Of Finite Type stage property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteTypeAdditiveLineBundleFamilyAffine.lean#L64-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteTypeAdditiveLineBundleFamilyAffine.lean#L64-L69

import Mathlib
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_bf.hex_01.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_MorphismsSpreadOutToFgSubalgebra
import Definitions.hex_bc.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_NonemptyIsLimitBaseChange
import Definitions.hex_c6.hex_23.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsRefinementOfIsLimit
import Definitions.hex_b3.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteTypeAdditiveLineBundleFamilyAffine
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.DualApprox
variable (R : Type) [CommRing R]
variable {R}
variable (R) (C : Type) [CommRing C] [Algebra R C]
variable {R C}

theorem GlobalTheory.DualApprox.locallyOfFiniteType_stage (s : Finset C) : LocallyOfFiniteType (stage R C s).hom := by sorry
