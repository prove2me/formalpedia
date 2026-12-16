-- Prove2me | Theorems.hex_01.hex_67.Thm_GlobalTheory_TraitPlace_exists_valuationSubring_of_injective
-- name    : GlobalTheory.TraitPlace.exists_valuationSubring_of_injective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:55:23.177814+00:00
-- url     : https://prove2.me/theorems/0167df55-a32e-522c-8de5-a379b4b7c81f
-- title:
--   Trait Place: exists valuation Subring of injective
-- statement:
--   The Trait Place construction uses the exists valuation Subring of injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCompleteDvrLocalFiniteExtension.lean#L16-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCompleteDvrLocalFiniteExtension.lean#L16-L26

import Mathlib
import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_a2.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsCompleteDvrIntegralClosureFinite
import Definitions.hex_46.hex_14.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLevelGoodAtAllPrimesAndIdx
import Definitions.hex_bd.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteExtensionEmbedding
import Definitions.hex_90.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompleteDvrLocalFiniteExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
open GlobalTheory GlobalTheory.TraitPlace

theorem GlobalTheory.TraitPlace.exists_valuationSubring_of_injective {S K : Type} [CommRing S] [Field K] (f : S →+* K)
    (hf : Function.Injective f) (I : Ideal S) (hI : I ≠ ⊤) :
    ∃ B : ValuationSubring K, ∀ x ∈ I, f x ∈ B.nonunits := by sorry
