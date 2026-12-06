-- Prove2me | Theorems.hex_06.hex_25.Thm_GlobalTheory_spMap_base_mem_basicOpen
-- name    : GlobalTheory.spMap_base_mem_basicOpen
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-05T19:12:37.969418+00:00
-- url     : https://prove2.me/theorems/0625aebc-ef74-58f8-aaa6-e137840fd2b5
-- title:
--   Global Theory: sp Map base mem basic Open
-- statement:
--   The Global Theory construction uses the sp Map base mem basic Open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniversallyClosedOpenContainingFibreContainsNear.lean#L14-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniversallyClosedOpenContainingFibreContainsNear.lean#L14-L18

import Mathlib
import Definitions.hex_b5.hex_76.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__KawamataViehweg_a8796e91b38fe205
import Definitions.hex_b8.hex_ba.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsLogCanonicalMultipleCanonical_ba147a4b1805030e
import Definitions.hex_e6.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAffineOpenPreimageOfIsPullback
import Definitions.hex_13.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEtCoord
import Definitions.hex_f6.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameDiv
import Definitions.hex_28.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniversallyClosedOpenContainingFibreContainsNear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CechPic GlobalTheory.QCoh GlobalTheory.LogPair
open scoped TensorProduct
open GlobalTheory

theorem GlobalTheory.spMap_base_mem_basicOpen {R T : Type} [CommRing R] [CommRing T] (χ : R →+* T) (a : R)
    (ha : IsUnit (χ a)) (t : Sp T) : (spMap χ).base t ∈ (PrimeSpectrum.basicOpen a : (Sp R).Opens) := by sorry
