-- Prove2me | Theorems.hex_47.hex_01.Thm_GlobalTheory_SqZeroAgree_eq_on_map
-- name    : GlobalTheory.SqZeroAgree.eq_on_map
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T22:37:07.919475+00:00
-- url     : https://prove2.me/theorems/470123ed-901b-521e-b437-81f4ab3c1eee
-- title:
--   Sq Zero Agree: eq on map
-- statement:
--   The Sq Zero Agree construction uses the eq on map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompEqOfSqZeroAgreePairs.lean#L80-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompEqOfSqZeroAgreePairs.lean#L80-L98

import Mathlib
import Definitions.hex_02.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotCompactOfMEqOne
import Definitions.hex_ba.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FormallyUnramifiedMulN
import Definitions.hex_d9.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompEqOfSqZeroAgreePairs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.SqZeroAgree
open GlobalTheory.MulUnramified
variable {C C₀ : Type} [CommRing C] [CommRing C₀] (π : C →+* C₀)

theorem GlobalTheory.SqZeroAgree.eq_on_map {B R : Type} [CommRing B] [CommRing R] (I : Ideal C) (hI : I ^ 2 = 0)
    (φB : C →+* B) (φR : C →+* R) (β β' : B →+* R) (hβ : β.comp φB = φR) (hβ' : β'.comp φB = φR)
    (hd : ∀ b, β b - β' b ∈ I.map φR) {x : B} (hx : x ∈ I.map φB) : β x = β' x := by sorry
