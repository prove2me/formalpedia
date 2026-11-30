-- Prove2me | Theorems.hex_27.hex_2f.Thm_GlobalTheory_LBLift_CocCorr_mul_eq_zero_of_mem
-- name    : GlobalTheory.LBLift.CocCorr.mul_eq_zero_of_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:09:46.224686+00:00
-- url     : https://prove2.me/theorems/272f1782-e0ec-5beb-b1a3-c926d335681c
-- title:
--   Coc Corr: mul eq zero of mem
-- statement:
--   The Coc Corr construction uses the mul eq zero of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCocycleCorrectionSquareZeroIdeal.lean#L17-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCocycleCorrectionSquareZeroIdeal.lean#L17-L22

import Definitions.hex_47.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsThickId
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_3e.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCocycleCorrectionSquareZeroIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.Obs GlobalTheory.LBLift
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LBLift
open GlobalTheory.LBLift.CocCorr
variable {R : Type} [CommRing R] {I : Ideal R}

theorem GlobalTheory.LBLift.CocCorr.mul_eq_zero_of_mem (hI : I ^ 2 = ⊥) {S : Type} [CommRing S] [Algebra R S] {x y : S}
    (hx : x ∈ I.map (algebraMap R S)) (hy : y ∈ I.map (algebraMap R S)) : x * y = 0 := by sorry
