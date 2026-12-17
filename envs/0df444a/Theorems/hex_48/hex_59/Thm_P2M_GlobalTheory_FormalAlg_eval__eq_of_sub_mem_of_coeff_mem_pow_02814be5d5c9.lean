-- Prove2me | Theorems.hex_48.hex_59.Thm_P2M_GlobalTheory_FormalAlg_eval__eq_of_sub_mem_of_coeff_mem_pow_02814be5d5c9
-- name    : P2M_GlobalTheory_FormalAlg_eval__eq_of_sub_mem_of_coeff_mem_pow_02814be5d5c9
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:23:26.479293+00:00
-- url     : https://prove2.me/theorems/48593135-b748-592c-96a6-e42afac71b51
-- title:
--   P2 M Global Theory Formal Alg eval  eq of sub mem of coeff mem pow 02814be5d5c9: P2 M Global Theory Formal Alg eval  eq of sub mem of coeff mem pow 02814be5d5c9
-- statement:
--   The P2 M Global Theory Formal Alg eval  eq of sub mem of coeff mem pow 02814be5d5c9 construction uses the P2 M Global Theory Formal Alg eval  eq of sub mem of coeff mem pow 02814be5d5c9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HomogeneousFormChartChangeCoeffIdealPow.lean#L14-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HomogeneousFormChartChangeCoeffIdealPow.lean#L14-L29

import Mathlib
import Definitions.hex_a7.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BaseIdealIdeal
import Definitions.hex_1e.hex_38.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ProjectiveNotIsUnit
import Definitions.hex_a6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProjectiveAlgebraisationFormalCompleteLoca
import Definitions.hex_ba.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThickeningTowerLiftedRatiosProjectiveRelationsStatement
import Definitions.hex_34.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThickeningTowerLiftedRatiosGenerateSurjectiveStatement
import Definitions.hex_bd.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomogeneousFormChartChangeCoeffIdealPow
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.FormalAlg GlobalTheory.Degen.FormalEmb
set_option autoImplicit false
open GlobalTheory GlobalTheory.FormalAlg

theorem P2M_GlobalTheory_FormalAlg_eval__eq_of_sub_mem_of_coeff_mem_pow_02814be5d5c9 {R B σ : Type} [CommRing R] [CommRing B] (φ : R →+* B)
    (I : Ideal R) (e : ℕ) (hbot : (I ^ (e + 1)).map φ = ⊥) (F : MvPolynomial σ R)
    (hF : ∀ m, MvPolynomial.coeff m F ∈ I ^ e) (a b : σ → B) (hab : ∀ l, a l - b l ∈ I.map φ) :
    MvPolynomial.eval₂ φ a F = MvPolynomial.eval₂ φ b F := by sorry

alias «GlobalTheory».«FormalAlg».«eval₂_eq_of_sub_mem_of_coeff_mem_pow» := P2M_GlobalTheory_FormalAlg_eval__eq_of_sub_mem_of_coeff_mem_pow_02814be5d5c9
