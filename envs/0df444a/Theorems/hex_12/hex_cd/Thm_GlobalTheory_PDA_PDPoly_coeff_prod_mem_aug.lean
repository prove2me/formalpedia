-- Prove2me | Theorems.hex_12.hex_cd.Thm_GlobalTheory_PDA_PDPoly_coeff_prod_mem_aug
-- name    : GlobalTheory.PDA.PDPoly.coeff_prod_mem_aug
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:10:21.321961+00:00
-- url     : https://prove2.me/theorems/12cd9080-748b-5883-80a3-94fa53ee1812
-- title:
--   PDPoly: coeff prod mem aug
-- statement:
--   The PDPoly construction uses the coeff prod mem aug property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsPreDividedPowersAugmentationIdeal.lean#L233-L251
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsPreDividedPowersAugmentationIdeal.lean#L233-L251

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_5d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsPreDividedPowersAugmentationIdeal
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod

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
open DividedPowers
open GlobalTheory GlobalTheory.PDA
variable {B : Type} [CommRing B]
open PowerSeries Finset

theorem GlobalTheory.PDA.PDPoly.coeff_prod_mem_aug (Q : PDPoly B) (c : ℕ →₀ B) (n : ℕ) (hn : n ≠ 0) :
    coeff n (c.prod Q.expTerm) ∈ Q.aug := by sorry
