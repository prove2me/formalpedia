-- Prove2me | Theorems.hex_19.hex_13.Thm_GlobalTheory_PDA_PDPoly_coeff_augExp_smul_e_mul_e
-- name    : GlobalTheory.PDA.PDPoly.coeff_augExp_smul_e_mul_e
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:10:18.906448+00:00
-- url     : https://prove2.me/theorems/1913ee27-d05b-5939-a1c2-e9c016198242
-- title:
--   PDPoly: coeff aug Exp smul e mul e
-- statement:
--   The PDPoly construction uses the coeff aug Exp smul e mul e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsPreDividedPowersAugmentationIdeal.lean#L253-L267
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsPreDividedPowersAugmentationIdeal.lean#L253-L267

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_5d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsPreDividedPowersAugmentationIdeal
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

theorem GlobalTheory.PDA.PDPoly.coeff_augExp_smul_e_mul_e (Q : PDPoly B) (b : B) (m : ℕ) {K : ℕ} (hK : K ≠ 0) (n : ℕ) :
    coeff n (Q.augExp ((b • Q.e m) * Q.e K)) = (b • Q.e m) ^ n * coeff n (Q.augExp (Q.e K)) := by sorry
