-- Prove2me | Theorems.hex_25.hex_6a.Thm_GlobalTheory_PDA_PDPoly_augExp_add
-- name    : GlobalTheory.PDA.PDPoly.augExp_add
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T14:05:19.350401+00:00
-- url     : https://prove2.me/theorems/256a71ed-8746-5fea-997c-b9d534e35fa5
-- title:
--   PDPoly: aug Exp add
-- statement:
--   The PDPoly construction uses the aug Exp add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsPreDividedPowersAugmentationIdeal.lean#L169-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsPreDividedPowersAugmentationIdeal.lean#L169-L170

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

theorem GlobalTheory.PDA.PDPoly.augExp_add (Q : PDPoly B) (p q : Q.P) : Q.augExp (p + q) = Q.augExp p * Q.augExp q := by sorry
