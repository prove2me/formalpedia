-- Prove2me | Theorems.hex_33.hex_23.Thm_GlobalTheory_BigOn_typePrimes_gt_three_r
-- name    : GlobalTheory.BigOn.typePrimes_gt_three_r
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T06:36:30.334345+00:00
-- url     : https://prove2.me/theorems/3323faaf-cc4d-5f8c-9c2b-39c7fb075088
-- title:
--   Big On: type Primes gt three r
-- statement:
--   The Big On construction uses the type Primes gt three r property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThreeRLtGOfParams.lean#L41-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThreeRLtGOfParams.lean#L41-L44

import Mathlib
import Definitions.hex_f0.hex_a9.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_SingleIndexPlacesAreTwisted
import Definitions.hex_1e.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThreeRLtGOfParams
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.BigTop GlobalTheory.BigOn
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions
open GlobalTheory GlobalTheory.BigOn

theorem GlobalTheory.BigOn.typePrimes_gt_three_r :
    AtPts fun Fm x _ i _ => ∀ k : Fin 2, 3 * (Fm.D x i).R.r < (Fm.D x i).host.g k := by sorry
