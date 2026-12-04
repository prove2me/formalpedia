-- Prove2me | Theorems.hex_2d.hex_9b.Thm_PositivityTheory_ThKR_Sieg_sub_one_pow_eq_zero
-- name    : PositivityTheory.ThKR.Sieg.sub_one_pow_eq_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:16:48.856408+00:00
-- url     : https://prove2.me/theorems/2d9b257f-6676-5fcc-ac81-682e35a66b9f
-- title:
--   Sieg: sub one pow eq zero
-- statement:
--   The Sieg construction uses the sub one pow eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/SiegelGood.lean#L17-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/SiegelGood.lean#L17-L41

import Definitions.hex_4b.hex_37.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelMod
import Definitions.hex_27.hex_62.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelCore
import Definitions.hex_35.hex_e0.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelGood
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Topology Set Matrix
open Formalism.UG (cT cT_mul cT_one)
open PositivityTheory PositivityTheory.ThKR PositivityTheory.ThKR.Sieg
variable {R : Type} [CommRing R] {s : R →+* R} {n k : ℕ} {J : Matrix (Fin n) (Fin n) R} {X Y : Matrix (Fin n) (Fin k) R}

theorem PositivityTheory.ThKR.Sieg.sub_one_pow_eq_zero {B : Matrix (Fin k) (Fin k) R} (hB : B.BlockTriangular id) (hd : ∀ i, B i i = 1) :
    (B - 1) ^ k = 0 := by sorry
