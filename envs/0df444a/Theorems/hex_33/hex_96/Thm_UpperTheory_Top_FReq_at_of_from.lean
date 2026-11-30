-- Prove2me | Theorems.hex_33.hex_96.Thm_UpperTheory_Top_FReq_at_of_from
-- name    : UpperTheory.Top.FReq.at_of_from
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:16:56.066455+00:00
-- url     : https://prove2.me/theorems/33961e87-457c-54cd-85dd-ba3783cf295e
-- title:
--   FReq: at of from
-- statement:
--   The FReq construction uses the at of from property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CharacterBoxes/Supply.lean#L25-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CharacterBoxes/Supply.lean#L25-L34

import Definitions.hex_17.hex_94.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_AuxiliaryPrimeMemAvoidedPrimes
import Definitions.hex_1c.hex_d5.Def_Development_AutomorphicArithmetic_CharacterBoxes_TwistForm
import Definitions.hex_41.hex_86.Def_Development_AutomorphicArithmetic_CharacterBoxes_Supply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.Top
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.HC GlobalTheory.EX
open UpperTheory.Top.FReq
variable (G : FReq)

theorem UpperTheory.Top.FReq.at_of_from {C : FC} {p : Pt C} {R : Ranks} {H : Host R} {a b : R.A → ℤ} {M : ℕ} {c : Fin M → Fin (R.k - 2) → Bool}
    {u0 : ℕ} (h : p.From H a b c u0) (hG : G p.L.sc R.toFrame H.toHostAx H.TT R.t) : G.At p.L := by sorry
