-- Prove2me | Theorems.hex_26.hex_72.Thm_GlobalTheory_SUCongRed_red_coe
-- name    : GlobalTheory.SUCongRed.red_coe
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T13:10:44.459799+00:00
-- url     : https://prove2.me/theorems/2672f935-b1c6-59b6-8657-0b3426e3e96a
-- title:
--   SUCong Red: red coe
-- statement:
--   The SUCong Red construction uses the red coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewTangentReduction.lean#L9-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewTangentReduction.lean#L9-L11

import Mathlib
import Definitions.hex_f8.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodRing
import Definitions.hex_e2.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewTangentReduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.SUCong
open GlobalTheory GlobalTheory.SUCongRed
variable {A : Type} [CommRing A] {n : Type} [Fintype n] [DecidableEq n]

theorem GlobalTheory.SUCongRed.red_coe (S : Subring A) (ϖ : A) (s : S) :
    red S ϖ (s : A) = Ideal.Quotient.mk (piIdeal S ϖ) s := by sorry
