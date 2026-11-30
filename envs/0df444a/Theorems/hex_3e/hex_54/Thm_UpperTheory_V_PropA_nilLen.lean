-- Prove2me | Theorems.hex_3e.hex_54.Thm_UpperTheory_V_PropA_nilLen
-- name    : UpperTheory.V.PropA.nilLen
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T00:21:26.724146+00:00
-- url     : https://prove2.me/theorems/3e54aa52-b51f-49e2-aab9-db209e2d8d07
-- title:
--   Prop A: nil Len
-- statement:
--   The Prop A construction uses the nil Len property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AdditiveValuationNorms/NilLen.lean#L29-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AdditiveValuationNorms/NilLen.lean#L29-L59

import Mathlib
import Definitions.hex_03.hex_d2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AdditiveValuationNorms_CokLenLeOfRangeLe
import Definitions.hex_6d.hex_c8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AdditiveValuationNorms_NilLen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.V UpperTheory.V.PropA

theorem UpperTheory.V.PropA.nilLen :
    ∀ (A M : Type) [CommRing A] [AddCommGroup M] [Module A M] (f : Module.End A M) (n : ℕ), IsNilpotent f →
      Module.length A M ≤ n → f ^ n = 0 := by sorry
