-- Prove2me | Theorems.hex_0f.hex_d2.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_Ser_smulS_sub
-- name    : Formalism.MainNotions.N.Pv.LocalLengthBound.Ser.smulS_sub
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T00:36:40.693021+00:00
-- url     : https://prove2.me/theorems/0fd25998-f852-4c79-8637-2c517e32f0dc
-- title:
--   Ser: smul S sub
-- statement:
--   The Ser construction uses the smul S sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QuotientImageDivisibility/SmulSAddLeft.lean#L66-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QuotientImageDivisibility/SmulSAddLeft.lean#L66-L73

import Mathlib
import Definitions.hex_81.hex_36.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_SmulSAddLeft
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound Formalism.MainNotions.N.Pv.LocalLengthBound.Ser
variable {LL : Type} [Field LL] {V : Type} [AddCommGroup V] [Module LL V]

theorem Formalism.MainNotions.N.Pv.LocalLengthBound.Ser.smulS_sub {m : ℤ} {f f' : ℤ → V} (hf : LB m f) (hf' : LB m f') (g : PowerSeries LL) :
    smulS g (f - f') = smulS g f - smulS g f' := by sorry
