-- Prove2me | Theorems.hex_00.hex_ad.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_Val_zpow_ne_one_of_close
-- name    : Formalism.MainNotions.N.Pv.LocalLengthBound.Val.zpow_ne_one_of_close
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T00:35:52.714126+00:00
-- url     : https://prove2.me/theorems/00ad7a58-edac-4e36-b28c-b03c268031dd
-- title:
--   Val: zpow ne one of close
-- statement:
--   The Val construction uses the zpow ne one of close property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QuotientImageDivisibility/ZpowNeOneOfClose.lean#L177-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QuotientImageDivisibility/ZpowNeOneOfClose.lean#L177-L185

import Mathlib
import Definitions.hex_85.hex_92.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_ZpowNeOneOfClose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound Formalism.MainNotions.N.Pv.LocalLengthBound.Val
variable {LL : Type} [Field LL] (v : AddValuation LL (WithTop ℚ))
variable {p : ℕ} (hp : p.Prime) (hv : v (p : LL) = 1)
include hp hv

theorem Formalism.MainNotions.N.Pv.LocalLengthBound.Val.zpow_ne_one_of_close (hp3 : 3 ≤ p) (ξ : LL) (h1 : (1 : WithTop ℚ) ≤ v (ξ - 1))
    (hne : ξ ≠ 1) (k : ℤ) (hk : k ≠ 0) : ξ ^ k ≠ 1 := by sorry
