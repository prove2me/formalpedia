-- Prove2me | Theorems.hex_2c.hex_02.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_Val_v_pow_sub_one
-- name    : Formalism.MainNotions.N.Pv.LocalLengthBound.Val.v_pow_sub_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:07:36.607462+00:00
-- url     : https://prove2.me/theorems/2c028c88-9094-422a-9bf1-7866b1bb5c02
-- title:
--   Val: v pow sub one
-- statement:
--   The Val construction uses the v pow sub one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QuotientImageDivisibility/ZpowNeOneOfClose.lean#L96-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QuotientImageDivisibility/ZpowNeOneOfClose.lean#L96-L99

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
omit hp hv

theorem Formalism.MainNotions.N.Pv.LocalLengthBound.Val.v_pow_sub_one {ξ : LL} (h1 : (1 : WithTop ℚ) ≤ v (ξ - 1)) (m : ℕ) :
    v (ξ - 1) ≤ v (ξ ^ m - 1) := by sorry
