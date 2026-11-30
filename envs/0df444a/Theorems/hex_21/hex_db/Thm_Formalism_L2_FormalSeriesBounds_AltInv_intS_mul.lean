-- Prove2me | Theorems.hex_21.hex_db.Thm_Formalism_L2_FormalSeriesBounds_AltInv_intS_mul
-- name    : Formalism.L2.FormalSeriesBounds.AltInv.intS_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-25T00:19:17.3988+00:00
-- url     : https://prove2.me/theorems/21db9058-ab81-4539-82cf-bca9593b58be
-- title:
--   Alt Inv: int S mul
-- statement:
--   The Alt Inv construction uses the int S mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/AltInv.lean#L67-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/AltInv.lean#L67-L70

import Mathlib
import Definitions.hex_b2.hex_6c.Def_Formalism_LocalToGlobal_CharacterGerms_AltInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open MvPowerSeries
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.AltInv
variable {C : Type*} [Field C] (v : AddValuation C (WithTop ℝ))
variable {v}
variable {σ τ : Type*}

theorem Formalism.L2.FormalSeriesBounds.AltInv.intS_mul {f g : MvPowerSeries σ C} (hf : IntS v f) (hg : IntS v g) : IntS v (f * g) := by sorry
