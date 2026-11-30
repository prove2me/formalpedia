-- Prove2me | Theorems.hex_00.hex_82.Thm_Formalism_L2_LocGap_Gal_norm_sub_toZModPow_val
-- name    : Formalism.L2.LocGap.Gal.norm_sub_toZModPow_val
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:14:18.495816+00:00
-- url     : https://prove2.me/theorems/0082724e-baa9-5dc8-8c9e-f2033ab5fc83
-- title:
--   Gal: norm sub to ZMod Pow val
-- statement:
--   The Gal construction uses the norm sub to ZMod Pow val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CyclotomicLocalNorms/NormSubToZModPowVal.lean#L34-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CyclotomicLocalNorms/NormSubToZModPowVal.lean#L34-L38

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_fa.hex_4c.Def_Formalism_LocalToGlobal_CyclotomicLocalNorms_NormSubToZModPowVal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.LocGap Formalism.L2.LocGap.Gal
open Formalism.BasicNotions Formalism.BasicNotions.Loc
variable (l : ℕ) [Fact l.Prime]
variable {l}

theorem Formalism.L2.LocGap.Gal.norm_sub_toZModPow_val (x : ℤ_[l]) (m : ℕ) :
    ‖x - (((x.toZModPow m).val : ℕ) : ℤ_[l])‖ ≤ (l : ℝ) ^ (-(m : ℤ)) := by sorry
