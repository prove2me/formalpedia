-- Prove2me | Theorems.hex_36.hex_5d.Thm_GlobalTheory_EX_DQ_tameList_eq
-- name    : GlobalTheory.EX.DQ.tameList_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:56:29.606272+00:00
-- url     : https://prove2.me/theorems/365d717f-d93e-5fdd-beef-f7f8280fb5a3
-- title:
--   DQ: tame List eq
-- statement:
--   The DQ construction uses the tame List eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/PageDutiesOfClassSeven.lean#L10-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/PageDutiesOfClassSeven.lean#L10-L12

import Mathlib
import Definitions.hex_97.hex_f7.Def_Formalism_SharpRestriction_PageFix
import Definitions.hex_e0.hex_dd.Def_Formalism_SharpRestriction_LevelLetterCocycles_AlignN
import Definitions.hex_30.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FamilyClassSevenDutiesAndStableLattices
import Definitions.hex_d5.hex_af.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PageDutiesOfClassSeven
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.EX GlobalTheory.EX.DQ
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.GlobalTheoryTheory GlobalTheory.EX

theorem GlobalTheory.EX.DQ.tameList_eq {g m : ℕ} (χ : Fin m → (ZMod g)ˣ) : DC.tameList χ = Formalism.MainNotions.tameList χ := by sorry
