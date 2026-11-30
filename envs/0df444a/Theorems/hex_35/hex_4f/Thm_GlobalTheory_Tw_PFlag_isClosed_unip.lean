-- Prove2me | Theorems.hex_35.hex_4f.Thm_GlobalTheory_Tw_PFlag_isClosed_unip
-- name    : GlobalTheory.Tw.PFlag.isClosed_unip
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-25T12:42:03.125798+00:00
-- url     : https://prove2.me/theorems/354fa45b-445b-47cb-a69c-1cc1d1861ae7
-- title:
--   PFlag: is Closed unip
-- statement:
--   The PFlag construction uses the is Closed unip property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/IsHermitianOfMemRealScalars.lean#L255-L256
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/IsHermitianOfMemRealScalars.lean#L255-L256

import Mathlib
import Definitions.hex_af.hex_82.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MemCentIffTwConj
import Definitions.hex_e3.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsHermitianOfMemRealScalars
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open GlobalTheory GlobalTheory.Tw
open GlobalTheory.Tw.PFlag
variable {n : ℕ} (F : PFlag n ℂ)

theorem GlobalTheory.Tw.PFlag.isClosed_unip : IsClosed (F.unip : Set (GL (Fin n) ℂ)) := by sorry
