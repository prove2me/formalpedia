-- Prove2me | Theorems.hex_2b.hex_19.Thm_GlobalTheory_SignedHC_InCoset_lift
-- name    : GlobalTheory.SignedHC.InCoset.lift
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T07:38:46.582544+00:00
-- url     : https://prove2.me/theorems/2b19c41e-1068-4fee-a6c3-21a51c349072
-- title:
--   In Coset: lift
-- statement:
--   The In Coset construction uses the lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/StrictInterlaceIffDescEnum.lean#L391-L395
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/StrictInterlaceIffDescEnum.lean#L391-L395

import Mathlib
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_66.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StrictInterlaceIffDescEnum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Finset
open GlobalTheory GlobalTheory.SignedHC

theorem GlobalTheory.SignedHC.InCoset.lift {c : ℚ} {t : ℕ} {S : SPar} (h : InCoset (c + ((t : ℚ) + 1) / 2) (entries S)) (o : Orientation) :
    InCoset (c + ((t : ℚ) + 1) / 2) (entries (lift o c t S)) := by sorry
