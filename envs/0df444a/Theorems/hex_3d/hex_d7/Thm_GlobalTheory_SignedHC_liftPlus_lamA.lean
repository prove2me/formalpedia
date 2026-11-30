-- Prove2me | Theorems.hex_3d.hex_d7.Thm_GlobalTheory_SignedHC_liftPlus_lamA
-- name    : GlobalTheory.SignedHC.liftPlus_lamA
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:58:16.064591+00:00
-- url     : https://prove2.me/theorems/3dd71e00-9223-521b-9906-f4b7285554e7
-- title:
--   Signed HC: lift Plus lam A
-- statement:
--   The Signed HC construction uses the lift Plus lam A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/StrictInterlaceIffDescEnum.lean#L445-L459
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/StrictInterlaceIffDescEnum.lean#L445-L459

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

theorem GlobalTheory.SignedHC.liftPlus_lamA (t : ℕ) {al be ga de : List ℚ} (hp : ∀ e ∈ al ++ ga, 0 < e) (hn : ∀ e ∈ be ++ de, e < 0) :
    liftPlus 0 t (ofIx (lamA al be ga de)) = ofIx (lamA' t al be ga de) := by sorry
