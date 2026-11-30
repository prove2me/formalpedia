-- Prove2me | Theorems.hex_3a.hex_7b.Thm_Formalism_MainNotions_WeilJacquetShalikaLaw_Proof_stmtEF_proved
-- name    : Formalism.MainNotions.WeilJacquetShalikaLaw.Proof.stmtEF_proved
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T18:19:31.764352+00:00
-- url     : https://prove2.me/theorems/3a7b5ea3-5a1d-5d62-8575-0cf4301f0a7f
-- title:
--   Proof: stmt EF proved
-- statement:
--   The Proof construction uses the stmt EF proved property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/AdmissibleIntegers.lean#L24-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/AdmissibleIntegers.lean#L24-L25

import Definitions.hex_ba.hex_39.Def_Formalism_SharpRestriction_GrowthBounds_AdmissibleIntegers_StatementsOfRemainingBound
import Definitions.hex_2b.hex_b3.Def_Formalism_SharpRestriction_GrowthBounds_AdmissibleIntegers_RemainingPrimesOfAdmitted
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_AdmissibleIntegers_FirstTermSizeBound
import Definitions.hex_f4.hex_91.Def_Formalism_SharpRestriction_GrowthBounds_AdmissibleIntegers
import Theorems.hex_73.hex_c5.Thm_Formalism_MainNotions_G_TopChoiceBounds_stmtEF_proved

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.G Formalism.MainNotions Formalism.MainNotions.WeilJacquetShalikaLaw
open Formalism Formalism.MainNotions Formalism.MainNotions.WeilJacquetShalikaLaw Formalism.MainNotions.WeilJacquetShalikaLaw.Proof

theorem Formalism.MainNotions.WeilJacquetShalikaLaw.Proof.stmtEF_proved {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) : FamilyClosedForm Fm := by sorry
