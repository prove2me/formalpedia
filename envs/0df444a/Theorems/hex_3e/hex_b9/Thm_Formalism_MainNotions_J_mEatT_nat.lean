-- Prove2me | Theorems.hex_3e.hex_b9.Thm_Formalism_MainNotions_J_mEatT_nat
-- name    : Formalism.MainNotions.J.mEatT_nat
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:09:24.786339+00:00
-- url     : https://prove2.me/theorems/3eb96502-22b0-5404-b4e4-f6124d747d4b
-- title:
--   J: m Eat T nat
-- statement:
--   The J construction uses the m Eat T nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/DIVfromGLi.lean#L10-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/DIVfromGLi.lean#L10-L27

import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_97.hex_a2.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.WeilJacquetShalikaLaw

theorem Formalism.MainNotions.J.mEatT_nat (D : D7) (u : D.what₂.Word) (w : D.what₂.places.Pl) : ∃ n : ℕ, (D.R.m : ℝ) * EatT D u w = n := by sorry
