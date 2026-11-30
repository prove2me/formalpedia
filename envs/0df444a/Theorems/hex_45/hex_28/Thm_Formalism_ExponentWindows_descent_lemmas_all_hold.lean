-- Prove2me | Theorems.hex_45.hex_28.Thm_Formalism_ExponentWindows_descent_lemmas_all_hold
-- name    : Formalism.ExponentWindows.descent_lemmas_all_hold
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:25:10.232135+00:00
-- url     : https://prove2.me/theorems/4528de91-53d7-50e6-b398-1f465c59286b
-- title:
--   Exponent Windows: descent lemmas all hold
-- statement:
--   The Exponent Windows construction uses the descent lemmas all hold property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DescentLemmasAllHold.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DescentLemmasAllHold.lean#L18-L19

import Mathlib
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_8c.hex_b0.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_AevalApplySubEvalOneMem
import Definitions.hex_53.hex_4d.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_DUConst
import Definitions.hex_b1.hex_dd.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LevelsModConstIffOfNoDown
import Definitions.hex_8c.hex_65.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_CutPlace
import Definitions.hex_6e.hex_e6.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LemmaC
import Definitions.hex_cb.hex_8b.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Rounding
import Definitions.hex_12.hex_97.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_AprimeCuts
import Definitions.hex_01.hex_e7.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_DescentEstimateDownUp
import Definitions.hex_3b.hex_31.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_UnivPart
import Definitions.hex_87.hex_fb.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Descent
import Definitions.hex_b6.hex_3f.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LinExtEqZeroOfMemExt
import Definitions.hex_1d.hex_37.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LevelsModConstIffOfDownDown
import Definitions.hex_8d.hex_43.Def_Formalism_DistinguishedUnitIdeals_DescentLemmasAllHold
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.ExponentWindows

theorem Formalism.ExponentWindows.descent_lemmas_all_hold : SatDist ∧ ConstDist ∧ CoprimeProd ∧ KillerShift ∧ InvConst ∧ DUConst ∧ MNone ∧ CutPlace ∧ LemmaCValR ∧ Rounding ∧ AprimeCuts ∧ MDU ∧ MD ∧ UnivPart ∧ Descent ∧ MUD ∧ MDD := by sorry
