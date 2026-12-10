-- Prove2me | Theorems.hex_29.hex_83.Thm_Formalism_MainNotions_ColumnSystems_Pf_tcoreAt_of_seg
-- name    : Formalism.MainNotions.ColumnSystems.Pf.tcoreAt_of_seg
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T06:31:18.68002+00:00
-- url     : https://prove2.me/theorems/2983fa0d-2fac-51e7-831e-ccf13e4eb86d
-- title:
--   Pf: tcore At of seg
-- statement:
--   The Pf construction uses the tcore At of seg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/TCGlue.lean#L90-L228
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/TCGlue.lean#L90-L228

import Definitions.hex_9d.hex_99.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_TopWeightFalseZeroEqOne
import Definitions.hex_69.hex_be.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_TCGlue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial

theorem Formalism.MainNotions.ColumnSystems.Pf.tcoreAt_of_seg {C0 CYb Cde Ck CD Cb CE1 CE2 Cc : ℝ} (h : SegCoreAt C0 CYb Cde Ck CD Cb CE1 CE2 Cc) :
    TCoreAt C0 CYb Cde Ck CD Cb CE1 CE2 Cc := by sorry
