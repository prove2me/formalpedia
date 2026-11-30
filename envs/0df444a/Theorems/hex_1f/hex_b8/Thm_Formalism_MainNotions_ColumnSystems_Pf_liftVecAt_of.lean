-- Prove2me | Theorems.hex_1f.hex_b8.Thm_Formalism_MainNotions_ColumnSystems_Pf_liftVecAt_of
-- name    : Formalism.MainNotions.ColumnSystems.Pf.liftVecAt_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:07:01.690929+00:00
-- url     : https://prove2.me/theorems/1fb8ee25-b296-5443-8432-e0a8c2fcff4f
-- title:
--   Pf: lift Vec At of
-- statement:
--   The Pf construction uses the lift Vec At of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/PairLift.lean#L102-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/PairLift.lean#L102-L152

import Definitions.hex_a5.hex_ab.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FactorsOfPerturb
import Definitions.hex_e0.hex_fa.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_PairLift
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
open Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory

theorem Formalism.MainNotions.ColumnSystems.Pf.liftVecAt_of {C0 CYb Cde Ck CD Cb CE1 CE2 Cm Ct Cc H : ℝ}
    (hstd : ∀ X : Loc, D1num X → HIext C0 CYb Cde Ck CD Cb X → CBound Cc X → Std C0 Cde CE1 CE2 H X)
    (h : PairLiftAt C0 CYb Cde Ck CD Cb CE1 CE2 Cm Ct Cc) : LiftVecAt C0 CYb Cde Ck CD Cb CE1 CE2 Cm Ct Cc := by sorry
