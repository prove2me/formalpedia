-- Prove2me | Theorems.hex_45.hex_0d.Thm_Formalism_MainNotions_ColumnSystems_Pf_prod_kLetters
-- name    : Formalism.MainNotions.ColumnSystems.Pf.prod_kLetters
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T12:25:16.572058+00:00
-- url     : https://prove2.me/theorems/450d0146-19ed-51ce-8a36-4214c7ec6a2d
-- title:
--   Pf: prod k Letters
-- statement:
--   The Pf construction uses the prod k Letters property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CountUp.lean#L223-L248
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CountUp.lean#L223-L248

import Definitions.hex_24.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountDefs
import Definitions.hex_29.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_LeAndHalfLeProdOneSubExpNegOfBounds
import Definitions.hex_ca.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountUp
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
open Formalism.MainNotions.G Function

theorem Formalism.MainNotions.ColumnSystems.Pf.prod_kLetters {s : ℕ} (r A0 : ℕ) (A C : Fin s → ℕ) :
    ∏ a, (sdXi (r + 1) ((kLetters A0 A C).deg a) : ℚ) = (sd r A0 : ℚ) * ∏ i, ((sd r (A i) : ℚ) * (sd r (C i) : ℚ)) := by sorry
