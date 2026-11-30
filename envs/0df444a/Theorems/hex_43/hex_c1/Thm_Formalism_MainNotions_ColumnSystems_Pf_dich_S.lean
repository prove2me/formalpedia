-- Prove2me | Theorems.hex_43.hex_c1.Thm_Formalism_MainNotions_ColumnSystems_Pf_dich_S
-- name    : Formalism.MainNotions.ColumnSystems.Pf.dich_S
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:05:08.621814+00:00
-- url     : https://prove2.me/theorems/43c115e5-1ac1-565a-95f5-83edfb5d9243
-- title:
--   Pf: dich S
-- statement:
--   The Pf construction uses the dich S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CoarseDegreeAlternative.lean#L52-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CoarseDegreeAlternative.lean#L52-L79

import Definitions.hex_5a.hex_29.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FamilyFourthBound
import Definitions.hex_4b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegmentStatementHolds
import Definitions.hex_8f.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ThresholdLowerBounds
import Definitions.hex_f1.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CoarseDegreeAlternative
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
open Formalism.MainNotions.G

theorem Formalism.MainNotions.ColumnSystems.Pf.dich_S {a b' de ε be E0 Q Qj P pd g A A0 : ℝ} (ha : 0 < a) (hb : 0 < b') (hP : 0 < P) (hpd : 0 < pd)
    (hQj : P * pd = Qj) (hQ : Qj ≤ Q) (hε : 0 ≤ ε) (hde : 40 * ε ≤ de) (hde6 : de < 1 / 6)
    (hbe : be ≤ de / 2 - 18 * ε) (hbe0 : 0 ≤ be) (hN5 : E0 / a + Q / a ≤ ε) (hg : g ≤ b' * (1 + be))
    (hA : A * P ≤ g) (hA0 : (a - E0) / Qj - 1 < A0) (hS : pd < a / b' * (1 - 2 * de)) :
    A * (1 + de) < A0 := by sorry
