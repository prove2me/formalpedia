-- Prove2me | Theorems.hex_2b.hex_bd.Thm_Formalism_MainNotions_ColumnSystems_Pf_dich_U
-- name    : Formalism.MainNotions.ColumnSystems.Pf.dich_U
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:05:06.936671+00:00
-- url     : https://prove2.me/theorems/2bbdac35-43a4-5fd5-8f9a-8a43e2494eaa
-- title:
--   Pf: dich U
-- statement:
--   The Pf construction uses the dich U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CoarseDegreeAlternative.lean#L81-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CoarseDegreeAlternative.lean#L81-L105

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

theorem Formalism.MainNotions.ColumnSystems.Pf.dich_U {a b' de ε be E0 Qj P pd g A A0 k : ℝ} (hb : 0 < b') (hP : 0 < P) (hpd : 0 < pd)
    (hQj : P * pd = Qj) (hε : 0 ≤ ε) (hde : 40 * ε ≤ de) (hde6 : de < 1 / 6)
    (hbe : be ≤ de / 2 - 18 * ε) (hE0 : 0 ≤ E0) (hg : b' * (1 - be) ≤ g) (hkP : k * P ≤ ε * b')
    (hA : g - k * P < A * P) (hA0 : A0 ≤ (a - E0) / Qj) (hU : a / b' * (1 + 2 * de) < pd) :
    A0 < A * (1 - de) := by sorry
