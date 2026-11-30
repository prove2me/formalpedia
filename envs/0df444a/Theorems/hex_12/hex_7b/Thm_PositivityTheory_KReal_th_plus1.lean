-- Prove2me | Theorems.hex_12.hex_7b.Thm_PositivityTheory_KReal_th_plus1
-- name    : PositivityTheory.KReal.th_plus1
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T07:57:13.27196+00:00
-- url     : https://prove2.me/theorems/127b96eb-184f-5daa-b83f-1c4db4f3e59e
-- title:
--   KReal: th plus1
-- statement:
--   The KReal construction uses the th plus1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/GaussianSeminormBounds/RealSeminormFiltration/CoreSplit.lean#L92-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/GaussianSeminormBounds/RealSeminormFiltration/CoreSplit.lean#L92-L101

import Definitions.hex_25.hex_d8.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreHarm
import Definitions.hex_03.hex_db.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.ThetaSummability.Real ReciprocityTheory.ChartRestriction.G.ThK.Real FockH1Action MvPolynomial Matrix
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.KReal
variable {p q r s : ℕ}

theorem PositivityTheory.KReal.th_plus1 (c : ℂ) {Z : Mat p q} (hZ : IsPC Z) (g : Pol p q r s) :
    thMkC p q r s c (plusPart (fockAct1 p q r s Z) g) = - thMkC p q r s c (minusPart (fockAct1 p q r s Z) g) := by sorry
