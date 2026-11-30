-- Prove2me | Theorems.hex_21.hex_e1.Thm_Formalism_MainNotions_ColumnSystems_Pf_SegHyp_top_ord
-- name    : Formalism.MainNotions.ColumnSystems.Pf.SegHyp.top_ord
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:17:01.688276+00:00
-- url     : https://prove2.me/theorems/21e1e3dc-f1c3-5c8e-942d-075698a0c62e
-- title:
--   Seg Hyp: top ord
-- statement:
--   The Seg Hyp construction uses the top ord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/TopDegreeLeTwoB.lean#L210-L331
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/TopDegreeLeTwoB.lean#L210-L331

import Definitions.hex_5a.hex_29.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FamilyFourthBound
import Definitions.hex_4b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegmentStatementHolds
import Definitions.hex_8f.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ThresholdLowerBounds
import Definitions.hex_9b.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_TopDegreeLeTwoB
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
variable {s r : ℕ}
variable {p : ℕ} {S : SegData s} {b' de be aS Q : ℝ}

theorem Formalism.MainNotions.ColumnSystems.Pf.SegHyp.top_ord (H : SegHyp p S b' de be aS Q) {aTop : Fin s → ℕ} {b : SegBlock s r}
    (hK : Kept p r S aTop b) (i : Fin s) :
    (p : ℝ) ^ (S.G - S.d i) * (oEff S b i : ℝ) ≤
      min (S.bTop i : ℝ) (aS / (p : ℝ) ^ (S.d i)) + errTop p r S b' := by sorry
