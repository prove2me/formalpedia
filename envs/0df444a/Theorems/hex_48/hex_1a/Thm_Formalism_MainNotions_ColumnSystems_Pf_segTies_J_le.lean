-- Prove2me | Theorems.hex_48.hex_1a.Thm_Formalism_MainNotions_ColumnSystems_Pf_segTies_J_le
-- name    : Formalism.MainNotions.ColumnSystems.Pf.segTies_J_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:13:34.530145+00:00
-- url     : https://prove2.me/theorems/481aab96-4143-5a58-a547-b4f963127f62
-- title:
--   Pf: seg Ties J le
-- statement:
--   The Pf construction uses the seg Ties J le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/RankOnDigitsCast.lean#L12-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/RankOnDigitsCast.lean#L12-L19

import Definitions.hex_24.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountDefs
import Definitions.hex_d3.hex_57.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_RankOnDigitsCast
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

theorem Formalism.MainNotions.ColumnSystems.Pf.segTies_J_le {s r : ℕ} (p : ℕ) (S : SegData s) (b : SegBlock s r) (k : Fin (segTies p S b).q) :
    (segTies p S b).J k ≤ 2 * s + 1 := by sorry
