-- Prove2me | Theorems.hex_07.hex_bf.Thm_Formalism_MainNotions_ColumnSystems_Pf_ratio_num
-- name    : Formalism.MainNotions.ColumnSystems.Pf.ratio_num
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:07:17.076344+00:00
-- url     : https://prove2.me/theorems/07bf8834-c8ec-5574-8544-3b000beff0ac
-- title:
--   Pf: ratio num
-- statement:
--   The Pf construction uses the ratio num property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/FirstCoefficientFacts.lean#L163-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/FirstCoefficientFacts.lean#L163-L181

import Definitions.hex_15.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_RankDefs
import Definitions.hex_07.hex_69.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_OtherStart
import Definitions.hex_f1.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CoarseDegreeAlternative
import Definitions.hex_3d.hex_43.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FirstCoefficientFacts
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

theorem Formalism.MainNotions.ColumnSystems.Pf.ratio_num {a x t δ Qj A0 E0 Q D : ℝ} (ha : 0 < a) (hδ : δ = D + E0 + Q) (hδ0 : 0 ≤ δ / a) (hx1 : a ≤ x)
    (hx2 : x ≤ a + D) (ht : 1 ≤ t) (hQj1 : 1 ≤ Qj) (hQ1 : 1 ≤ Q) (hfl : a - E0 < Qj * (A0 + 1)) :
    (1 + -(δ / a)) * (x + t) ≤ Qj * (A0 + t) := by sorry
