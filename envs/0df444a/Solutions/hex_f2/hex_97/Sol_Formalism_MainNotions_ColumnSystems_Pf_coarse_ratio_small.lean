-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.coarse_ratio_small
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:44:54.778501+00:00
-- url     : https://prove2.me/submissions/dc3d7cb1-9644-4958-93a9-be73f52782ac

import Definitions.hex_fe.hex_78.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_UpperCountOfTopRows
import Definitions.hex_f1.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CoarseDegreeAlternative
import Definitions.hex_9b.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_TopDegreeLeTwoB
import Definitions.hex_29.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_LeAndHalfLeProdOneSubExpNegOfBounds
import Definitions.hex_30.hex_12.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_AiAddMulLeA0
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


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
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution {Al Ai Pl Pi bl bi b' be k p : ℝ} (hAl : 0 ≤ Al) (hb : 0 < b') (_hbe0 : 0 ≤ be) (hbe : be ≤ 1 / 12)
    (hPi : 0 < Pi) (hp : 0 < p) (hP : p * Pi ≤ Pl) (h1 : Al * Pl ≤ bl) (h2 : bl ≤ b' * (1 + be))
    (h3 : bi - k * Pi < Ai * Pi) (h4 : b' * (1 - be) ≤ bi) : Al ≤ 2 * (Ai + k) / p := by
  rw [le_div_iff₀ hp]
  have e1 : Al * (p * Pi) ≤ Al * Pl := mul_le_mul_of_nonneg_left hP hAl
  have e2 : b' * be ≤ b' * (1 / 12) := mul_le_mul_of_nonneg_left hbe hb.le
  have e3 : Al * p * Pi ≤ 2 * (Ai + k) * Pi := by nlinarith
  exact le_of_mul_le_mul_right e3 hPi
end Formalism.MainNotions.ColumnSystems.Pf
