-- Prove2me | Theorems.hex_3f.hex_39.Thm_Formalism_MainNotions_G_ChF_zpow_calc
-- name    : Formalism.MainNotions.G.ChF.zpow_calc
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T02:02:25.809198+00:00
-- url     : https://prove2.me/theorems/3f39c633-5191-59a7-ac9a-21dcfbfc5a6f
-- title:
--   Ch F: zpow calc
-- statement:
--   The Ch F construction uses the zpow calc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ChartRank/IntWOfPow.lean#L115-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ChartRank/IntWOfPow.lean#L115-L118

import Definitions.hex_1f.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypTwA
import Definitions.hex_b7.hex_51.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypVin
import Definitions.hex_df.hex_ff.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_IntWOfPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ChF
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.G.RelativeIndexFlags Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix Formalism.MainNotions.G.CmpJ
  Formalism.MainNotions.G.CmpJ.PValIntN
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.MainNotions.G.ChF.zpow_calc {K : Type} [Field K] (a b : K) (c : ℤ) (k : ℕ) :
    (a ^ (-c)) ^ k * ((b⁻¹) ^ (-c)) ^ k = ((b * a⁻¹) ^ k) ^ c := by sorry
