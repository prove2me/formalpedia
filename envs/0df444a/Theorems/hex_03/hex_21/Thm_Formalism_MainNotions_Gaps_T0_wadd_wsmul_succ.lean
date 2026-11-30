-- Prove2me | Theorems.hex_03.hex_21.Thm_Formalism_MainNotions_Gaps_T0_wadd_wsmul_succ
-- name    : Formalism.MainNotions.Gaps.T0.wadd_wsmul_succ
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:00:59.645123+00:00
-- url     : https://prove2.me/theorems/03216fcd-3d97-5b97-a518-382c63fb9221
-- title:
--   T0: wadd wsmul succ
-- statement:
--   The T0 construction uses the wadd wsmul succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/ThetaLeMsupOfSetC.lean#L24-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/ThetaLeMsupOfSetC.lean#L24-L26

import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_dd.hex_aa.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ThetaLeMsupOfSetC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.T0
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}

theorem Formalism.MainNotions.Gaps.T0.wadd_wsmul_succ (n : ℕ) (wL w : WeightFamilies.Wt D j) :
    wadd (wsmul n wL) (wadd wL w) = wadd (wsmul (n + 1) wL) w := by sorry
