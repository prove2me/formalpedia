-- Prove2me | Theorems.hex_43.hex_8a.Thm_Formalism_L2_Pj_recPJ_thAll_ne_bot
-- name    : Formalism.L2.Pj.recPJ_thAll_ne_bot
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:45:15.989384+00:00
-- url     : https://prove2.me/theorems/438acc71-40c9-5fb8-9fd8-15e840a0ee31
-- title:
--   Pj: rec PJ th All ne bot
-- statement:
--   The Pj construction uses the rec PJ th All ne bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/RecPJThAllNeBot.lean#L80-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/RecPJThAllNeBot.lean#L80-L87

import Definitions.hex_9b.hex_db.Def_Formalism_LocalToGlobal_ProjectiveLattices_HasDataCondition
import Definitions.hex_cc.hex_42.Def_Formalism_LocalToGlobal_ProjectiveLattices_XcLat
import Definitions.hex_1b.hex_fe.Def_Formalism_LocalToGlobal_ProjectiveLattices_RecPJThAllNeBot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions
variable {D : D7}
variable (T : Top D)
variable {T} (h : LawsP T)

theorem Formalism.L2.Pj.recPJ_thAll_ne_bot (j : ℕ) (hj : InR D j) (hm' : j < D.R.m) (w : WeightFamilies.Wt D j) (hn : 0 < w.n)
    (hr : (T.Q.Dw j).p + (T.Q.Dw j).q ≤ w.n) (hD : DF (T.Q.Dw j) (wtA w) + 2 ≤ T.Q.l.M)
    (hl : LastPos (T.Q.Dw j) (wtA w)) (hP : ∃ P ∈ harmA (Dw := T.Q.Dw j) T.Q.c (wtA w) w.n, P ≠ 0) :
    (recPJ h j hj).thAll w ≠ ⊥ := by sorry
