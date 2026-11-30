-- Prove2me | Theorems.hex_18.hex_97.Thm_Formalism_MainNotions_J_served_orbit_counts_agree
-- name    : Formalism.MainNotions.J.served_orbit_counts_agree
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:10:13.7815+00:00
-- url     : https://prove2.me/theorems/1897e3ca-537e-54d7-ae9a-d5c24d5e744c
-- title:
--   J: served orbit counts agree
-- statement:
--   The J construction uses the served orbit counts agree property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/GandSaa.lean#L103-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/GandSaa.lean#L103-L125

import Definitions.hex_33.hex_45.Def_Formalism_SharpRestriction_InertJacobiLevels_TiesView
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_9e.hex_67.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSaa
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab
variable {eps : ℝ} (Fm : FamP eps)

theorem Formalism.MainNotions.J.served_orbit_counts_agree (x : ℝ) (hx : Fm.x1 < x) : Formalism.MainNotions.LocalQuadraticParts.AmbientMetricLowerBound Fm x := by sorry
