-- Prove2me | Theorems.hex_16.hex_60.Thm_Formalism_MainNotions_Inhab_tau_top_places_iff
-- name    : Formalism.MainNotions.Inhab.tau_top_places_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:07:51.755598+00:00
-- url     : https://prove2.me/theorems/16605bf7-0e5b-5254-b7d0-c1c4c44e43ea
-- title:
--   Inhab: tau top places iff
-- statement:
--   The Inhab construction uses the tau top places iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/TiesLat.lean#L42-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/TiesLat.lean#L42-L44

import Definitions.hex_0f.hex_76.Def_Formalism_SharpRestriction_InertJacobiLevels_TieTTwValsOfMem
import Definitions.hex_d8.hex_96.Def_Formalism_SharpRestriction_InertJacobiLevels_TiesLat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.FrobeniusOrbits

theorem Formalism.MainNotions.Inhab.tau_top_places_iff (D : D7) (t : G.HH D) : D.R.tau1 t ∈ D.host.topPlaces ↔ t ∈ D.host.TT := by sorry
