-- Prove2me | Theorems.hex_2f.hex_56.Thm_Formalism_MainNotions_TwistedPlaces_export_bound_of_admissible
-- name    : Formalism.MainNotions.TwistedPlaces.export_bound_of_admissible
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T15:49:24.290686+00:00
-- url     : https://prove2.me/theorems/2f56565f-2701-5c43-86e8-30a36cb4a6f8
-- title:
--   Twisted Places: export bound of admissible
-- statement:
--   The Twisted Places construction uses the export bound of admissible property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExportBoundOfAdmissible.lean#L1023-L1053
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExportBoundOfAdmissible.lean#L1023-L1053

import Definitions.hex_cb.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_NEqRZeroMulXPow
import Definitions.hex_c0.hex_d0.Def_Development_AutomorphicArithmetic_CyclotomicBounds_SmallSum
import Definitions.hex_37.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExportBoundOfAdmissible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TwistedPlaces
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
variable {D : D7} (L : SizeData₂ D)

theorem Formalism.MainNotions.TwistedPlaces.export_bound_of_admissible (P : ParameterChoice' D L) {C : ℝ} (hL : Large L.sc.x L.sc.eps C) (hAdm : admitted L P C) :
    aux₃ L (2000 * (|C| + 1) ^ 3) := by sorry
