-- Prove2me | Theorems.hex_24.hex_f6.Thm_Formalism_MainNotions_Pf14_incl_apply
-- name    : Formalism.MainNotions.Pf14.incl_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:35:27.153042+00:00
-- url     : https://prove2.me/theorems/24f6391e-2280-56e0-98a1-76736e281dc2
-- title:
--   Pf14: incl apply
-- statement:
--   The Pf14 construction uses the incl apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/ColSpanMap.lean#L18-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/ColSpanMap.lean#L18-L18

import Definitions.hex_b5.hex_83.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_ManyEdges
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_6b.hex_cc.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_ColSpanMap
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Pf14
open Formalism.MainNotions.G
variable (W Qq : Type) [CommRing W] [IsDomain W] [Field Qq] [Algebra W Qq]
variable {W Qq}

theorem Formalism.MainNotions.Pf14.incl_apply {k : ℕ} (y : Fin k → W) (i : Fin k) : incl W Qq k y i = algebraMap W Qq (y i) := by sorry
