-- Prove2me | Theorems.hex_41.hex_55.Thm_Formalism_MainNotions_Pf14_src_le_tgt
-- name    : Formalism.MainNotions.Pf14.src_le_tgt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:35:34.104162+00:00
-- url     : https://prove2.me/theorems/41557968-dac9-55de-a6df-a499dd72868f
-- title:
--   Pf14: src le tgt
-- statement:
--   The Pf14 construction uses the src le tgt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/EdgePlane.lean#L70-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/EdgePlane.lean#L70-L77

import Definitions.hex_b5.hex_83.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_ManyEdges
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Definitions.hex_80.hex_1b.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_EdgePlane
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
variable {W Qq : Type} [CommRing W] [Field Qq] [Algebra W Qq] {k : ℕ}

theorem Formalism.MainNotions.Pf14.src_le_tgt (p r : ℕ) (hp : (p : Qq) ≠ 0) (B : Matrix (Fin k) (Fin k) Qq) :
    colSpan W B ≤ colSpan W (B * dD Qq p r k) := by sorry
