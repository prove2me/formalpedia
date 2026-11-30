-- Prove2me | Theorems.hex_11.hex_86.Thm_Formalism_MainNotions_Pf14_smul_dD
-- name    : Formalism.MainNotions.Pf14.smul_dD
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:35:30.665809+00:00
-- url     : https://prove2.me/theorems/11865640-fdaa-5459-af0f-37edbde04a9a
-- title:
--   Pf14: smul d D
-- statement:
--   The Pf14 construction uses the smul d D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/EdgePlane.lean#L60-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/EdgePlane.lean#L60-L68

import Definitions.hex_b5.hex_83.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_ManyEdges
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Definitions.hex_80.hex_1b.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_EdgePlane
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
variable {W Qq : Type} [CommRing W] [Field Qq] [Algebra W Qq] {k : ℕ}

theorem Formalism.MainNotions.Pf14.smul_dD (p r : ℕ) (hp : (p : Qq) ≠ 0) :
    (p : Qq) • dD Qq p r k =
      (Matrix.diagonal fun c : Fin k => if c.val < r then (1 : W) else (p : W)).map (algebraMap W Qq) := by sorry
