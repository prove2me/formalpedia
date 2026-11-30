-- Prove2me | Theorems.hex_0e.hex_60.Thm_Formalism_MainNotions_Pf14_tgt_le_of_plane
-- name    : Formalism.MainNotions.Pf14.tgt_le_of_plane
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:58:30.634916+00:00
-- url     : https://prove2.me/theorems/0e60f29b-248e-5036-8c85-ad1a0a52cbfb
-- title:
--   Pf14: tgt le of plane
-- statement:
--   The Pf14 construction uses the tgt le of plane property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/EdgePlane.lean#L351-L397
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/EdgePlane.lean#L351-L397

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
variable {p n' : ℕ} [Fact p.Prime] {W Qq : Type} [CommRing W] [Field Qq] [Algebra W Qq] {k : ℕ}

theorem Formalism.MainNotions.Pf14.tgt_le_of_plane (φ : WF p n' ≃+* W) (r : ℕ) (hpQ : (p : Qq) ≠ 0)
    (g g' : Matrix (Fin k) (Fin k) (WF p n')) (hg : IsGLW g) (hg' : IsGLW g')
    (h : Matrix (Fin k) (Fin k) Qq) (hpl : ratPlane p n' r g ≤ ratPlane p n' r g') :
    colSpan W (h * (Ng φ g).map (algebraMap W Qq) * dD Qq p r k) ≤
      colSpan W (h * (Ng φ g').map (algebraMap W Qq) * dD Qq p r k) := by sorry
