-- Prove2me | Theorems.hex_00.hex_2a.Thm_Formalism_MainNotions_Pf14_mem_plane
-- name    : Formalism.MainNotions.Pf14.mem_plane
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:00:20.701651+00:00
-- url     : https://prove2.me/theorems/002ab5b8-9b2a-43c5-b9f3-73422d3bfe19
-- title:
--   Pf14: mem plane
-- statement:
--   The Pf14 construction uses the mem plane property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/EdgePlane.lean#L269-L295
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/EdgePlane.lean#L269-L295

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
variable {p n' : ℕ} [Fact p.Prime] {W Qq : Type} [CommRing W] [Field Qq] [Algebra W Qq] {k : ℕ}

theorem Formalism.MainNotions.Pf14.mem_plane (r : ℕ) (g : Matrix (Fin k) (Fin k) (WF p n')) (x : Fin k → GaloisField p n') :
    x ∈ ratPlane p n' r g ↔ ∃ a : Fin k → GaloisField p n',
      x = ∑ i, a i • (if i.val < r then (fun c => WittVector.constantCoeff (g⁻¹ i c)) else 0) := by sorry
