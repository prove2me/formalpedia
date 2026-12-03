-- Prove2me | solution 2 for Formalism.L2.G.Model.latDual_latDual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T05:30:40.684983+00:00
-- url     : https://prove2.me/submissions/1585a0cc-db4d-4a49-8e3b-5186a1d9f6f8

import Definitions.hex_e4.hex_c8.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_ElementaryDivisorBasis
import Definitions.hex_80.hex_1b.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_EdgePlane
import Definitions.hex_78.hex_e7.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TestSideEdge
import Theorems.hex_22.hex_4f.Thm_Formalism_L2_G_Model_latDual_colSpan
import Theorems.hex_24.hex_e6.Thm_Formalism_L2_G_Model_det_invT
import Theorems.hex_c8.hex_d7.Thm_Formalism_L2_G_Model_invT_invT

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.G.LatticeSystems Formalism.MainNotions.Pf14
variable {W Qq : Type} [CommRing W] [Field Qq] [Algebra W Qq] {k : ℕ}
namespace Formalism.L2.G.Model
theorem _root_.solution (L : Submodule W (Fin k → Qq)) (hL : IsLattice W L) : latDual (latDual L) = L := by
  obtain ⟨g, hg, rfl⟩ := hL
  rw [latDual_colSpan g hg, latDual_colSpan _ (det_invT g hg), invT_invT g hg]
end Formalism.L2.G.Model
