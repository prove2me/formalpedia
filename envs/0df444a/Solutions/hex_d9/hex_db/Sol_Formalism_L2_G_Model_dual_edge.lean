-- Prove2me | solution 1 for Formalism.L2.G.Model.dual_edge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T07:45:38.786747+00:00
-- url     : https://prove2.me/submissions/59e79a84-3d57-4b26-8252-55cfae310640

import Definitions.hex_e4.hex_c8.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_ElementaryDivisorBasis
import Definitions.hex_80.hex_1b.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_EdgePlane
import Definitions.hex_78.hex_e7.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TestSideEdge
import Theorems.hex_f4.hex_85.Thm_Formalism_L2_G_Model_latDual_latDual
import Theorems.hex_77.hex_35.Thm_Formalism_L2_G_Model_dual_edgeBasis
import Theorems.hex_68.hex_22.Thm_Formalism_L2_G_Model_edgeBasis
import Theorems.hex_9b.hex_a4.Thm_Formalism_L2_G_Model_pQ_ne
import Theorems.hex_9c.hex_9b.Thm_Formalism_L2_G_Model_pW_ne
import Theorems.hex_ca.hex_48.Thm_Formalism_L2_G_Model_edge_r_le
import Theorems.hex_50.hex_65.Thm_Formalism_MainNotions_Pf14_isEdge_of_basis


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
variable {p n' : ℕ} {W Qq O Kf : Type} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field Qq]
  [Algebra W Qq] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  {ι : Qq →+* Kf} {σ : Qq ≃+* Qq} {j : W →+* O} {w : O}
namespace Formalism.L2.G.Model
theorem _root_.solution (h : HidaSetting p n' W Qq O Kf ι σ j w) (m r : ℕ) (e : Edge W Qq (m + 1))
    (he : IsEdge p n' r e) : IsEdge p n' r e.dual ∧ e.dual.dual = e := by
  obtain ⟨g, hg⟩ := edgeBasis h m r e he
  have := h.frac_alt
  refine ⟨isEdge_of_basis p n' r (pW_ne h) h.res_card (edge_r_le h m r e he) e.dual _
    (dual_edgeBasis p r (pQ_ne h) e g hg), ?_⟩
  cases e with
  | mk src tgt =>
    show Edge.mk (latDual (latDual src)) (latDual (latDual tgt)) = Edge.mk src tgt
    rw [latDual_latDual src he.1, latDual_latDual tgt he.2.1]
end Formalism.L2.G.Model
