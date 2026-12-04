-- Prove2me | solution 1 for Formalism.L2.G.Cmp.cmpRec_rat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:15:51.310085+00:00
-- url     : https://prove2.me/submissions/a730efa5-2bd4-4197-8be8-e49a51912efe

import Definitions.hex_43.hex_de.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_LatticeComparisonCompatible
import Definitions.hex_80.hex_4f.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_MRatSpanOf
import Definitions.hex_e8.hex_f0.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_SpanImageOfSurj
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Cmp
open Formalism.MainNotions.G Formalism.BasicNotions Formalism.L2.Forms NumberField
variable {D : D7} {X : Formalism.L2.Herm.Herm0 D}
namespace Formalism.L2.G.Cmp
theorem _root_.solution (T : ∀ u : D.what₂.Word, Forms0 D u) (Gt : GatTies D) (I : CmpIn D X) (u : D.what₂.Word)
    (w : D.what₂.places.Pl) (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)) (x : ((D.fm u).lat 0).V) :
    RatFn (D.gat u w hg) (I.embW u w hg) (cmpRec T Gt I u w hg x) := by
  intro i L
  unfold cmpRec cmpC
  split_ifs
  · exact ⟨_, rfl⟩
  · exact ⟨0, map_zero _⟩
end Formalism.L2.G.Cmp
