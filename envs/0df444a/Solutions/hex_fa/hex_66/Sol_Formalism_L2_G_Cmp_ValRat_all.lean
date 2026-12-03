-- Prove2me | solution 1 for Formalism.L2.G.Cmp.ValRat.all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T05:28:50.927399+00:00
-- url     : https://prove2.me/submissions/7ed7b77a-ba50-4d43-b5ba-6f70a94d48e2

import Definitions.hex_69.hex_e5.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_OperatorsPreserveLattices
import Definitions.hex_d2.hex_71.Def_Formalism_LocalRingCardinality_DataLatDefs
import Definitions.hex_0f.hex_ae.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_YvRatOfValRat
import Theorems.hex_3f.hex_57.Thm_Formalism_L2_G_Cmp_span_M_zero
import Theorems.hex_1f.hex_d5.Thm_Formalism_L2_G_Cmp_cmp_mem_span
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Cmp
open Formalism.MainNotions.G Formalism.BasicNotions
variable {D : D7} (c : LatCmp D)
namespace Formalism.L2.G.Cmp
namespace ValRat
theorem _root_.solution (h : ValRat c) u (w : D.what₂.places.Pl) (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w))
    (x : ((D.fm u).lat 0).V) : RatFn (D.gat u w hg) (c.embW u w hg) (c.cmp u w hg x) := by
  intro i L
  by_cases hL : (D.gat u w hg).P.IsLatTup L
  · exact h u w hg x i L hL
  · refine ⟨0, ?_⟩
    rw [map_zero, span_M_zero (D.gat u w hg) _ (cmp_mem_span c u w hg x) i L hL]
end ValRat
end Formalism.L2.G.Cmp
