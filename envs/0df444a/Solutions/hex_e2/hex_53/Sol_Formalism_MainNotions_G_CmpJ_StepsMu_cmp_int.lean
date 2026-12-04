-- Prove2me | solution 1 for Formalism.MainNotions.G.CmpJ.StepsMu.cmp_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T01:29:28.177037+00:00
-- url     : https://prove2.me/submissions/1b30b6fa-9e52-4430-bb70-80336ad45b9d

import Definitions.hex_42.hex_23.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_SpanImageEq
import Definitions.hex_e8.hex_f0.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_SpanImageOfSurj
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_bd.hex_40.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_ComparisonZeroWeightBase
import Theorems.hex_5b.hex_7b.Thm_Formalism_MainNotions_G_CmpJ_cmpZeroMu_int
import Theorems.hex_0f.hex_c1.Thm_Formalism_MainNotions_G_CmpJ_StepsMu_intS
import Theorems.hex_68.hex_88.Thm_Formalism_G0_AllButLESmithP_up
import Theorems.hex_59.hex_86.Thm_Formalism_L2_Forms_FormsTied_up
import Theorems.hex_34.hex_28.Thm_Formalism_L2_G_Cmp_UpData_intS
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
open Formalism.MainNotions.G Formalism.BasicNotions NumberField
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CmpJ
open Formalism.L2.G.Cmp
variable {D : D7} (c : LatCmp D) (Tw : TwForms D) (u : D.what₂.Word) (μ : D.what₂.Tup) (w : D.what₂.places.Pl)
  (h : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)) {Fl : Fills (D.gat u w h)} (Lv : Levels Fl)
variable {c Tw u μ w h Lv}
namespace Formalism.MainNotions.G.CmpJ
namespace StepsMu
theorem _root_.solution (X : StepsMu c Tw u μ w h Lv) (hd : DescUp c u w h Lv) : ∀ j, j ≤ D.R.m →
    Submodule.span (D.gat u w h).O (X.up.cmp j '' (((Tw.fm u μ).lat j).L : Set ((Tw.fm u μ).lat j).V)) = Lv.Int j
  | 0, _ => cmpZeroMu_int c Tw u μ w h
  | j + 1, hj => X.intS hd j hj
end StepsMu
end Formalism.MainNotions.G.CmpJ
