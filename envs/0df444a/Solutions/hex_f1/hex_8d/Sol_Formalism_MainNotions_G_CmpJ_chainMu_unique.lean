-- Prove2me | solution 1 for Formalism.MainNotions.G.CmpJ.chainMu_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T00:30:50.393742+00:00
-- url     : https://prove2.me/submissions/19bc1bde-7ab8-4048-84ab-5bc132637ecb

import Definitions.hex_42.hex_23.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_SpanImageEq
import Definitions.hex_e8.hex_f0.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_SpanImageOfSurj
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_bd.hex_40.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_ComparisonZeroWeightBase
import Theorems.hex_39.hex_a9.Thm_Formalism_MainNotions_G_CmpJ_KLxMu_eq_KL
import Theorems.hex_25.hex_94.Thm_Formalism_MainNotions_G_CmpJ_chainMu_Kz
import Theorems.hex_f0.hex_61.Thm_Formalism_BasicNotions_MemberForms_KL_spec
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_09.hex_5b.Thm_Formalism_L2_G_Cmp_extK_unique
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
theorem _root_.solution (S : CmpUpMu c Tw u μ w h Lv) (Ch : Chain Lv) (j : ℕ) (hj : j < D.R.m)
    (hK : (Tw.fm u μ).KRat j)
    (hC : ∀ (x : ((Tw.fm u μ).lat j).V) (y : ((Tw.fm u μ).lat (j + 1)).V),
      (Tw.fm u μ).emb (j + 1) y = (D.chTw u μ).K j ((Tw.fm u μ).emb j x) → S.cmp (j + 1) y = Ch.Kz j (S.cmp j x))
    (F : Lv.Fm j) (hF : F ∈ spanK (S.cmp j)) : Ch.Kz j F = (chainMu S).Kz j F := by
  rw [chainMu_Kz S j hj]
  refine extK_unique _ _ _ _ _ (Ch.Kz j) (fun x => ?_) F hF
  rw [KLxMu_eq_KL j hK]
  exact (hC x _ ((Tw.fm u μ).KL_spec j hK x)).symm
end Formalism.MainNotions.G.CmpJ
