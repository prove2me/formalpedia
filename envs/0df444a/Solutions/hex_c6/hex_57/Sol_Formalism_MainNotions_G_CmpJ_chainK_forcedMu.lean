-- Prove2me | solution 1 for Formalism.MainNotions.G.CmpJ.chainK_forcedMu
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:20:41.787317+00:00
-- url     : https://prove2.me/submissions/d8dae622-e364-4adc-adeb-c6c8a9eeb352

import Definitions.hex_42.hex_23.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_SpanImageEq
import Definitions.hex_e8.hex_f0.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_SpanImageOfSurj
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_bd.hex_40.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_ComparisonZeroWeightBase
import Theorems.hex_f1.hex_8d.Thm_Formalism_MainNotions_G_CmpJ_chainMu_unique
import Theorems.hex_a4.hex_f2.Thm_Formalism_MainNotions_G_CmpJ_chainMu_chainK_mem
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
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
theorem _root_.solution (S : CmpUpMu c Tw u μ w h Lv) (Ch : Chain Lv)
    (hK : ∀ j, j < D.R.m → (Tw.fm u μ).KRat j)
    (hC : ∀ j, j < D.R.m → ∀ (x : ((Tw.fm u μ).lat j).V) (y : ((Tw.fm u μ).lat (j + 1)).V),
      (Tw.fm u μ).emb (j + 1) y = (D.chTw u μ).K j ((Tw.fm u μ).emb j x) → S.cmp (j + 1) y = Ch.Kz j (S.cmp j x))
    (j : ℕ) (hj : j ≤ D.R.m) (F : Lv.Fm 0) (hF : F ∈ spanK (S.cmp 0)) :
    Ch.chainK j F = (chainMu S).chainK j F := by
  induction j with
  | zero => rfl
  | succ j ih =>
    show Ch.Kz j (Ch.chainK j F) = (chainMu S).Kz j ((chainMu S).chainK j F)
    rw [ih (by omega)]
    exact chainMu_unique S Ch j (by omega) (hK j (by omega)) (hC j (by omega)) _
      (chainMu_chainK_mem S j (by omega) F hF)
end Formalism.MainNotions.G.CmpJ
