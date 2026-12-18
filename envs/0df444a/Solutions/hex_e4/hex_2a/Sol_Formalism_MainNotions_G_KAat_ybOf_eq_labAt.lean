-- Prove2me | solution 1 for Formalism.MainNotions.G.KAat.ybOf_eq_labAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T21:19:52.782372+00:00
-- url     : https://prove2.me/submissions/9d559cf6-8a72-4985-90b0-faa0a2c13693

import Definitions.hex_c6.hex_54.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_ExistsIsCGBases
import Definitions.hex_03.hex_db.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_InTwSt
import Definitions.hex_f5.hex_ef.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison
import Definitions.hex_ad.hex_e2.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_YbOfEqOfCls
import Definitions.hex_3a.hex_42.Def_Formalism_LocalToGlobal_GroupLattices_ClassLocalOfEq
import Definitions.hex_3c.hex_cc.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan
import Definitions.hex_75.hex_d8.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_ClsChartedLabAt
import Theorems.hex_fd.hex_c0.Thm_Formalism_L2_G_Cmp_Fib_cls_iff
import Theorems.hex_25.hex_ba.Thm_Formalism_L2_G_Model_BC_mem
import Theorems.hex_0c.hex_5b.Thm_Formalism_MainNotions_G_KAat_IsCG_mem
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
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.KAat
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix Formalism.MainNotions.G.CmpJ
  Formalism.MainNotions.G.CmpJ.PStabEq
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {c : LatCmp D} {Tw : TwForms D} {u : D.what₂.Word} {μ : D.what₂.Tup} {w : D.what₂.places.Pl}
  {h : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)} {Fl : Fills (D.gat u w h)} {Lv : Levels Fl}
variable {I : CmpJIn Tw u μ w h Lv}
variable {inQ : D.what₂.Tup → HeightOneSpectrum (𝓞 D.host.F) → Prop} (T : Formalism.L2.Herm.TwChTied D inQ)
  {st : ∀ j (hj : j + 1 ≤ D.R.m), StepIn (Tw.fm u μ) (j + 1) hj (gatJ Lv (j + 1))}
variable {T}
namespace Formalism.MainNotions.G.KAat
theorem _root_.solution (X : LabIn (inTw st)) (H : CmpJHyp c (inTw st)) (ch : ∀ j, Lv.comp j → T.Ch u μ j)
    (h1 : 1 ≤ D.R.m - 1) (a a' : Lv.comp (D.R.m - 1)) (L L' : (Fl.Pj (D.R.m - 1)).Tup)
    (hL : (Fl.Pj (D.R.m - 1)).IsLatTup L) (hL' : (Fl.Pj (D.R.m - 1)).IsLatTup L')
    (he : (labAt X H).cls (D.R.m - 1) a L = (labAt X H).cls (D.R.m - 1) a' L') : ybOf T ch h1 a = ybOf T ch h1 a' := by
  have := ((labAt X H).cls_iff (D.R.m - 1) (Nat.sub_le _ _) a a' L L' hL hL').1 he
  rw [this.1]
end Formalism.MainNotions.G.KAat
