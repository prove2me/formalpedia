-- Prove2me | solution 1 for GlobalTheory.CechKS.EpsDiff.epsFibreProductSnd_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T07:15:08.290129+00:00
-- url     : https://prove2.me/submissions/0619b186-462d-4400-8cb4-a1169d9d66e9

import Mathlib
import Definitions.hex_7e.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransl
import Definitions.hex_24.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsChartPtChartPt
import Definitions.hex_90.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAffineHomOfField
import Definitions.hex_a1.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstOrderDeformationPointsDifferEpsAllOpens
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective
import Theorems.hex_3a.hex_53.Thm_GlobalTheory_CechDR_Hyp1_mk_surjective
import Theorems.hex_80.hex_54.Thm_GlobalTheory_CechDR_Hyp2_mk_surjective
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_7f.hex_ff.Thm_GlobalTheory_FlagMod_ev_spMap
import Theorems.hex_27.hex_3e.Thm_GlobalTheory_FlagMod_le_preimage_comp
import Theorems.hex_75.hex_97.Thm_GlobalTheory_FrameCmp_ev_spMap
import Theorems.hex_0b.hex_fe.Thm_GlobalTheory_SS_WeakNeronEx_spMap_ev
import Theorems.hex_ee.hex_00.Thm_GlobalTheory_SS_WtRat_ev_spMap
import Theorems.hex_db.hex_bd.Thm_GlobalTheory_Toroidal_IsMonomial_tau
import Theorems.hex_31.hex_97.Thm_GlobalTheory_UnifDifferential_le_preimage_comp
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Vanishing GlobalTheory.CompHS
open GlobalTheory.FlagMod (ev frX frVec)
open GlobalTheory.FlagTan (psiSet HIx VIx TIx IsDef IsVert KSIso)
open ReciprocityTheory.ChartRestriction.G.PullbackSections (tv)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory.LogPole
open scoped Classical
open GlobalTheory.CechKS
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CechKS GlobalTheory.CechKS.EpsDiff
open GlobalTheory.FlagMod (ev_spMap spMap_ev tau tau_le le_preimage_comp le_preimage_map)
variable {B : Type} [CommRing B]
namespace GlobalTheory.CechKS.EpsDiff
theorem _root_.solution (ε : B) : Function.Surjective (p2 ε) := by
  intro w
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective w.fst
  exact ⟨⟨(b, w), hb⟩, rfl⟩
end GlobalTheory.CechKS.EpsDiff
