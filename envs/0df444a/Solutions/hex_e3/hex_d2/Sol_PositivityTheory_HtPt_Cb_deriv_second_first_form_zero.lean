-- Prove2me | solution 1 for PositivityTheory.HtPt.Cb.deriv_second_first_form_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:39:26.646392+00:00
-- url     : https://prove2.me/submissions/05d6ca0b-e3c1-48ea-97bc-8cddb5309cce

import Definitions.hex_d2.hex_cf.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FirstPowerEqProdAt
import Definitions.hex_d0.hex_a6.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CoeffEvPowOne
import Definitions.hex_28.hex_38.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CbFrob
import Theorems.hex_0f.hex_41.Thm_PositivityTheory_HtPt_Cb_d3
import Theorems.hex_8b.hex_56.Thm_PositivityTheory_HtPt_Cb_dpt
import Theorems.hex_65.hex_7d.Thm_PositivityTheory_HtPt_Cb_scl_apply
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] PositivityTheory.HtPt.Cb.scl_apply



set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Cb
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open ReciprocityTheory.ChartRestriction.G.TB
variable {R : Type} [CommRing R] {d m n : ℕ}
variable {O : Type} [CommRing O]
variable [StarRing O] (B : FB R d O)
namespace PositivityTheory.HtPt.Cb
theorem _root_.solution {z : Pt R n d} (hz : Z z) (c : Fin d) : ev ![0, 0, z] (pderiv R ((1 : Fin 3), c) B.ph1) = 0 := by
  have hb : ZZ ![(0 : Pt R n d), z] := ZZ_cons Z_zero (ZZ_cons hz ZZ_nil)
  have e0 : pderiv R ((0 : Fin 2), c) (ev ![0, pt R d 0, pt R d 1] B.ph1) = 0 := by
    rw [B.cocycleLeft_zero_fst]
    exact Derivation.map_one_eq_zero _
  rw [d3 Z_zero (Z_pt 0) (Z_pt 1)] at e0
  simp [dpt] at e0
  have e1 := congrArg (ev ![(0 : Pt R n d), z]) e0
  rw [ev3 hb Z_zero (Z_pt 0) (Z_pt 1), ep_zero hb, ep_pt hb, ep_pt hb, evz hb] at e1
  simpa using e1
end PositivityTheory.HtPt.Cb
