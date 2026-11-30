-- Prove2me | solution 1 for PositivityTheory.HtPt.Cb.Lz_snd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:39:17.879128+00:00
-- url     : https://prove2.me/submissions/20e15df4-97c5-4d45-bbaa-aff30d47deb1

import Definitions.hex_28.hex_38.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CbFrob
import Definitions.hex_9e.hex_a8.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CbAlpha
import Theorems.hex_18.hex_63.Thm_PositivityTheory_HtPt_Cb_cc_pderiv
import Theorems.hex_81.hex_a5.Thm_PositivityTheory_HtPt_Cb_d2
import Theorems.hex_a6.hex_65.Thm_PositivityTheory_HtPt_Cb_dcomp_eq
import Theorems.hex_8b.hex_56.Thm_PositivityTheory_HtPt_Cb_dpt
import Theorems.hex_a2.hex_a1.Thm_PositivityTheory_HtPt_Cb_ev_at_zero
import Theorems.hex_ea.hex_65.Thm_PositivityTheory_HtPt_Cb_germComp1_zero_of_noConstantCoeff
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
variable {R : Type} [CommRing R] {d : ℕ}
namespace PositivityTheory.HtPt.Cb
theorem _root_.solution {ψ : Pt R 1 d} (hψ : Z ψ) (j : Fin d) (f : PS R 2 d) :
    Lz j (ev (n := 2) ![pt R d 0, comp1 ψ (pt R d 1)] f) = ∑ c, Lz c f * C (lin ψ 1 c j) := by
  have hb : ZZ (n := 1) ![pt R d 0, (0 : Pt R 1 d)] := ZZ_cons (Z_pt 0) (ZZ_cons Z_zero ZZ_nil)
  have h01 : ((0 : Fin 2) = 1) ↔ False := by decide
  simp only [Lz]
  rw [d2 (Z_pt 0) (Z_comp1 hψ (Z_pt 1))]
  simp only [dpt, dcomp_eq, Prod.mk.injEq, h01, false_and, if_false, mul_zero,
    Finset.sum_const_zero, zero_add, evsum hb, evm hb]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [ev2 hb (Z_pt 0) (Z_comp1 hψ (Z_pt 1)), ev1 hb (Z_pt 1), ep_comp1 ψ hb (Z_pt 1)]
  simp only [ep_pt hb, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, germComp1_zero_of_noConstantCoeff hψ,
    ev_at_zero, cc_pderiv, lin]
end PositivityTheory.HtPt.Cb
