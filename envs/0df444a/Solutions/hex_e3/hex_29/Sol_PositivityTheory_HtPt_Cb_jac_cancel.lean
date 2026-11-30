-- Prove2me | solution 1 for PositivityTheory.HtPt.Cb.jac_cancel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T15:46:06.967677+00:00
-- url     : https://prove2.me/submissions/3140d4e3-8abb-4790-853c-a8082baa79a7

import Definitions.hex_d2.hex_cf.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FirstPowerEqProdAt
import Definitions.hex_d0.hex_a6.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CoeffEvPowOne
import Definitions.hex_28.hex_38.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CbFrob
import Theorems.hex_18.hex_63.Thm_PositivityTheory_HtPt_Cb_cc_pderiv
import Theorems.hex_b2.hex_5e.Thm_PositivityTheory_HtPt_Cb_ccev
import Theorems.hex_81.hex_a5.Thm_PositivityTheory_HtPt_Cb_d2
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
namespace PositivityTheory.HtPt.Cb
theorem _root_.solution (G : FGLaw R d) {x : Pt R n d} (hx : Z x) (v : Fin d → PS R n d)
    (h : ∀ j, ∑ c, v c * ev ![x, 0] (pderiv R ((1 : Fin 2), j) (G.F c)) = 0) (c : Fin d) : v c = 0 := by
  let M : Matrix (Fin d) (Fin d) (PS R n d) := fun c j => ev ![x, 0] (pderiv R ((1 : Fin 2), j) (G.F c))
  have hb : ZZ ![x, (0 : Pt R n d)] := ZZ_cons hx (ZZ_cons Z_zero ZZ_nil)
  have hb0 : ZZ (n := 1) ![(0 : Pt R 1 d), pt R d 0] := ZZ_cons Z_zero (ZZ_cons (Z_pt 0) ZZ_nil)
  have hcc : ∀ c j, constantCoeff (M c j) = if c = j then 1 else 0 := by
    intro c j
    show constantCoeff (ev ![x, 0] (pderiv R ((1 : Fin 2), j) (G.F c))) = _
    rw [ccev hb, cc_pderiv]
    have hu : constantCoeff (pderiv R ((0 : Fin 1), j) (ev ![(0 : Pt R 1 d), pt R d 0] (G.F c))) =
        constantCoeff (pderiv R ((0 : Fin 1), j) (pt R d 0 c)) := by
      rw [G.unit c]
      rfl
    rw [d2 Z_zero (Z_pt 0), dpt] at hu
    simp [dpt, ccev hb0, cc_pderiv] at hu
    rw [hu]
  have hdet : IsUnit M.det := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, RingHom.map_det]
    have h1 : (constantCoeff : PS R n d →+* R).mapMatrix M = 1 := by
      ext c j
      simp [hcc, Matrix.one_apply]
    rw [h1, Matrix.det_one]
    exact isUnit_one
  have hv : Matrix.vecMul v M = 0 := by
    funext j
    exact h j
  have hv' : v = Matrix.vecMul (Matrix.vecMul v M) M⁻¹ := by
    rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hdet, Matrix.vecMul_one]
  rw [hv', hv, Matrix.zero_vecMul]
  rfl
end PositivityTheory.HtPt.Cb
