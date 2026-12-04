-- Prove2me | solution 1 for GlobalTheory.PZ.LTModel.commGroup_mul_eq_mul_mul_div
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T09:32:05.011538+00:00
-- url     : https://prove2.me/submissions/fcf41c8e-c9d2-4a14-a0ea-7088daa0dad6

import Mathlib
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LtSeries
import Definitions.hex_30.hex_31.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MemEurOfTeichmullerSeries
import Definitions.hex_ca.hex_be.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LubinTateSeriesEqOfCoeffOneEq
import Theorems.hex_1f.hex_1f.Thm_GlobalTheory_Cyc_Series_cyc_natCast
import Theorems.hex_ae.hex_9f.Thm_GlobalTheory_Cyc_Series_phi_act


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Filter Topology
open GlobalTheory GlobalTheory.PZ GlobalTheory.PZ.LTModel
namespace GlobalTheory.PZ.LTModel
theorem _root_.solution (O : Type) [CommRing O] [Algebra ℤ_[2] O] (c : ℤ_[2]) :
    PowerSeries.C 2 * GlobalTheory.Cyc.cyc 2 O c + GlobalTheory.Cyc.cyc 2 O c ^ 2 =
      PowerSeries.subst (PowerSeries.C 2 * PowerSeries.X + PowerSeries.X ^ 2 : PowerSeries O) (GlobalTheory.Cyc.cyc 2 O c) := by
  have h := GlobalTheory.Cyc.Series.phi_act 2 O c PowerSeries.X
  rw [GlobalTheory.Cyc.Series.phi_X, GlobalTheory.Cyc.Series.act_X, map_sub, map_pow, map_add, map_one, GlobalTheory.Cyc.Series.act_X] at h
  have e : (PowerSeries.C 2 * PowerSeries.X + PowerSeries.X ^ 2 : PowerSeries O) =
      GlobalTheory.Cyc.cyc 2 O ((2 : ℕ) : ℤ_[2]) := by
    rw [GlobalTheory.Cyc.Series.cyc_natCast, map_ofNat]; ring
  rw [e, map_ofNat, ← PowerSeries.coe_substAlgHom
    (PowerSeries.HasSubst.of_constantCoeff_zero' (GlobalTheory.Cyc.cyc_const 2 O _))]
  change _ = GlobalTheory.Cyc.phi 2 O _
  rw [h]; ring
end GlobalTheory.PZ.LTModel
