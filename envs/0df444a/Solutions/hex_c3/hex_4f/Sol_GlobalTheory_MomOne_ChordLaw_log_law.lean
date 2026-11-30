-- Prove2me | solution 1 for GlobalTheory.MomOne.ChordLaw.log_law
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T17:29:26.777203+00:00
-- url     : https://prove2.me/submissions/54ba6e37-f4d3-4b43-b151-b98c52660a5a

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_39.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UwEllipticFlow
import Definitions.hex_33.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpTransportedTaylorSeriesInChartRingHomLaws
import Definitions.hex_22.hex_f3.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_NodalSeriesPeriods
import Definitions.hex_1a.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_NatCastMulCoeffOfPderivEq
import Definitions.hex_c2.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsFormalGroupAdd
import Theorems.hex_b4.hex_9a.Thm_GlobalTheory_MomOne_ChordLaw_log_deriv
import Theorems.hex_4b.hex_1a.Thm_GlobalTheory_FormalCalc_ext_of_pderiv_of_coeff
import Theorems.hex_0e.hex_46.Thm_GlobalTheory_FormalCalc_pderiv_powerSeries_subst


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.ChordLaw
open MvPowerSeries
variable {k : Type} [CommRing k] {σ τ : Type}
namespace GlobalTheory.MomOne.ChordLaw
theorem _root_.solution [IsAddTorsionFree k] {W : WeierstrassCurve k} {U V ℓ : PowerSeries k} {c : k}
    (hV : PowerSeries.constantCoeff V = 0)
    (hℓ : PowerSeries.constantCoeff ℓ = 0)
    (hUℓ : PowerSeries.subst ℓ U = PowerSeries.X (R := k))
    (he : eqn (W.map PowerSeries.C) U V = 0)
    (hd : PowerSeries.derivative k U = PowerSeries.C c * fu (W.map PowerSeries.C) U V)
    {F G : MvPowerSeries (Fin 2) k} {w : Fin 2 → MvPowerSeries (Fin 2) k}
    (hF : constantCoeff F = 0) (hG : constantCoeff G = 0) (hFG : eqn (up _ W) F G = 0)
    (hw : ∀ i, constantCoeff (w i) = 0 ∧ eqn (up _ W) (X i) (w i) = 0 ∧
        fu (up _ W) (X i) (w i) * pderiv k i F = fu (up _ W) F G) :
    PowerSeries.subst F ℓ = PowerSeries.subst (X 0 : MvPowerSeries (Fin 2) k) ℓ +
      PowerSeries.subst (X 1 : MvPowerSeries (Fin 2) k) ℓ := by
  have HX : ∀ i, PowerSeries.HasSubst (X i : MvPowerSeries (Fin 2) k) := fun i =>
    PowerSeries.HasSubst.of_constantCoeff_zero (constantCoeff_X i)
  refine GlobalTheory.FormalCalc.ext_of_pderiv_of_coeff (e := id) (fun i => ?_) (fun α hα => ?_)
  · have a1 := log_deriv hV hℓ hUℓ he hd hF hG hFG
    have a2 := log_deriv hV hℓ hUℓ he hd (constantCoeff_X i) (hw i).1 (hw i).2.1
    have a3 := (hw i).2.2
    have a4 : pderiv k i (PowerSeries.subst (X 0 : MvPowerSeries (Fin 2) k) ℓ +
      PowerSeries.subst (X 1 : MvPowerSeries (Fin 2) k) ℓ) =
        PowerSeries.subst (X i : MvPowerSeries (Fin 2) k) (PowerSeries.derivative k ℓ) := by
      rw [map_add, GlobalTheory.FormalCalc.pderiv_powerSeries_subst (HX 0),
        GlobalTheory.FormalCalc.pderiv_powerSeries_subst (HX 1)]
      fin_cases i <;> simp [pderiv_X_of_ne]
    rw [id, a4, GlobalTheory.FormalCalc.pderiv_powerSeries_subst (PowerSeries.HasSubst.of_constantCoeff_zero hF)]
    set p := PowerSeries.subst F (PowerSeries.derivative k ℓ)
    set r := PowerSeries.subst (X i : MvPowerSeries (Fin 2) k) (PowerSeries.derivative k ℓ)
    linear_combination r * a1 - p * pderiv k i F * a2 + p * r * C c * a3
  · have : α = 0 := Finsupp.ext hα
    subst this
    simp only [coeff_zero_eq_constantCoeff_apply, map_add]
    rw [PowerSeries.constantCoeff_subst_eq_zero hF _ hℓ,
      PowerSeries.constantCoeff_subst_eq_zero (constantCoeff_X 0) _ hℓ,
      PowerSeries.constantCoeff_subst_eq_zero (constantCoeff_X 1) _ hℓ, add_zero]
end GlobalTheory.MomOne.ChordLaw
