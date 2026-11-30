-- Prove2me | solution 1 for PositivityTheory.Xgp.sq_dens.K1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:08:07.738248+00:00
-- url     : https://prove2.me/submissions/a6d4e0e9-111f-423e-8db0-8a1ca0af8f9d

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_35.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_TsgPolyVolPolyCoeffEven
import Definitions.hex_5f.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreLocal
import Definitions.hex_39.hex_04.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_AgreementIffGuarded
import Definitions.hex_0f.hex_83.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_CovLog
import Definitions.hex_64.hex_df.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XSqDens
import Theorems.hex_fb.hex_57.Thm_P2M_PositivityTheory_Xgp_sq_dens_PH_refl__b7e7264023ba
import Theorems.hex_7e.hex_65.Thm_PositivityTheory_Xgp_sq_dens_PH_symm
import Theorems.hex_f8.hex_52.Thm_PositivityTheory_Xgp_sq_dens_PH_trans
import Theorems.hex_80.hex_0b.Thm_PositivityTheory_Xgp_sq_dens_PH_add
import Theorems.hex_d9.hex_29.Thm_PositivityTheory_Xgp_sq_dens_PH_smul
import Theorems.hex_f4.hex_18.Thm_PositivityTheory_Xgp_sq_dens_PH_sum
import Theorems.hex_b4.hex_0e.Thm_P2M_PositivityTheory_Xgp_sq_dens_PH_congr__115907b9dce7
import Theorems.hex_d4.hex_ae.Thm_PositivityTheory_Xgp_sq_dens_M0
import Theorems.hex_24.hex_8e.Thm_PositivityTheory_Xgp_sq_dens_M1
import Theorems.hex_60.hex_3c.Thm_PositivityTheory_Xgp_sq_dens_Y1
import Theorems.hex_8f.hex_40.Thm_PositivityTheory_Xgp_sq_dens_Ya0
import Theorems.hex_fd.hex_ca.Thm_PositivityTheory_Xgp_sq_dens_Ya1
import Theorems.hex_48.hex_8e.Thm_PositivityTheory_Xgp_sq_dens_sum_split
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.sq_dens
open scoped ComplexOrder ContDiff
variable {d : ℕ} {σ : Type} [Fintype σ] {SY : AnSys (d + 1) σ} {a₀ : σ} {ε : σ → ℤ} (Q : AnSq SY a₀ ε)
namespace PositivityTheory.Xgp.sq_dens
theorem _root_.solution (n : ℕ) {z : Fin (d + 2) → ℂ} (hz : Fin.tail (Fin.tail z) ∈ Q.U n) :
    PH z (fun z' => ∑ o, Q.pull1 (fun a => (ε a : ℝ)) o * (Q.SW.potH o).φ (Q.ΦW n z) (Q.ΦW n z'))
      (fun z' => xiPot (Q.G n (Fin.tail (Fin.tail z'))) (z' 1)) := by
  classical
  have hs := PH.sum (z := z) (f := fun a z' => (if a = a₀ then 0 else (ε a : ℝ)) * (Q.SW.potH (some a)).φ (Q.ΦW n z) (Q.ΦW n z'))
    (g := fun a z' => (if a = a₀ then 0 else (ε a : ℝ)) * (SY.potH a).φ (Q.ΦY n (lin Fin.succ z)) (Q.ΦY n (lin Fin.succ z')))
    Finset.univ fun a _ => by
      by_cases ha : a = a₀
      · simp only [ha, if_true, zero_mul]
        exact PH.refl' _
      · simp only [ha, if_false]
        exact ((M0 Q n a hz).trans ((Ya0 Q n a ha hz).trans (Ya1 Q n a ha hz).symm)).smul _
  refine (((M1 Q n hz).smul (ε a₀ : ℝ)).add hs |>.trans (Y1 Q n hz |>.congr' (fun w => ?_) (fun w => rfl))).congr'
    (fun w => ?_) (fun w => rfl)
  · exact sum_split (a₀ := a₀) (fun a => (ε a : ℝ)) (fun a => (SY.potH a).φ (Q.ΦY n (lin Fin.succ z)) (Q.ΦY n (lin Fin.succ w)))
  · rw [Fintype.sum_option]
    simp only [AnSq.pull1, Option.elim]
    try congr 1
    try (refine Finset.sum_congr rfl fun a _ => ?_; by_cases ha : a = a₀ <;> simp [ha])
end PositivityTheory.Xgp.sq_dens
