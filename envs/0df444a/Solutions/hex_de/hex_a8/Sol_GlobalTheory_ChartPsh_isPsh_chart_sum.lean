-- Prove2me | solution 1 for GlobalTheory.ChartPsh.isPsh_chart_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T18:00:25.10328+00:00
-- url     : https://prove2.me/submissions/c7cd22b8-f811-425b-aa07-d10674642b87

import Mathlib
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuasiPlurisubharmonic
import Definitions.hex_9e.hex_60.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshExt
import Definitions.hex_05.hex_53.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshMoll
import Definitions.hex_92.hex_cc.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshBasic
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_76.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartPotentialContinuousOn
import Theorems.hex_b5.hex_75.Thm_P2M_GlobalTheory_ChartPsh_sup__bool_40879d898f99
import Theorems.hex_9e.hex_09.Thm_GlobalTheory_ChartPsh_local_form
import Theorems.hex_3c.hex_26.Thm_GlobalTheory_HermFrame_opNorm_zero
import Theorems.hex_7b.hex_23.Thm_ReciprocityTheory_AnForm_A_isPsh_iff_isLeviPsh_thm
import Theorems.hex_85.hex_85.Thm_ReciprocityTheory_AnForm_A_isPsh_sup_thm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HermFrame.opNorm_zero



set_option autoImplicit false
open Filter Topology
open scoped ContDiff
open GlobalTheory GlobalTheory.ChartPsh
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.QuasiPlurisubharmonic
variable {D : ℕ} {Y : Type} [TopologicalSpace Y]
namespace GlobalTheory.ChartPsh
theorem _root_.solution : ∀ (D : ℕ) (Y : Type) [TopologicalSpace Y] (A : ReciprocityTheory.AnForm.M.FinHolAtlas D Y)
    (Θ : ReciprocityTheory.AnForm.M.LocPot Y) (u : Y → ℝ) (S : Set Y) (x : Y)
    (Φ : OpenPartialHomeomorph Y (Fin D → ℂ)), IsOpen S → ReciprocityTheory.AnForm.M.IsPotential A Θ →
    A.SmoothOn S u → GlobalTheory.IndefiniteRowSideFullHecke.QuasiPlurisubharmonic.SumNonnegOn A Θ u S → ReciprocityTheory.AnForm.M.IsCompatChart A Φ →
    IsOpen (Φ.target ∩ Φ.symm ⁻¹' (Θ.U x ∩ S)) ∧
    ContinuousOn (fun w => 2 * Θ.φ x (Φ.symm w) + u (Φ.symm w)) (Φ.target ∩ Φ.symm ⁻¹' (Θ.U x ∩ S)) ∧
    ReciprocityTheory.AnForm.A.IsPsh (Φ.target ∩ Φ.symm ⁻¹' (Θ.U x ∩ S)) (fun w => 2 * Θ.φ x (Φ.symm w) + u (Φ.symm w)) ∧
    ∀ κ : ℝ, ReciprocityTheory.AnForm.A.IsPsh (Φ.target ∩ Φ.symm ⁻¹' (Θ.U x ∩ S))
      (fun w => max (2 * Θ.φ x (Φ.symm w) + u (Φ.symm w)) (-κ)) := by
  intro D Y _ A Θ u S x Φ hS hΘ hu hN hΦ
  have hT : IsOpen (Φ.target ∩ Φ.symm ⁻¹' (Θ.U x ∩ S)) :=
    Φ.isOpen_inter_preimage_symm ((Θ.isOpen_U x).inter hS)
  have hL := fun w (hw : w ∈ Φ.target ∩ Φ.symm ⁻¹' (Θ.U x ∩ S)) =>
    local_form A Θ u S x Φ hS hΘ hu hN hΦ hw
  have hC : ContDiffOn ℝ 2 (fun w => 2 * Θ.φ x (Φ.symm w) + u (Φ.symm w))
      (Φ.target ∩ Φ.symm ⁻¹' (Θ.U x ∩ S)) := fun w hw => (hL w hw).1.contDiffWithinAt
  have hG : ReciprocityTheory.AnForm.A.IsPsh (Φ.target ∩ Φ.symm ⁻¹' (Θ.U x ∩ S))
      (fun w => 2 * Θ.φ x (Φ.symm w) + u (Φ.symm w)) :=
    (ReciprocityTheory.AnForm.A.isPsh_iff_isLeviPsh_thm D _ _ hT hC).2 ⟨hC, fun w hw v => (hL w hw).2 v⟩
  refine ⟨hT, hC.continuousOn, hG, fun κ => ?_⟩
  have hc : ReciprocityTheory.AnForm.A.IsPsh (Φ.target ∩ Φ.symm ⁻¹' (Θ.U x ∩ S)) fun _ => -κ :=
    ⟨upperSemicontinuousOn_const, fun z w _ =>
      ⟨circleIntegrable_const _ _ _, by rw [Real.circleAverage_const]⟩⟩
  have h := ReciprocityTheory.AnForm.A.isPsh_sup_thm D Bool _
    (fun b => if b then (fun w => 2 * Θ.φ x (Φ.symm w) + u (Φ.symm w)) else fun _ => -κ) hT
    (by rintro (_ | _) <;> simpa)
  convert h using 2 with w
  rw [← sup'_bool]
  congr 1
  funext b
  cases b <;> rfl
end GlobalTheory.ChartPsh
