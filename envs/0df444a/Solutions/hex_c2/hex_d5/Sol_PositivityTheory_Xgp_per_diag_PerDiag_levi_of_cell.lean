-- Prove2me | solution 1 for PositivityTheory.Xgp.per_diag.PerDiag.levi_of_cell
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T17:08:51.65162+00:00
-- url     : https://prove2.me/submissions/dadd6ee1-2672-4613-bbd6-7788b636dd70

import Mathlib
import Definitions.hex_8b.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsTwiceDifferentiableAt
import Definitions.hex_19.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_CompRightEqZero
import Definitions.hex_32.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_KappaSt
import Definitions.hex_5f.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreLocal
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_96.hex_e1.Def_ReciprocityTheory_AnalyticForms_LeviForms_HomDens
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_07.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsOpenFlagDomainNondegenerateMinorsStatement
import Definitions.hex_f8.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogDetComparableGramBoundStatement
import Definitions.hex_7a.hex_37.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GramLogUnitaryTriangularInvarianceStatement
import Definitions.hex_11.hex_17.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XPerCell
import Definitions.hex_bd.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagPotentialLeviFormCellStatement
import Definitions.hex_8b.hex_69.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_LeviDiagonalOfIsPeriodChart
import Theorems.hex_53.hex_37.Thm_PositivityTheory_Xgp_per_diag_PerDiag_PlurRe_add
import Theorems.hex_8d.hex_51.Thm_ReciprocityTheory_AnForm_P_detGram_deriv
import Theorems.hex_a2.hex_83.Thm_ReciprocityTheory_AnForm_P_detGram_levi
import Theorems.hex_a3.hex_8f.Thm_ReciprocityTheory_AnForm_P_leviHalfLogAbs
import Theorems.hex_04.hex_8a.Thm_ReciprocityTheory_AnForm_P_logDetFlag_eq
import Theorems.hex_04.hex_77.Thm_ReciprocityTheory_AnForm_levi_add_smul
import Theorems.hex_7e.hex_cd.Thm_ReciprocityTheory_AnForm_levi_comp
import Theorems.hex_05.hex_8a.Thm_ReciprocityTheory_AnForm_levi_congr
import Theorems.hex_d7.hex_53.Thm_ReciprocityTheory_AnForm_levi_re_analytic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights
open scoped ComplexOrder
noncomputable section
namespace PositivityTheory.Xgp.per_diag
namespace PerDiag
variable {e N : ℕ}
private theorem gramLog_cellMat_eq_half_log_detGram (hd : Fin N → ℝ) (k : ℕ) (hk : k ≤ N) (u : Pairs N → ℂ) :
    gramLog hd k (cellMat N u) = 1 / 2 * Real.log (detGram N hd k hk u) := by
  let e : Fin k ≃ {a : Fin N // (a : ℕ) < k} :=
    { toFun := fun b => ⟨Fin.castLE hk b, b.2⟩
      invFun := fun a => ⟨a.1.val, a.2⟩
      left_inv := fun b => rfl
      right_inv := fun a => rfl }
  have hdet : ((gramOf hd (cellMat N u)).submatrix (Fin.castLE hk) (Fin.castLE hk)).det =
      (gramHead hd k (cellMat N u)).det := by
    rw [gramHead, ← Matrix.det_submatrix_equiv_self e]
    rfl
  have e1 := congrFun (logDetFlag_eq N hd k hk) u
  simp only [logDetFlag] at e1
  rw [Real.log_abs] at e1
  rw [gramLog, ← hdet, ← e1]
  rfl
private theorem levi_half_log_detGram_at_zero (j k : ℕ) (hk : k ≤ N) :
    ContDiffAt ℝ 2 (fun u : Pairs N → ℂ => 1 / 2 * Real.log (detGram N (sigForm N j) k hk u)) 0 ∧
    ∀ w, levi (fun u : Pairs N → ℂ => 1 / 2 * Real.log (detGram N (sigForm N j) k hk u)) 0 w =
      1 / 2 * ∑ p : Pairs N, if (p.1.1 : ℕ) < k ∧ k ≤ (p.1.2 : ℕ) then
        sigForm N j p.1.2 / sigForm N j p.1.1 * ‖w p‖ ^ 2 else 0 := by
  have hd : ∀ a : Fin N, sigForm N j a ≠ 0 := by
    intro a
    unfold sigForm
    split_ifs <;> norm_num
  obtain ⟨hcd, h0, hder⟩ := detGram_deriv N (sigForm N j) k hk
  have hP : (∏ a : Fin k, sigForm N j (Fin.castLE hk a)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun a _ => hd _
  have hne : detGram N (sigForm N j) k hk 0 ≠ 0 := by
    rw [h0]
    exact hP
  refine ⟨contDiffAt_const.mul (hcd.contDiffAt.log hne), fun w => ?_⟩
  have h1 := leviHalfLogAbs (detGram N (sigForm N j) k hk) 0 hcd.contDiffAt hne hder w
  simp only [Real.log_abs] at h1
  rw [h1, detGram_levi N (sigForm N j) hd k hk w, h0, mul_comm (2 : ℝ), mul_div_mul_left _ _ hP]
  ring
private theorem levi_cellMat_potential_at_zero_eq_sum {j : ℕ} (hj : j ≤ N) (i : Fin N) :
    ContDiffAt ℝ 2 (fun u : Pairs N → ℂ => stepPot N j i (cellMat N u)) 0 ∧
    ∀ w : Pairs N → ℂ, levi (fun u : Pairs N → ℂ => stepPot N j i (cellMat N u)) 0 w =
      ∑ p : Pairs N, if min (rel N j p.1.1) (rel N j p.1.2) ≤ (i : ℕ) ∧
        (i : ℕ) < max (rel N j p.1.1) (rel N j p.1.2) then (1 / 2 : ℝ) * ‖w p‖ ^ 2 else 0 := by
  have hi := i.isLt
  by_cases hc : (i : ℕ) + 1 ≤ j
  · have k1 : N - j + ((i : ℕ) + 1) ≤ N := by omega
    have k2 : N - j ≤ N := Nat.sub_le N j
    have eqS : (fun u : Pairs N → ℂ => stepPot N j i (cellMat N u)) = fun u =>
        1 / 2 * Real.log (detGram N (sigForm N j) _ k1 u) +
          (-1) * (1 / 2 * Real.log (detGram N (sigForm N j) _ k2 u)) := by
      funext u
      simp only [stepPot, hc, ↓reduceIte, gramLog_cellMat_eq_half_log_detGram _ _ k1, gramLog_cellMat_eq_half_log_detGram _ _ k2]
      ring
    rw [eqS]
    obtain ⟨c1, l1⟩ := levi_half_log_detGram_at_zero (N := N) j _ k1
    obtain ⟨c2, l2⟩ := levi_half_log_detGram_at_zero (N := N) j _ k2
    refine ⟨c1.add (contDiffAt_const.mul c2), fun w => ?_⟩
    rw [levi_add_smul (-1) c1 c2 w, l1 w, l2 w]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    obtain ⟨⟨a, b⟩, hab⟩ := p
    have hab' : (a : ℕ) < b := hab
    have ha := a.isLt
    have hb := b.isLt
    dsimp only
    simp only [sigForm, rel]
    split_ifs <;> first | (exfalso; omega) | ring | norm_num
  · have k1 : N ≤ N := le_refl N
    have k2 : N - j ≤ N := Nat.sub_le N j
    have k3 : (i : ℕ) + 1 - j ≤ N := by omega
    have eqS : (fun u : Pairs N → ℂ => stepPot N j i (cellMat N u)) = fun u =>
        (1 / 2 * Real.log (detGram N (sigForm N j) _ k1 u) +
          (-1) * (1 / 2 * Real.log (detGram N (sigForm N j) _ k2 u))) +
          1 * (1 / 2 * Real.log (detGram N (sigForm N j) _ k3 u)) := by
      funext u
      simp only [stepPot, hc, ↓reduceIte, gramLog_cellMat_eq_half_log_detGram _ _ k1, gramLog_cellMat_eq_half_log_detGram _ _ k2,
        gramLog_cellMat_eq_half_log_detGram _ _ k3]
      ring
    rw [eqS]
    obtain ⟨c1, l1⟩ := levi_half_log_detGram_at_zero (N := N) j _ k1
    obtain ⟨c2, l2⟩ := levi_half_log_detGram_at_zero (N := N) j _ k2
    obtain ⟨c3, l3⟩ := levi_half_log_detGram_at_zero (N := N) j _ k3
    have c12 : ContDiffAt ℝ 2 (fun u : Pairs N → ℂ => 1 / 2 * Real.log (detGram N (sigForm N j) _ k1 u) +
        (-1) * (1 / 2 * Real.log (detGram N (sigForm N j) _ k2 u))) 0 :=
      c1.add (contDiffAt_const.mul c2)
    refine ⟨c12.add (contDiffAt_const.mul c3), fun w => ?_⟩
    rw [levi_add_smul 1 c12 c3 w, levi_add_smul (-1) c1 c2 w, l1 w, l2 w, l3 w]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    obtain ⟨⟨a, b⟩, hab⟩ := p
    have hab' : (a : ℕ) < b := hab
    have ha := a.isLt
    have hb := b.isLt
    dsimp only
    simp only [sigForm, rel]
    split_ifs <;> first | (exfalso; omega) | ring | norm_num
end PerDiag
end PositivityTheory.Xgp.per_diag
end
end

set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights
open scoped ComplexOrder
noncomputable section
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.per_diag
open PositivityTheory.Xgp.per_diag.PerDiag
variable {e N : ℕ}
namespace PositivityTheory.Xgp.per_diag.PerDiag
theorem _root_.solution {j : ℕ} (hj : j ≤ N) (i : Fin N) {z0 : Fin e → ℂ} {f : (Fin e → ℂ) → ℝ}
    {z : (Fin e → ℂ) → Pairs N → ℂ} (hz : AnalyticAt ℂ z z0) (hz0 : z z0 = 0)
    (hf : PlurRe z0 fun w => f w - stepPot N j i (cellMat N (z w))) :
    ContDiffAt ℝ 2 f z0 ∧ ∀ v, levi f z0 v = ∑ p : Pairs N,
      if min (rel N j p.1.1) (rel N j p.1.2) ≤ (i : ℕ) ∧ (i : ℕ) < max (rel N j p.1.1) (rel N j p.1.2)
      then (1 / 2 : ℝ) * ‖fderiv ℂ z z0 v p‖ ^ 2 else 0 := by
  obtain ⟨H, hH, hHe⟩ := hf
  obtain ⟨hS2, hSl⟩ := levi_cellMat_potential_at_zero_eq_sum (N := N) hj i
  have hS2' : ContDiffAt ℝ 2 (fun u : Pairs N → ℂ => stepPot N j i (cellMat N u)) (z z0) := by
    rw [hz0]
    exact hS2
  have hz2 : ContDiffAt ℝ 2 (fun w => stepPot N j i (cellMat N (z w))) z0 :=
    hS2'.comp z0 (hz.contDiffAt.restrict_scalars ℝ)
  have hH2 : ContDiffAt ℝ 2 (fun w => (H w).re) z0 :=
    Complex.reCLM.contDiff.contDiffAt.comp z0 (hH.contDiffAt.restrict_scalars ℝ)
  have hfe : f =ᶠ[𝓝 z0] fun w => stepPot N j i (cellMat N (z w)) + 1 * (H w).re := by
    filter_upwards [hHe] with w hw
    linarith [show f w - stepPot N j i (cellMat N (z w)) = (H w).re from hw]
  refine ⟨(hz2.add (contDiffAt_const.mul hH2)).congr_of_eventuallyEq hfe, fun v => ?_⟩
  rw [levi_congr hfe v, levi_add_smul 1 hz2 hH2 v, levi_re_analytic hH v, mul_zero, add_zero]
  rw [show (fun w => stepPot N j i (cellMat N (z w))) =
    (fun u : Pairs N → ℂ => stepPot N j i (cellMat N u)) ∘ z from rfl]
  rw [levi_comp v hz hS2', hz0, hSl]
end PositivityTheory.Xgp.per_diag.PerDiag
