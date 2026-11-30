-- Prove2me | solution 1 for V7.Stage2.controllerPath_has_grid
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T12:34:35.011521+00:00
-- url     : https://prove2.me/submissions/b35a0f04-9da3-4328-9077-28c720e7cfc0

import Definitions.hex_a6.hex_54.Def_V7_Proofs_Stage2_Geometric
import Definitions.hex_1e.hex_08.Def_V7_Proofs_Stage2_PathShape
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_04.hex_f3.Thm_O3_euclideanA_succ
import Theorems.hex_e8.hex_19.Thm_O3_euclideanA_zero
import Theorems.hex_c9.hex_ac.Thm_O3_euclideanEstimateState_zero
import Theorems.hex_11.hex_46.Thm_O3_euclideanPhaseTrace_length
import Theorems.hex_35.hex_f7.Thm_O3_euclideanTrialTrace_length
import Theorems.hex_96.hex_68.Thm_O3_finiteDataOGMGTrace_length
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_97.hex_ca.Thm_O3_ogmgAllInterpolationChecks_length
import Theorems.hex_78.hex_d5.Thm_O3_ogmgExecutionTrace_length
import Theorems.hex_34.hex_a7.Thm_O3_ogmgFunctionValue_zero
import Theorems.hex_bc.hex_d5.Thm_O3_ogmgGradient_eq
import Theorems.hex_ba.hex_f5.Thm_O3_ogmgInterpolationCheck_kind
import Theorems.hex_69.hex_c2.Thm_O3_ogmgObservation_gradient
import Theorems.hex_af.hex_93.Thm_O3_ogmgObservation_point
import Theorems.hex_06.hex_c6.Thm_O3_ogmgObservation_value
import Theorems.hex_27.hex_fa.Thm_O3_ogmgPairTerm_self
import Theorems.hex_20.hex_87.Thm_O3_ogmgState_succ_previousV
import Theorems.hex_47.hex_a0.Thm_O3_ogmgState_zero_current
import Theorems.hex_69.hex_da.Thm_O3_ogmgState_zero_previousV
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_ce.hex_27.Thm_O3_stage9ExecutionConfig_horizon
import Theorems.hex_f6.hex_d3.Thm_O3_stage9ExecutionConfig_theta
import Theorems.hex_59.hex_28.Thm_O3_stage9Kappa_zero
import Theorems.hex_99.hex_0c.Thm_O3_stage9P_succ
import Theorems.hex_df.hex_17.Thm_O3_stage9P_zero
import Theorems.hex_80.hex_95.Thm_O3_stage9Theta_endpoint
import Theorems.hex_5e.hex_94.Thm_O3_stage9Theta_zero
import Theorems.hex_f0.hex_2c.Thm_V7_Stage1E03_legacyInstance_L
import Theorems.hex_c9.hex_b2.Thm_V7_Stage1E03_legacyInstance_eps
import Theorems.hex_47.hex_1a.Thm_V7_Stage1E03_legacyInstance_f
import Theorems.hex_97.hex_e6.Thm_V7_Stage1E03_legacyInstance_grad
import Theorems.hex_60.hex_bd.Thm_V7_Stage1E03_legacyInstance_oracle
import Theorems.hex_3f.hex_21.Thm_V7_Stage1E03_legacyInstance_radius
import Theorems.hex_a0.hex_28.Thm_V7_Stage1E03_legacyInstance_x0
import Theorems.hex_76.hex_a0.Thm_V7_Stage1E03_ogmgStep_eq_source
import Theorems.hex_ed.hex_e6.Thm_V7_Stage1E03_phaseABudget_eq
import Theorems.hex_a0.hex_7c.Thm_V7_Stage1E03_phaseAGuardsFrom_length
import Theorems.hex_78.hex_aa.Thm_V7_Stage1E03_phaseAGuardsFrom_zero
import Theorems.hex_0a.hex_97.Thm_V7_Stage1E03_phaseATraceFrom_length
import Theorems.hex_3b.hex_88.Thm_V7_Stage1E03_phaseATraceFrom_zero
import Theorems.hex_df.hex_77.Thm_V7_Stage1E03_sourceEstimateState_eq_legacy
import Theorems.hex_2e.hex_cf.Thm_V7_Stage1E03_sourceEstimateState_succ
import Theorems.hex_e7.hex_54.Thm_V7_Stage1E03_sourceEstimateState_zero
import Theorems.hex_42.hex_a1.Thm_V7_Stage1E03_sourceNewTrace_length
import Theorems.hex_a1.hex_c1.Thm_V7_Stage1E03_sourcePlannedTrace_length
attribute [local simp] O3.Stage2RouteD.dualityMap_zero
attribute [local simp] O3.euclideanA_succ
attribute [local simp] O3.euclideanA_zero
attribute [local simp] O3.euclideanEstimateState_zero
attribute [local simp] O3.euclideanPhaseTrace_length
attribute [local simp] O3.euclideanTrialTrace_length
attribute [local simp] O3.finiteDataOGMGTrace_length
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.ogmgAllInterpolationChecks_length
attribute [local simp] O3.ogmgExecutionTrace_length
attribute [local simp] O3.ogmgFunctionValue_zero
attribute [local simp] O3.ogmgGradient_eq
attribute [local simp] O3.ogmgInterpolationCheck_kind
attribute [local simp] O3.ogmgObservation_gradient
attribute [local simp] O3.ogmgObservation_point
attribute [local simp] O3.ogmgObservation_value
attribute [local simp] O3.ogmgPairTerm_self
attribute [local simp] O3.ogmgState_succ_previousV
attribute [local simp] O3.ogmgState_zero_current
attribute [local simp] O3.ogmgState_zero_previousV
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right
attribute [local simp] O3.stage9ExecutionConfig_horizon
attribute [local simp] O3.stage9ExecutionConfig_theta
attribute [local simp] O3.stage9Kappa_zero
attribute [local simp] O3.stage9P_succ
attribute [local simp] O3.stage9P_zero
attribute [local simp] O3.stage9Theta_endpoint
attribute [local simp] O3.stage9Theta_zero
attribute [local simp] V7.Stage1E03.legacyInstance_L
attribute [local simp] V7.Stage1E03.legacyInstance_eps
attribute [local simp] V7.Stage1E03.legacyInstance_f
attribute [local simp] V7.Stage1E03.legacyInstance_grad
attribute [local simp] V7.Stage1E03.legacyInstance_oracle
attribute [local simp] V7.Stage1E03.legacyInstance_radius
attribute [local simp] V7.Stage1E03.legacyInstance_x0
attribute [local simp] V7.Stage1E03.ogmgStep_eq_source
attribute [local simp] V7.Stage1E03.phaseABudget_eq
attribute [local simp] V7.Stage1E03.phaseAGuardsFrom_length
attribute [local simp] V7.Stage1E03.phaseAGuardsFrom_zero
attribute [local simp] V7.Stage1E03.phaseATraceFrom_length
attribute [local simp] V7.Stage1E03.phaseATraceFrom_zero
attribute [local simp] V7.Stage1E03.sourceEstimateState_eq_legacy
attribute [local simp] V7.Stage1E03.sourceEstimateState_succ
attribute [local simp] V7.Stage1E03.sourceEstimateState_zero
attribute [local simp] V7.Stage1E03.sourceNewTrace_length
attribute [local simp] V7.Stage1E03.sourcePlannedTrace_length


section
set_option autoImplicit true
namespace V7
namespace Stage2
private theorem controllerVisit_ext {v w : ControllerVisit}
    (hM : v.M = w.M) (hD : v.D = w.D) : v = w := by
  cases v
  cases w
  simp_all
private theorem pathGrid_zero (G Ma : ℝ) (lastRadius : ℕ → ℕ)
    (hzero : lastRadius 0 = 0) :
    pathGrid G Ma 0 lastRadius = [pathVisit G Ma 0 0] := by
  simp [pathGrid, hzero]
private theorem pathGrid_extend_radius (G Ma : ℝ) (S : ℕ)
    (lastRadius : ℕ → ℕ) :
    pathGrid G Ma S (Function.update lastRadius S (lastRadius S + 1)) =
      pathGrid G Ma S lastRadius ++ [pathVisit G Ma S (lastRadius S + 1)] := by
  unfold pathGrid
  rw [List.range_succ]
  simp only [List.flatMap_append, List.flatMap_singleton]
  have hprefix :
      (List.range S).flatMap (fun s =>
        (List.range (Function.update lastRadius S (lastRadius S + 1) s + 1)).map
          (fun j => pathVisit G Ma s j)) =
      (List.range S).flatMap (fun s =>
        (List.range (lastRadius s + 1)).map (fun j => pathVisit G Ma s j)) := by
    apply List.flatMap_congr
    intro s hs
    have hlt : s < S := List.mem_range.mp hs
    simp [Function.update, Nat.ne_of_lt hlt]
  rw [hprefix]
  simp [List.range_succ]
private theorem pathGrid_extend_scale (G Ma : ℝ) (S : ℕ)
    (lastRadius : ℕ → ℕ) :
    pathGrid G Ma (S + 1) (Function.update lastRadius (S + 1) 0) =
      pathGrid G Ma S lastRadius ++ [pathVisit G Ma (S + 1) 0] := by
  unfold pathGrid
  rw [show S + 1 + 1 = (S + 1) + 1 by omega, List.range_succ]
  simp only [List.flatMap_append, List.flatMap_singleton]
  congr 1
  · apply List.flatMap_congr
    intro s hs
    have hlt : s < S + 1 := List.mem_range.mp hs
    simp [Function.update, Nat.ne_of_lt hlt]
  · simp
private theorem scan_path_has_grid {G Ma : ℝ} (hMa : Ma ≠ 0)
    (transitionReports : List (TrialReport d))
    (hall : ∀ report ∈ transitionReports, TransitionReport report) :
    ∃ S lastRadius,
      List.scanl (advanceVisit G) (pathVisit G Ma 0 0) transitionReports =
        pathGrid G Ma S lastRadius ∧
      List.foldl (advanceVisit G) (pathVisit G Ma 0 0) transitionReports =
        pathVisit G Ma S (lastRadius S) := by
  induction transitionReports using List.reverseRecOn with
  | nil =>
      refine ⟨0, fun _ => 0, ?_, ?_⟩
      · simp [pathGrid_zero]
      · simp
  | append_singleton reports report ih =>
      have hall' : ∀ r ∈ reports, TransitionReport r := by
        intro r hr
        exact hall r (List.mem_append_left [report] hr)
      obtain ⟨S, lastRadius, hscan, hfold⟩ := ih hall'
      have hreport := hall report (by simp)
      rw [List.scanl_append, List.foldl_append]
      simp only [List.scanl_cons, List.scanl_nil, List.tail_cons,
        List.foldl_cons, List.foldl_nil]
      rw [hscan, hfold]
      cases houtcome : report.outcome with
      | success terminal => simp [TransitionReport, houtcome] at hreport
      | radius terminal =>
          refine ⟨S, Function.update lastRadius S (lastRadius S + 1), ?_, ?_⟩
          · rw [pathGrid_extend_radius]
            simp [advanceVisit, houtcome, pathVisit, pathRadius, pathScale, pow_succ]
            field_simp
          · simp [advanceVisit, houtcome, pathVisit, pathRadius, pathScale, pow_succ]
            field_simp
      | scale failed =>
          refine ⟨S + 1, Function.update lastRadius (S + 1) 0, ?_, ?_⟩
          · rw [pathGrid_extend_scale]
            simp [advanceVisit, houtcome, pathVisit, pathRadius, pathScale, pow_succ]
            constructor
            · ring
            · congr 1
              ring
          · simp [advanceVisit, houtcome, pathVisit, pathRadius, pathScale, pow_succ]
            constructor
            · ring
            · congr 1
              ring
private theorem visit_eq_foldl_of_controllerPath {G Ma Da : ℝ}
    {visits : List ControllerVisit} {reports : List (TrialReport d)}
    (hpath : ControllerPath G Ma Da visits reports) :
    ∀ i (hi : i < visits.length),
      visits[i] = List.foldl (advanceVisit G) ⟨Ma, Da⟩ (reports.take i) := by
  intro i
  induction i with
  | zero =>
      intro hi
      have hhead := hpath.2.1
      rw [List.head?_eq_getElem?, List.getElem?_eq_some_iff] at hhead
      simpa using hhead.2
  | succ i ih =>
      intro hi
      have hiPrev : i < visits.length := by omega
      have hiReport : i < reports.length := by rw [← hpath.1]; exact hiPrev
      have hvisitCurrent : VisitAt visits i visits[i] := by
        simpa [VisitAt, List.head?_drop] using
          (List.getElem?_eq_getElem hiPrev)
      have hvisitNext : VisitAt visits (i + 1) visits[i + 1] := by
        simpa [VisitAt, List.head?_drop, Nat.succ_eq_add_one] using
          (List.getElem?_eq_getElem hi)
      have hreportAt : ReportAt reports i reports[i] := by
        simpa [ReportAt, List.head?_drop] using
          (List.getElem?_eq_getElem hiReport)
      have hstep := hpath.2.2 i visits[i] visits[i + 1] reports[i]
        (by simpa [Nat.succ_eq_add_one] using hi) hvisitCurrent hvisitNext hreportAt
      have hfold := ih hiPrev
      rw [← List.take_concat_get hiReport, List.concat_eq_append,
        List.foldl_concat]
      rw [← hfold]
      cases houtcome : reports[i].outcome with
      | success terminal => simp [houtcome] at hstep
      | radius terminal =>
          simp [advanceVisit, houtcome] at hstep ⊢
          exact controllerVisit_ext hstep.1 hstep.2
      | scale failed =>
          simp [advanceVisit, houtcome] at hstep ⊢
          apply controllerVisit_ext hstep.1
          rw [← hstep.1]
          exact hstep.2
private theorem controllerPath_eq_scan {G Ma Da : ℝ}
    {visits : List ControllerVisit} {reports : List (TrialReport d)}
    (hpath : ControllerPath G Ma Da visits reports) :
    visits = List.scanl (advanceVisit G) ⟨Ma, Da⟩ reports.dropLast := by
  have hnonempty : reports ≠ [] := by
    intro hnil
    have hvisitsNil : visits = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro visit hmem
      have : visits.length = 0 := by simp [hpath.1, hnil]
      simpa [this] using List.length_pos_of_mem hmem
    simpa [hvisitsNil] using hpath.2.1
  apply List.ext_getElem
  · rw [List.length_scanl, List.length_dropLast, hpath.1]
    have : 0 < reports.length := List.length_pos_iff.mpr hnonempty
    omega
  · intro i hiVisits hiScan
    rw [List.getElem_scanl hiScan]
    rw [List.dropLast_eq_take, List.take_take]
    have hiReports : i < reports.length := by simpa [hpath.1] using hiVisits
    have hmin : min i (reports.length - 1) = i := by omega
    rw [hmin]
    exact visit_eq_foldl_of_controllerPath hpath i hiVisits
private theorem controllerPath_transition_reports {G Ma Da : ℝ}
    {visits : List ControllerVisit} {reports : List (TrialReport d)}
    (hpath : ControllerPath G Ma Da visits reports) :
    ∀ report ∈ reports.dropLast, TransitionReport report := by
  intro report hmem
  rw [List.mem_iff_get] at hmem
  obtain ⟨i, hi⟩ := hmem
  have hiDrop : i.val < reports.dropLast.length := i.isLt
  have hiReports : i.val < reports.length := by
    have hlen := List.length_dropLast (xs := reports)
    omega
  have hiNext : i.val + 1 < visits.length := by
    have hlen := List.length_dropLast (xs := reports)
    have hpathlen := hpath.1
    omega
  have hgetDrop : reports.dropLast[i.val] = reports[i.val] :=
    List.getElem_dropLast hiDrop
  have hreportEq : report = reports[i.val] := by
    rw [← hi]
    exact hgetDrop
  subst report
  have hvisitCurrent : VisitAt visits i.val visits[i.val] := by
    simpa [VisitAt, List.head?_drop] using
      (List.getElem?_eq_getElem (by omega : i.val < visits.length))
  have hvisitNext : VisitAt visits (i.val + 1) visits[i.val + 1] := by
    simpa [VisitAt, List.head?_drop] using
      (List.getElem?_eq_getElem hiNext)
  have hreportAt : ReportAt reports i.val reports[i.val] := by
    simpa [ReportAt, List.head?_drop] using
      (List.getElem?_eq_getElem hiReports)
  have hstep := hpath.2.2 i.val visits[i.val] visits[i.val + 1]
    reports[i.val] hiNext hvisitCurrent hvisitNext hreportAt
  cases houtcome : reports[i.val].outcome with
  | success terminal => simp [houtcome] at hstep
  | radius terminal => simp [TransitionReport, houtcome]
  | scale failed => simp [TransitionReport, houtcome]
end Stage2
end V7
end

set_option autoImplicit true
open V7
open V7.Stage2
namespace V7.Stage2
theorem _root_.solution {G Ma Da : ℝ}
    (hMa : 0 < Ma) (hDa : Da = G / Ma)
    {visits : List ControllerVisit} {reports : List (TrialReport d)}
    (hpath : ControllerPath G Ma Da visits reports) :
    ∃ S lastRadius, visits = pathGrid G Ma S lastRadius := by
  have hstart : (⟨Ma, Da⟩ : ControllerVisit) = pathVisit G Ma 0 0 := by
    apply controllerVisit_ext
    · simp [pathVisit, pathScale]
    · simp [pathVisit, pathRadius, pathScale, hDa]
  obtain ⟨S, lastRadius, hscan, hfold⟩ :=
    scan_path_has_grid (d := d) hMa.ne' reports.dropLast
      (controllerPath_transition_reports hpath)
  refine ⟨S, lastRadius, ?_⟩
  rw [controllerPath_eq_scan hpath, hstart, hscan]
end V7.Stage2
