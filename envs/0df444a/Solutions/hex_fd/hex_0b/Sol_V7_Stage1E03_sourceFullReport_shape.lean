-- Prove2me | solution 1 for V7.Stage1E03.sourceFullReport_shape
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:50:16.513629+00:00
-- url     : https://prove2.me/submissions/f54838a3-404d-48d0-90ce-3b570909ac87

import Definitions.hex_9a.hex_67.Def_V7_Proofs_Stage1E03_Shapes
import Definitions.hex_1a.hex_70.Def_V7_Proofs_Stage1E03_Correctness
import Theorems.hex_4c.hex_e6.Thm_V7_Stage1E03_source_preterminal_pairs
import Theorems.hex_39.hex_1a.Thm_V7_Stage1E03_source_schedule_pairs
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
import Theorems.hex_76.hex_a0.Thm_V7_Stage1E03_ogmgStep_eq_source
import Theorems.hex_ed.hex_e6.Thm_V7_Stage1E03_phaseABudget_eq
import Theorems.hex_a0.hex_7c.Thm_V7_Stage1E03_phaseAGuardsFrom_length
import Theorems.hex_78.hex_aa.Thm_V7_Stage1E03_phaseAGuardsFrom_zero
import Theorems.hex_0a.hex_97.Thm_V7_Stage1E03_phaseATraceFrom_length
import Theorems.hex_3b.hex_88.Thm_V7_Stage1E03_phaseATraceFrom_zero
import Theorems.hex_64.hex_08.Thm_V7_Stage1E03_prepend_failureLedger
import Theorems.hex_2e.hex_cf.Thm_V7_Stage1E03_sourceEstimateState_succ
import Theorems.hex_e7.hex_54.Thm_V7_Stage1E03_sourceEstimateState_zero
import Theorems.hex_60.hex_6a.Thm_V7_Stage1E03_sourcePhaseAReport_shape
import Theorems.hex_e8.hex_ba.Thm_V7_Stage1E03_sourcePhaseBReport_shape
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
attribute [local simp] V7.Stage1E03.ogmgStep_eq_source
attribute [local simp] V7.Stage1E03.phaseABudget_eq
attribute [local simp] V7.Stage1E03.phaseAGuardsFrom_length
attribute [local simp] V7.Stage1E03.phaseAGuardsFrom_zero
attribute [local simp] V7.Stage1E03.phaseATraceFrom_length
attribute [local simp] V7.Stage1E03.phaseATraceFrom_zero
attribute [local simp] V7.Stage1E03.sourceEstimateState_succ
attribute [local simp] V7.Stage1E03.sourceEstimateState_zero



set_option autoImplicit true
open V7
open V7.Stage1E03
attribute [local instance] V7.Stage1E03.correctnessPropDecidable
namespace V7.Stage1E03
theorem _root_.solution (inst : PositiveInstance 2 d x0)
    (eps M : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    FullReportShape inst eps M n (sourcePhaseAReport inst eps M n 0 n) := by
  have hA := sourcePhaseAReport_shape inst eps M n n 0 (by simp)
  rcases hA with hfail | hpass
  · left
    rcases hfail with ⟨r, hr, failed, hledger, hpairs, htp, hgp, htlen,
      hglen, hkind⟩
    refine ⟨r, hr, failed, hledger, hpairs, hkind, ?_, ?_, htlen, hglen⟩
    · apply htp.trans
      unfold sourcePlannedTrace
      refine ⟨sourceNewTrace inst M n ++
        [sourceTerminalObservation inst M n], ?_⟩
      simp [List.append_assoc]
    · apply hgp.trans
      unfold sourceGuardSchedule
      refine ⟨sourceInterpolationSchedule inst M n ++
        [sourceTerminalGuard inst M n], ?_⟩
      simp [List.append_assoc]
  · rcases hpass with ⟨hallA, hreport⟩
    rw [hreport]
    have hB := sourcePhaseBReport_shape inst eps M n (sourceU inst M n)
    dsimp only [sourceU] at hB
    rcases hB with hscale | hsuccess | hradius
    · rcases hscale with ⟨failed, hledger, hinterp | hterminal⟩
      · right; left
        rcases hinterp with ⟨hkind, htrace, hguards⟩
        refine ⟨failed, prepend_failureLedger 2 M _ _ _ failed hallA hledger,
          ?_, hkind, ?_, ?_⟩
        · intro check hmem
          have hsched : check ∈ phaseAGuardsFrom inst M 0 n ++
              sourceInterpolationSchedule inst M n := by
            simp only [prependReport, List.mem_append] at hmem
            rcases hmem with hA | hB
            · exact List.mem_append_left _ hA
            · exact List.mem_append_right _ (hguards.subset hB)
          have hp := source_preterminal_pairs inst M n hn check hsched
          simpa [prependReport, htrace, sourceNewTrace, sourceU,
            List.append_assoc] using hp
        · simp [prependReport, sourcePlannedTrace, sourceNewTrace, sourceU,
            htrace, List.append_assoc]
        · rcases hguards with ⟨rest, hrest⟩
          refine ⟨rest ++ [sourceTerminalGuard inst M n], ?_⟩
          simp only [prependReport, sourceGuardSchedule]
          simp only [List.append_assoc]
          congr 1
          rw [← List.append_assoc]
          rw [hrest]
          simp [sourceInterpolationSchedule, sourceU, List.append_assoc]
      · right; right; left
        rcases hterminal with ⟨hkind, htrace, hguards⟩
        refine ⟨failed, prepend_failureLedger 2 M _ _ _ failed hallA hledger,
          ?_, hkind, ?_, ?_⟩
        · intro check hmem
          have hsched : check ∈ sourceGuardSchedule inst M n := by
            simp only [prependReport, List.mem_append] at hmem
            rcases hmem with hA | hB
            · apply List.mem_append_left
              exact List.mem_append_left _ hA
            · simp [sourceGuardSchedule, sourceInterpolationSchedule,
                sourceTerminalGuard, sourceU, hguards] at hB ⊢
              exact Or.inr hB
          have hp := source_schedule_pairs inst M n hn check hsched
          simpa [prependReport, sourcePlannedTrace, sourceNewTrace,
            sourceTerminalObservation, sourceU, htrace,
            List.append_assoc] using hp
        · simp [prependReport, sourcePlannedTrace, sourceNewTrace,
            sourceTerminalObservation, sourceU, htrace, List.append_assoc]
        · simp [prependReport, sourceGuardSchedule, sourceInterpolationSchedule,
            sourceTerminalGuard, sourceU, hguards, List.append_assoc]
    · right; right; right; left
      rcases hsuccess with ⟨terminal, hout, hterminal, htrace, hguards,
        hallB, hnorm⟩
      refine ⟨terminal, hout, hterminal, ?_, ?_, ?_, ?_, hnorm⟩
      · simp [prependReport, sourcePlannedTrace, sourceNewTrace,
          sourceTerminalObservation, sourceU, htrace, List.append_assoc]
      · simp [prependReport, sourceGuardSchedule, sourceInterpolationSchedule,
          sourceTerminalGuard, sourceU, hguards, List.append_assoc]
      · intro check hmem
        have hp := source_schedule_pairs inst M n hn check (by
          simpa [prependReport, sourceGuardSchedule, sourceInterpolationSchedule,
            sourceTerminalGuard, sourceU, hguards, List.append_assoc] using hmem)
        simpa [prependReport, sourcePlannedTrace, sourceNewTrace,
          sourceTerminalObservation, sourceU, htrace,
          List.append_assoc] using hp
      · intro check hmem
        simp only [prependReport, List.mem_append] at hmem
        rcases hmem with hmem | hmem
        · exact hallA check hmem
        · exact hallB check hmem
    · right; right; right; right
      rcases hradius with ⟨terminal, hout, hterminal, htrace, hguards,
        hallB, hnorm⟩
      refine ⟨terminal, hout, hterminal, ?_, ?_, ?_, ?_, hnorm⟩
      · simp [prependReport, sourcePlannedTrace, sourceNewTrace,
          sourceTerminalObservation, sourceU, htrace, List.append_assoc]
      · simp [prependReport, sourceGuardSchedule, sourceInterpolationSchedule,
          sourceTerminalGuard, sourceU, hguards, List.append_assoc]
      · intro check hmem
        have hp := source_schedule_pairs inst M n hn check (by
          simpa [prependReport, sourceGuardSchedule, sourceInterpolationSchedule,
            sourceTerminalGuard, sourceU, hguards, List.append_assoc] using hmem)
        simpa [prependReport, sourcePlannedTrace, sourceNewTrace,
          sourceTerminalObservation, sourceU, htrace,
          List.append_assoc] using hp
      · intro check hmem
        simp only [prependReport, List.mem_append] at hmem
        rcases hmem with hmem | hmem
        · exact hallA check hmem
        · exact hallB check hmem
end V7.Stage1E03
