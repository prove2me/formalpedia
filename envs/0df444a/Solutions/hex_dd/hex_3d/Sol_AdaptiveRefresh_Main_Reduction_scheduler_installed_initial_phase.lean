-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.scheduler_installed_initial_phase
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-18T16:57:45.924229+00:00
-- url     : https://prove2.me/submissions/751b97c0-65e7-4eff-b61e-866e22197976

import Definitions.hex_9d.hex_c4.Def_AdaptiveRefresh_Main_Reduction_SchedulerInstalledBoundaries
import Theorems.hex_29.hex_87.Thm_AdaptiveRefresh_Main_Reduction_scheduler_root_update_specifications
import Theorems.hex_8b.hex_bf.Thm_AdaptiveRefresh_Main_Reduction_scheduler_update_publication_specifications
import Theorems.hex_42.hex_27.Thm_AdaptiveRefresh_Main_Reduction_scheduler_root_delivery_specifications
import Theorems.hex_e0.hex_62.Thm_AdaptiveRefresh_Main_Reduction_scheduler_runtime_sampler_specifications
import Theorems.hex_21.hex_6b.Thm_AdaptiveRefresh_Main_Reduction_scheduler_later_frame_specifications
import Theorems.hex_a6.hex_69.Thm_AdaptiveRefresh_Main_Reduction_scheduler_mounted_edits_batch_specifications
import Theorems.hex_1c.hex_e1.Thm_AdaptiveRefresh_Main_Reduction_scheduler_runtime_carry_specifications
import Theorems.hex_30.hex_21.Thm_AdaptiveRefresh_Main_Reduction_scheduler_dense_boundaries_specifications
import Theorems.hex_7a.hex_a9.Thm_AdaptiveRefresh_Main_Reduction_scheduler_installed_runs_specifications
import Theorems.hex_8a.hex_75.Thm_AdaptiveRefresh_Main_Reduction_scheduler_checkpoint_specifications
import Theorems.hex_70.hex_e5.Thm_AdaptiveRefresh_Main_Reduction_scheduler_probability_specifications
import Theorems.hex_f5.hex_59.Thm_AdaptiveRefresh_Main_Reduction_scheduler_replay_frame_batch_specifications
import Theorems.hex_aa.hex_3a.Thm_AdaptiveRefresh_Main_Reduction_scheduler_initialized_layout_specifications
import Theorems.hex_84.hex_01.Thm_AdaptiveRefresh_Main_Reduction_scheduler_initial_report_placement
import Theorems.hex_6b.hex_ab.Thm_AdaptiveRefresh_Main_Reduction_scheduler_start_layout_specifications
import Theorems.hex_88.hex_30.Thm_AdaptiveRefresh_Main_Reduction_scheduler_linked_program_specifications
import Theorems.hex_dc.hex_01.Thm_AdaptiveRefresh_Main_Reduction_scheduler_coordinator_layout_specifications
import Theorems.hex_ec.hex_c6.Thm_AdaptiveRefresh_Main_Reduction_scheduler_calibration_specifications
import Theorems.hex_c8.hex_0b.Thm_AdaptiveRefresh_Main_Reduction_scheduler_ledger_invariant_specifications
import Theorems.hex_f3.hex_31.Thm_AdaptiveRefresh_Main_Reduction_scheduler_public_update_specifications
import Theorems.hex_a4.hex_48.Thm_AdaptiveRefresh_Main_Reduction_scheduler_frame_normalization_specifications
import Theorems.hex_8d.hex_26.Thm_AdaptiveRefresh_Main_Reduction_scheduler_draw_law_specifications
import Theorems.hex_a5.hex_ce.Thm_AdaptiveRefresh_Main_Reduction_scheduler_parameter_specifications
import Theorems.hex_31.hex_64.Thm_AdaptiveRefresh_Main_Reduction_scheduler_child_compiler_specifications
import Theorems.hex_6c.hex_ac.Thm_AdaptiveRefresh_Main_Reduction_scheduler_indexed_reconciliation_specifications
import Theorems.hex_71.hex_6a.Thm_AdaptiveRefresh_Main_Reduction_scheduler_child_context_specifications
import Theorems.hex_f7.hex_15.Thm_AdaptiveRefresh_Main_Reduction_scheduler_child_checkpoint_specifications
import Theorems.hex_96.hex_01.Thm_AdaptiveRefresh_Main_Reduction_scheduler_yield_guard_specifications
import Theorems.hex_19.hex_79.Thm_AdaptiveRefresh_Main_Reduction_scheduler_memory_kernel_specifications
import Theorems.hex_65.hex_12.Thm_AdaptiveRefresh_Main_Reduction_scheduler_cost_specifications
import Theorems.hex_5f.hex_4d.Thm_AdaptiveRefresh_Main_Reduction_piece_batch_specifications
import Theorems.hex_a9.hex_e4.Thm_AdaptiveRefresh_Main_Reduction_scheduler_sampler_lifetime_specifications

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
set_option linter.unusedVariables false

open VehicleRoutingSurvey.Routing
open MeasureTheory
open scoped ENNReal
open private capacityLogFactor from Definitions.hex_e1.hex_47.Def_AdaptiveRefresh_Main_Reduction_SchedulerParameters
open private publicationSnapshot from Definitions.hex_ab.hex_84.Def_AdaptiveRefresh_Main_Reduction_SchedulerCheckpointBatch
open private destination from Definitions.hex_9f.hex_e8.Def_AdaptiveRefresh_Main_Reduction_SchedulerChildContexts
open private eraseFromPiece from Definitions.hex_94.hex_20.Def_AdaptiveRefresh_Main_Reduction_PieceBatches
open private graphIDs from Definitions.hex_29.hex_28.Def_AdaptiveRefresh_Main_Reduction_SchedulerCosts
open private wasRemoved from Definitions.hex_d4.hex_64.Def_AdaptiveRefresh_Main_Reduction_SchedulerFrameNormalization

namespace AdaptiveRefresh.Main.Reduction



set_option linter.defProp false in
private abbrev bernsteinNativeRootUpdate := @scheduler_root_update_specifications.2.2.2.2.2.2

set_option linter.defProp false in
private abbrev bernsteinRootCallback_control := @scheduler_root_update_specifications.2.2.1

set_option linter.defProp false in
private abbrev BernsteinReplayReach.advance_root_visit := @scheduler_root_update_specifications.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev BernsteinPublicObservations.advance_root := @scheduler_root_update_specifications.2.2.2.2.1

set_option linter.defProp false in
private abbrev bernstein59_finish_update := @scheduler_update_publication_specifications.2

set_option linter.defProp false in
private abbrev schedulerPublish_deliverRoot := @scheduler_root_delivery_specifications.1

set_option linter.defProp false in
private abbrev schedulerPublish_resumeRoot := @scheduler_root_delivery_specifications.2

set_option linter.defProp false in
private abbrev bernstein59_after_publication_carry := @scheduler_later_frame_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2

set_option linter.defProp false in
private abbrev bernstein59_enter_update_pass := @scheduler_later_frame_specifications.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev bernstein59_execute_later_frame := @scheduler_later_frame_specifications.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev bernstein59_update_gate_quiet := @scheduler_later_frame_specifications.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev BernsteinReplayReach.output_horizon := @scheduler_later_frame_specifications.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev BernsteinReplayExit.publication_quiet_at := @scheduler_later_frame_specifications.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev bernstein59_birth_on_fresh_tape := @scheduler_runtime_sampler_specifications.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev bernstein59_erase_delivered := @scheduler_runtime_sampler_specifications.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev bernstein59_observe_birth := @scheduler_runtime_sampler_specifications.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev bernstein59_prepare_installed_birth := @scheduler_runtime_sampler_specifications.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev BernsteinSlotObservation.after_erase := @scheduler_runtime_sampler_specifications.2.2.2.2.2.2.2.2.2.2

set_option linter.defProp false in
private abbrev scheduler_mounted_edit_specifications := @scheduler_mounted_edits_batch_specifications.2.2

set_option linter.defProp false in
private abbrev bernsteinResumeDispatch_control := @scheduler_mounted_edit_specifications.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev schedulerReplay_live_unmarked := @scheduler_mounted_edit_specifications.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev scheduler_runtime_helper_specifications := @scheduler_runtime_carry_specifications.1

set_option linter.defProp false in
private abbrev scheduler_runtime_first_pass_specifications := @scheduler_runtime_carry_specifications.2

set_option linter.defProp false in
private abbrev installedRootBuffer_data := @scheduler_runtime_helper_specifications.1

set_option linter.defProp false in
private abbrev installedSampler_context := @scheduler_runtime_helper_specifications.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev samplerInput_of_birth := @scheduler_runtime_helper_specifications.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev samplerInput_retained_at_birth := @scheduler_runtime_helper_specifications.2.2.2.2.2.2.2.2

set_option linter.defProp false in
private abbrev samplerMemory_administrative := @scheduler_runtime_helper_specifications.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev schedulerBirthHeader_calibration := @scheduler_runtime_helper_specifications.2.2.2.2.1

set_option linter.defProp false in
private abbrev sourceYield_history := @scheduler_runtime_helper_specifications.2.2.1

set_option linter.defProp false in
private abbrev sourceYield_pc_le := @scheduler_runtime_helper_specifications.2.1

set_option linter.defProp false in
private abbrev sourceYield_snapshot_work_le := @scheduler_runtime_helper_specifications.2.2.2.1

set_option linter.defProp false in
private abbrev Bernstein59ParkedAt.advance_child := @scheduler_runtime_first_pass_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev Bernstein59ParkedAt.advance_erase := @scheduler_runtime_first_pass_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev Bernstein59ParkedAt.advance_admin := @scheduler_runtime_first_pass_specifications.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev Bernstein59ParkedAt.arena_registers := @scheduler_runtime_first_pass_specifications.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev bernstein59_later_pass_exit := @scheduler_runtime_first_pass_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev bernstein59_publish_first := @scheduler_runtime_first_pass_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

set_option linter.defProp false in
private abbrev bernstein59_run_first_pass := @scheduler_runtime_first_pass_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev scheduler_initial_replay_entry_specifications := @scheduler_dense_boundaries_specifications.1

set_option linter.defProp false in
private abbrev scheduler_boot_parked_specifications := @scheduler_dense_boundaries_specifications.2.2.1

set_option linter.defProp false in
private abbrev bernsteinReplay_cursor_birth := @scheduler_initial_replay_entry_specifications.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev schedulerResumeDispatch_window_slot := @scheduler_initial_replay_entry_specifications.2.2.2.2.1

set_option linter.defProp false in
private abbrev bernstein59_boot_to_first_pass := @scheduler_boot_parked_specifications.2

set_option linter.defProp false in
private abbrev scheduler_installed_control_specifications := @scheduler_installed_runs_specifications.1

set_option linter.defProp false in
private abbrev bernsteinInitializedScheduler_register_cover := @scheduler_installed_control_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

set_option linter.defProp false in
private abbrev bernsteinReplay_birthHeader_quiet := @scheduler_installed_control_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev bernsteinReplay_eraseHeader_quiet := @scheduler_installed_control_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev bernsteinRouted_registers_supported := @scheduler_installed_control_specifications.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev scheduler_source_checkpoint_specifications := @scheduler_checkpoint_specifications.1

set_option linter.defProp false in
private abbrev scheduler_resource_bound_specifications := @scheduler_checkpoint_specifications.2.2.1

set_option linter.defProp false in
private abbrev scheduler_slot_observation_specifications := @scheduler_checkpoint_specifications.2.2.2.2.1

set_option linter.defProp false in
private abbrev scheduler_lifetime_accounting_specifications := @scheduler_checkpoint_specifications.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev scheduler_sampler_geometry_specifications := @scheduler_checkpoint_specifications.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev scheduler_replay_reach_specifications := @scheduler_checkpoint_specifications.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev scheduler_sampler_archive_specifications := @scheduler_checkpoint_specifications.2.1

set_option linter.defProp false in
private abbrev scheduler_delivery_certificate_specifications := @scheduler_checkpoint_specifications.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev scheduler_ledger_observation_specifications := @scheduler_checkpoint_specifications.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev scheduler_resume_delivery_specifications := @scheduler_checkpoint_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev scheduler_publish_checkpoint_specifications := @scheduler_checkpoint_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev scheduler_visit_observation_specifications := @scheduler_checkpoint_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

set_option linter.defProp false in
private abbrev scheduler_public_checkpoint_specifications := @scheduler_checkpoint_specifications.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev scheduler_replay_invariant_specifications := @scheduler_checkpoint_specifications.2.2.2.1

set_option linter.defProp false in
private abbrev scheduler_quiet_control_specifications := @scheduler_probability_specifications.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}.1

set_option linter.defProp false in
private abbrev BernsteinQuiet.no_draw := @scheduler_quiet_control_specifications.2.2.2.1

set_option linter.defProp false in
private abbrev BernsteinReplayEdits.create_valid := @scheduler_replay_invariant_specifications.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev samplerLifetime_visibleCheckpoint := @scheduler_sampler_lifetime_specifications.2.2.2.2.2.2.2.2

set_option linter.defProp false in
private abbrev BernsteinReplayReach.advance := @scheduler_replay_reach_specifications.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev bernsteinRootInputEnd_congr := @scheduler_source_checkpoint_specifications.1

set_option linter.defProp false in
private abbrev BernsteinRootBuffers.input_registers_agree := @scheduler_source_checkpoint_specifications.2.2.2.1

set_option linter.defProp false in
private abbrev BernsteinSourceYield.accept_update := @scheduler_source_checkpoint_specifications.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev BernsteinLifetimeAccounts.transport := @scheduler_lifetime_accounting_specifications.2.2.2.1

set_option linter.defProp false in
private abbrev BernsteinLifetimeCost.at_birth := @scheduler_lifetime_accounting_specifications.2.2.2.2.1

set_option linter.defProp false in
private abbrev BernsteinSamplerGeometry.empty := @scheduler_sampler_geometry_specifications.2.2.1

set_option linter.defProp false in
private abbrev BernsteinSamplerGeometry.erase_inputs := @scheduler_sampler_geometry_specifications.2.2.2.1

set_option linter.defProp false in
private abbrev schedulerRootGate_memory := @scheduler_sampler_geometry_specifications.1

set_option linter.defProp false in
private abbrev BernsteinSamplerInput.transport_memory := @scheduler_sampler_geometry_specifications.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev SchedulerLiveLedger.retained_input_registers := @scheduler_sampler_geometry_specifications.2.2.2.2.2.2.2.2

set_option linter.defProp false in
private abbrev bernsteinMonitor_reached := @scheduler_slot_observation_specifications.1

set_option linter.defProp false in
private abbrev BernsteinSamplerArchive.forget_authority := @scheduler_sampler_archive_specifications.1

set_option linter.defProp false in
private abbrev BernsteinLedgerObservation.boot_at := @scheduler_ledger_observation_specifications.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev BernsteinPublicObservations.administrative := @scheduler_ledger_observation_specifications.2.2.2.1

set_option linter.defProp false in
private abbrev BernsteinQuiet.of_raw := @scheduler_ledger_observation_specifications.1

set_option linter.defProp false in
private abbrev bernsteinParkedTape := @scheduler_delivery_certificate_specifications.2.2.2.2.1

set_option linter.defProp false in
private abbrev bernsteinParked_ordinal := @scheduler_delivery_certificate_specifications.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev bernsteinScheduler_rate_domination := @scheduler_resource_bound_specifications.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev bernsteinScheduler_startup_rate := @scheduler_resource_bound_specifications.2.2.2.2.2.2.2.2

set_option linter.defProp false in
private abbrev bernsteinResourceBounds_init := @scheduler_resource_bound_specifications.2.2.2.2.1

set_option linter.defProp false in
private abbrev BernsteinQuiet.of_block_window := @scheduler_resume_delivery_specifications.2.2.2.2.2.2.2

set_option linter.defProp false in
private abbrev BernsteinPublicObservations.root_reply := @scheduler_resume_delivery_specifications.2.2.2.2.1

set_option linter.defProp false in
private abbrev BernsteinPublicObservations.advance_publication := @scheduler_publish_checkpoint_specifications.2.2.1

set_option linter.defProp false in
private abbrev BernsteinSourceYield.prefix_bounds := @scheduler_public_checkpoint_specifications.1

set_option linter.defProp false in
private abbrev BernsteinPublicCheckpoint.account_index := @scheduler_public_checkpoint_specifications.2.2.1

set_option linter.defProp false in
private abbrev BernsteinPublicCheckpoint.update_budget_of_source := @scheduler_public_checkpoint_specifications.2.2.2.2.2.2.2.2

set_option linter.defProp false in
private abbrev BernsteinPublicObservations.advance_sampler := @scheduler_visit_observation_specifications.2.2.2.1

set_option linter.defProp false in
private abbrev SchedulerChildVisit.monitorScope := @scheduler_visit_observation_specifications.2.1

set_option linter.defProp false in
private abbrev SchedulerChildVisit.monitorScope_with_delivery := @scheduler_visit_observation_specifications.2.2.1

set_option linter.defProp false in
private abbrev SchedulerPrivateVisit.context_of_layout := @scheduler_visit_observation_specifications.2.2.2.2.2

set_option linter.defProp false in
private abbrev scheduler_replay_edit_specifications := @scheduler_replay_frame_batch_specifications.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev schedulerReplay_prepareBirth := @scheduler_replay_edit_specifications.2.2.1

set_option linter.defProp false in
private abbrev schedulerBirthLaunch_size := @scheduler_coordinator_layout_specifications.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev schedulerCallback_size := @scheduler_coordinator_layout_specifications.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev schedulerErase_size := @scheduler_coordinator_layout_specifications.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev schedulerPublish_size := @scheduler_coordinator_layout_specifications.2.2.2.2.2.2.2.2.2.2.2

set_option linter.defProp false in
private abbrev BernsteinReplayCalibrated.advance := @scheduler_calibration_specifications.2.2.1

set_option linter.defProp false in
private abbrev schedulerPadded_calibration := @scheduler_calibration_specifications.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev schedulerReplay_calibration_instruction := @scheduler_calibration_specifications.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev schedulerBootCode_length := @scheduler_start_layout_specifications.2.2.1

set_option linter.defProp false in
private abbrev schedulerRouted_of_no_draw := @scheduler_draw_law_specifications.{0, 0, 0, 0}.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev bernsteinRouted_preserves_other_slot := @scheduler_draw_law_specifications.{0, 0, 0, 0}.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

set_option linter.defProp false in
private abbrev frameRecordCount_ge_length := @scheduler_frame_normalization_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev lastRemovalRank_eq_zero := @scheduler_frame_normalization_specifications.2.2.1

set_option linter.defProp false in
private abbrev wasRemoved_iff := @scheduler_frame_normalization_specifications.1

set_option linter.defProp false in
private abbrev grouped_edits_origin := @scheduler_frame_normalization_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

set_option linter.defProp false in
private abbrev schedulerConductance_spec := @scheduler_parameter_specifications.2.1

set_option linter.defProp false in
private abbrev schedulerReturnTargets_complete := @scheduler_child_compiler_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev onlineRun_registers_supported := @scheduler_child_context_specifications.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev schedulerParkCode_length := @scheduler_child_context_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev switchRegisters_le_withStrength := @scheduler_child_context_specifications.2.2.1

set_option linter.defProp false in
private abbrev switchRegisters_strength_mem := @scheduler_child_context_specifications.2.1

set_option linter.defProp false in
private abbrev initialSamplerEdits_fold := @scheduler_child_checkpoint_specifications.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev successful_child_prefix := @scheduler_child_checkpoint_specifications.1

set_option linter.defProp false in
private abbrev schedulerReconcileCode_length := @scheduler_indexed_reconciliation_specifications.2.2.2.2.2.2.2.2.2

set_option linter.defProp false in
private abbrev bernsteinGuardedBlock_transfer := @scheduler_yield_guard_specifications.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev bernstein_history_prefix := @scheduler_yield_guard_specifications.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev bernstein_no_draw_prefix := @scheduler_yield_guard_specifications.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev deliver_empty_message := @scheduler_yield_guard_specifications.1

set_option linter.defProp false in
private abbrev pausedYield_visible_frame := @scheduler_yield_guard_specifications.2.2.1

set_option linter.defProp false in
private abbrev resumeYield_no_charge := @scheduler_yield_guard_specifications.2.2.2.1

set_option linter.defProp false in
private abbrev installedBoundary_capacity_lt_two_pow_bits := @scheduler_memory_kernel_specifications.{0, 0, 0, 0}.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev creation_count_le_edit_records := @scheduler_cost_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev retired_edges_le_recreated_and_deleted := @scheduler_cost_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev parent_update_loses_at_most_one_id := @scheduler_cost_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev scheduler_first_frame_charge := @scheduler_cost_specifications.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev installedBoundary_pieceEditRecords_sum_of_decode := @piece_batch_specifications.2.2.2.2.2.2.2.2.2

set_option linter.defProp false in
private abbrev installedBoundary_checkpoints_of_grouped_edits := @piece_batch_specifications.2.2.1

set_option linter.defProp false in
private abbrev SchedulerLiveLedger.nodes_length := @scheduler_ledger_invariant_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev SchedulerLedgerContents.count_le := @scheduler_ledger_invariant_specifications.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev bernsteinInitializedScheduler_initial_blocks := @scheduler_initial_report_placement

set_option linter.defProp false in
private abbrev PieceBatch.installedBoundary_checkpoint_live_sublist := @piece_batch_specifications.2.1

set_option linter.defProp false in
private abbrev bernsteinInitializedScheduler_coordinator_blocks := @scheduler_initialized_layout_specifications.1

set_option linter.defProp false in
private abbrev bernsteinInitializedScheduler_child_views := @scheduler_initialized_layout_specifications.2

set_option linter.defProp false in
private abbrev scheduledUnweightedProgram_passes_split := @scheduler_linked_program_specifications.1

set_option linter.defProp false in
private abbrev params_capacityBits_le_real_log := @scheduler_memory_kernel_specifications.{0, 0, 0, 0}.2.2.2.2.2.2.2.2.2.1

private theorem two_mul_bits_le_scaled_logCapacity (m : ℕ) :
    2 * (capacityBits (max 2 m) : ℝ) ≤ capacityLogFactor * logCapacity m := by
  let x := Real.log (max 2 m : ℕ)
  have hx : 0 ≤ x := Real.log_nonneg (by exact_mod_cast (show 1 ≤ max 2 m by omega))
  have hlog : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hBits := params_capacityBits_le_real_log m
  change 2 * (capacityBits (max 2 m) : ℝ) ≤ capacityLogFactor * (1 + x)
  apply (mul_le_mul_of_nonneg_left hBits (by norm_num : (0 : ℝ) ≤ 2)).trans
  change 2 * (1 + x / Real.log 2) ≤ (2 + 2 / Real.log 2) * (1 + x)
  have h₁ : 0 ≤ 2 / Real.log (2 : ℝ) := by positivity
  have h₂ : 0 ≤ 2 * x := by positivity
  calc
    _ ≤ 2 * (1 + x / Real.log 2) + (2 / Real.log 2 + 2 * x) :=
      le_add_of_nonneg_right (add_nonneg h₁ h₂)
    _ = _ := by ring

private theorem scheduler_logCapacity_nonneg (m : ℕ) : 0 ≤ logCapacity m := by
  have hBase : 1 ≤ ((max 2 m : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ max 2 m by omega)
  exact add_nonneg (by norm_num) (Real.log_nonneg hBase)

theorem scheduler_ledger_arena (m e : ℕ) (hm : 2 ≤ m) :
    let d := 2*e+2
    let p := m^e
    let ledgerSlots := p+2
    let stride := 2^((d+1)*capacityBits m)
    ledgerSlots ≤ m^d-1 ∧ p ≤ stride ∧ 3*(ledgerSlots*p+1) < 8*stride ∧
      (∀ ctx < ledgerSlots, 8*stride+9*ctx+9 ≤ 18*stride) ∧ m^(d+1) ≤ stride := by
  let d := 2*e+2
  let p := m^e
  let stride := 2^((d+1)*capacityBits m)
  have positive : 1 ≤ p := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have mSquare : 4 ≤ m^2 := Nat.pow_le_pow_left hm 2
  have growing : 4*p^2 ≤ m^d := by
    have shape : m^d = p^2*m^2 := by
      dsimp [d,p]
      rw [pow_add,mul_comm 2 e,pow_mul]
    rw [shape,mul_comm 4]
    exact Nat.mul_le_mul_left _ mSquare
  have extra : m^d ≤ m^(d+1) := by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ (by omega)
  have memory : m^(d+1) ≤ stride := by
    rw [show stride = (2^capacityBits m)^(d+1) by
      change 2^((d+1)*capacityBits m) = _
      rw [← pow_mul,Nat.mul_comm (capacityBits m) (d+1)]]
    exact Nat.pow_le_pow_left (installedBoundary_capacity_lt_two_pow_bits m).le _
  have gap : 4*p^2 ≤ stride := growing.trans (extra.trans memory)
  have sq : p ≤ p^2 := by
    rw [pow_two]
    simpa using Nat.mul_le_mul_left p positive
  have pRoom : p+2 ≤ m^d-1 := by omega
  have slotWidth : p+2 ≤ stride := pRoom.trans ((Nat.sub_le _ _).trans (extra.trans memory))
  have footprint : (p+2)*p+1 ≤ 4*p^2 := by
    have scaled : (p+2)*p ≤ (3*p)*p := Nat.mul_le_mul_right _ (by omega)
    rw [show (3*p)*p = 3*p^2 by ring] at scaled
    omega
  change p+2 ≤ m^d-1 ∧ p ≤ stride ∧ 3*((p+2)*p+1) < 8*stride ∧ _
  refine ⟨pRoom,by omega,by omega,?_,memory⟩
  intro ctx hctx
  change ctx < p+2 at hctx
  change 8*stride+9*ctx+9 ≤ 18*stride
  omega

theorem bernstein_initial_scratch_room (m e rows : ℕ)
    (dense : 2 ≤ m) (report : rows ≤ m^e) :
    (m^e+2)+rows+3 ≤ 2^((2*e+3)*capacityBits m) := by
  obtain ⟨slots,_,_,_,stride⟩ := scheduler_ledger_arena m e dense
  have plus : m^e+3 ≤ m^(2*e+2) := by
    change m^e+2 ≤ m^(2*e+2)-1 at slots
    omega
  have twice : 2*(m^e+3) ≤ m^(2*e+2+1) := by
    rw [pow_succ]
    exact (Nat.mul_le_mul_left 2 plus).trans (by
      rw [Nat.mul_comm 2]
      exact Nat.mul_le_mul_left _ dense)
  change m^(2*e+2+1) ≤ 2^((2*e+3)*capacityBits m) at stride
  exact (show m^e+2+rows+3 ≤ 2*(m^e+3) by omega).trans (twice.trans stride)

theorem bernsteinArena_source_prefix (C K h n m T total : ℕ)
    (dense : n < m) (capacity : 2 ≤ m) (positiveK : 1 ≤ K) (horizon : T ≤ (n+m+2)^h)
    (source : (total : ℝ) ≤ (C : ℝ)*K*((n : ℝ)+m+1)*logCapacity m^9+
      (C : ℝ)*K^3*((T : ℝ)+1)*logCapacity m^19) :
    total ≤ m^(C*K^3+3*h+24) := by
  have mPos : 0 < m := by omega
  have logPos : 0 ≤ logCapacity m := by
    unfold logCapacity
    exact add_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast (show 1 ≤ max 2 m by omega)))
  have logBound : logCapacity m ≤ m := by
    unfold logCapacity
    rw [max_eq_right capacity]
    have h := Real.log_le_sub_one_of_pos (by exact_mod_cast mPos : 0 < (m : ℝ))
    linarith
  have two : 2*m ≤ m^2 := by
    simpa [pow_two,Nat.mul_comm] using Nat.mul_le_mul_left m capacity
  have triple : n+m+2 ≤ m^3 := by
    have h := Nat.mul_le_mul_left (m^2) capacity
    rw [pow_succ]
    have lower : m ≤ m^2 := by nlinarith
    nlinarith
  have duration : T+1 ≤ m^(3*h+1) := by
    have bounded := horizon.trans (Nat.pow_le_pow_left triple h)
    rw [← pow_mul] at bounded
    have p : 1 ≤ m^(3*h) := Nat.succ_le_iff.mpr (pow_pos mPos _)
    rw [pow_succ]
    exact (show T+1 ≤ m^(3*h)*2 by omega).trans (Nat.mul_le_mul_left _ capacity)
  have initial : n+m+1 ≤ m^3 := by omega
  have const : C*K^3 ≤ m^(C*K^3) := by
    have grow (a : ℕ) : a ≤ 2^a := by
      induction a with
      | zero => decide
      | succ a ih =>
        rw [pow_succ]
        have p : 0 < 2^a := by positivity
        omega
    exact (grow _).trans (Nat.pow_le_pow_left capacity _)
  have k3 : K ≤ K^3 := by
    nlinarith [Nat.mul_le_mul_left K positiveK,Nat.mul_le_mul_left (K*K) positiveK]
  have coefficient : (C : ℝ)*K ≤ (m : ℝ)^(C*K^3) := by
    exact_mod_cast (Nat.mul_le_mul_left C k3).trans const
  have coefficient3 : (C : ℝ)*K^3 ≤ (m : ℝ)^(C*K^3) := by exact_mod_cast const
  have L9 := pow_le_pow_left₀ logPos logBound 9
  have L19 := pow_le_pow_left₀ logPos logBound 19
  have initialReal : (n : ℝ)+m+1 ≤ (m : ℝ)^3 := by exact_mod_cast initial
  have timeReal : (T : ℝ)+1 ≤ (m : ℝ)^(3*h+1) := by exact_mod_cast duration
  have startCost : (C : ℝ)*K*((n : ℝ)+m+1)*logCapacity m^9 ≤
      (m : ℝ)^(C*K^3+3*h+23) := by
    calc
      _ ≤ (m : ℝ)^(C*K^3)*(m : ℝ)^3*(m : ℝ)^9 :=
        mul_le_mul (mul_le_mul coefficient initialReal (by positivity) (by positivity)) L9
          (pow_nonneg logPos _) (by positivity)
      _ = (m : ℝ)^(C*K^3+12) := by rw [← pow_add,← pow_add]
      _ ≤ _ := pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ m by omega)) (by omega)
  have updateCost : (C : ℝ)*K^3*((T : ℝ)+1)*logCapacity m^19 ≤
      (m : ℝ)^(C*K^3+3*h+23) := by
    calc
      _ ≤ (m : ℝ)^(C*K^3)*(m : ℝ)^(3*h+1)*(m : ℝ)^19 :=
        mul_le_mul (mul_le_mul coefficient3 timeReal (by positivity) (by positivity)) L19
          (pow_nonneg logPos _) (by positivity)
      _ = (m : ℝ)^(C*K^3+3*h+20) := by rw [← pow_add,← pow_add]; congr 1 <;> omega
      _ ≤ _ := pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ m by omega)) (by omega)
  have totalReal : (total : ℝ) ≤ (m : ℝ)^(C*K^3+3*h+24) := by
    apply source.trans ((add_le_add startCost updateCost).trans ?_)
    have hm : (2 : ℝ) ≤ m := by exact_mod_cast capacity
    calc
      _ = 2*(m : ℝ)^(C*K^3+3*h+23) := (two_mul _).symm
      _ ≤ (m : ℝ)*(m : ℝ)^(C*K^3+3*h+23) := mul_le_mul_of_nonneg_right hm (by positivity)
      _ = _ := by rw [mul_comm,pow_succ (m : ℝ) (C*K^3+3*h+23)]
  exact_mod_cast totalReal

theorem bernsteinConductance_inverse_bound (K m : ℕ) :
    (schedulerConductance K m)⁻¹ ≤ ((⌈(K : ℝ)*capacityLogFactor^4⌉₊ : ℕ) : ℝ)*logCapacity m^4 := by
  have bit := two_mul_bits_le_scaled_logCapacity m
  have scaled := pow_le_pow_left₀ (by positivity : 0 ≤ 2*(capacityBits (max 2 m) : ℝ)) bit 4
  calc
    _ = (K : ℝ)*(2*(capacityBits (max 2 m) : ℝ))^4 := by simp [schedulerConductance]
    _ ≤ (K : ℝ)*(capacityLogFactor*logCapacity m)^4 := mul_le_mul_of_nonneg_left scaled (by positivity)
    _ = ((K : ℝ)*capacityLogFactor^4)*logCapacity m^4 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)

theorem schedulerLogCapacity_mono {n m : ℕ} (size : n ≤ m) : logCapacity n ≤ logCapacity m := by
  unfold logCapacity
  have positive : (0 : ℝ) < (max 2 n : ℕ) := by exact_mod_cast (show 0 < max 2 n by omega)
  have ordered : (↑(max 2 n) : ℝ) ≤ (max 2 m : ℕ) := by exact_mod_cast (max_le_max (le_refl 2) size)
  exact add_le_add le_rfl (Real.log_le_log positive ordered)

theorem bernsteinInitialized_initialRows (C K h n m T : ℕ) (dense : n < m) (capacity : 2 ≤ m)
    (positiveK : 1 ≤ K) (horizon : T ≤ (n+m+2)^h) :
    let kappa := ⌈(K : ℝ)*capacityLogFactor^4⌉₊
    let exponent := C*kappa^3+3*h+24
    ∀ rows : ℕ, (rows : ℝ) ≤ C*(schedulerConductance K m)⁻¹*(n+m+1)*logCapacity n^5 →
      rows ≤ m^exponent := by
  dsimp only
  let kappa := ⌈(K : ℝ)*capacityLogFactor^4⌉₊
  let exponent := C*kappa^3+3*h+24
  have scale : 1 ≤ capacityLogFactor := by
    have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    unfold capacityLogFactor
    linarith [show 0 ≤ 2 / Real.log 2 by positivity]
  have kappaPos : 1 ≤ kappa := by
    have k : (1 : ℝ) ≤ K := by exact_mod_cast positiveK
    have lower := one_le_mul_of_one_le_of_one_le k (one_le_pow₀ scale (n := 4))
    exact_mod_cast lower.trans (Nat.le_ceil ((K : ℝ)*capacityLogFactor^4))
  have accuracy : (schedulerConductance K m)⁻¹ ≤ (kappa : ℝ)*logCapacity m^4 := bernsteinConductance_inverse_bound K m
  have localLog := schedulerLogCapacity_mono dense.le
  have nonnegN := scheduler_logCapacity_nonneg n
  have nonnegM := scheduler_logCapacity_nonneg m
  intro rows tracked
  have records : (rows : ℝ) ≤ (C : ℝ)*kappa*(n+m+1)*logCapacity m^9 := by
    apply tracked.trans
    calc
      _ ≤ (C : ℝ)*((kappa : ℝ)*logCapacity m^4)*(n+m+1)*logCapacity m^5 := by gcongr
      _ = _ := by ring
  exact bernsteinArena_source_prefix C kappa h n m T rows dense capacity kappaPos horizon
    (records.trans (le_add_of_nonneg_right (by positivity)))

theorem bernsteinInitialized_initialArena (C K h n m T : ℕ) (dense : n < m) (capacity : 2 ≤ m)
    (positiveK : 1 ≤ K) (horizon : T ≤ (n+m+2)^h) :
    let kappa := ⌈(K : ℝ)*capacityLogFactor^4⌉₊
    let exponent := C*kappa^3+3*h+24
    let bits := (2*exponent+3)*capacityBits m
    let limit := m^exponent+2
    ∀ rows : ℕ, (rows : ℝ) ≤ C*(schedulerConductance K m)⁻¹*(n+m+1)*logCapacity n^5 →
      limit+rows+2 ≤ 2^bits := by
  dsimp only
  let kappa := ⌈(K : ℝ)*capacityLogFactor^4⌉₊
  let exponent := C*kappa^3+3*h+24
  intro rows tracked
  have bounded := bernsteinInitialized_initialRows C K h n m T dense capacity positiveK horizon rows tracked
  have room := bernstein_initial_scratch_room m exponent rows capacity bounded
  change m^exponent+2+rows+2 ≤ 2^((2*exponent+3)*capacityBits m)
  omega

private theorem BernsteinSourceYield.arena_rows
    {P : OnlineProgram} {C K n m T h : ℕ} {G : Graph} {strategy : Strategy} {tape : BucketTape}
    {root : InteractionState} (source : BernsteinSourceYield P n m T (schedulerConductance K m) G strategy tape root)
    (success : SuccessfulDecomposition P C (schedulerConductance K m) n m T G strategy tape)
    (unit : ∀ i ≤ source.tick, UnweightedInput (interaction P n m 0 T (schedulerConductance K m) G false strategy tape i).G)
    (dense : n < m) (capacity : 2 ≤ m) (positiveK : 1 ≤ K) (horizon : T ≤ (n+m+2)^h)
    (frames : root.outputs.length ≤ T+1) :
    let κ := ⌈(K : ℝ)*capacityLogFactor^4⌉₊
    (root.outputs.map fun f => f.H.length).sum ≤ m^(C*κ^3+3*h+24) := by
  let κ := ⌈(K : ℝ)*capacityLogFactor^4⌉₊
  obtain ⟨first,head,_,firstRows,_,updateRows⟩ := source.prefix_bounds success unit
  have headTail : root.outputs = first::root.outputs.drop 1 := by
    cases h : root.outputs with
    | nil => simp [h] at head
    | cons recorded later =>
      have same : recorded = first := by simpa [h] using head
      simp [same]
  have log := schedulerLogCapacity_mono dense.le
  have logNonneg := scheduler_logCapacity_nonneg n
  have inverseNonneg : 0 ≤ (schedulerConductance (K : ℝ) m)⁻¹ := by
    unfold schedulerConductance
    positivity
  have scale := bernsteinConductance_inverse_bound K m
  have κPos : 1 ≤ κ := by
    have coefficient : 1 ≤ capacityLogFactor := by
      unfold capacityLogFactor
      have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
      linarith [show 0 ≤ 2/Real.log 2 by positivity]
    have k : (1 : ℝ) ≤ K := by exact_mod_cast positiveK
    have low := one_le_mul_of_one_le_of_one_le k (one_le_pow₀ coefficient (n := 4))
    exact_mod_cast low.trans (Nat.le_ceil _)
  have startup : (first.H.length : ℝ) ≤ (C : ℝ)*κ*(n+m+1)*logCapacity m^9 := by
    apply firstRows.trans
    calc
      _ ≤ (C : ℝ)*((κ : ℝ)*logCapacity m^4)*(n+m+1)*logCapacity m^5 := by gcongr
      _ = _ := by ring
  have updated : (((root.outputs.drop 1).map fun f => f.H.length).sum : ℝ) ≤
      (C : ℝ)*κ^3*(T+1)*logCapacity m^19 := by
    apply updateRows.trans
    have count : ((root.outputs.length-1 : ℕ) : ℝ)+1 ≤ (T : ℝ)+1 := by
      apply add_le_add_left
      exact_mod_cast (show root.outputs.length-1 ≤ T by omega)
    calc
      _ ≤ (C : ℝ)*(((κ : ℝ)*logCapacity m^4)^3)*(T+1)*logCapacity m^7 := by gcongr
      _ = _ := by ring
  apply bernsteinArena_source_prefix C κ h n m T _ dense capacity κPos horizon
  conv_lhs => rw [headTail]
  have castSum (reports : List Snapshot) :
      (((reports.map fun f => f.H.length).sum : ℕ) : ℝ) =
        (reports.map fun f => (f.H.length : ℝ)).sum := by
    induction reports with
    | nil => simp
    | cons report rest ih => simp only [List.map_cons,List.sum_cons,Nat.cast_add,ih]
  rw [castSum]
  simpa only [List.map_cons,List.sum_cons] using add_le_add startup updated

open private initialReportCell from Definitions.hex_f4.hex_75.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialBackup

theorem bernsteinInitialized_firstWork
    {d baseBits bits regs n m inputEdges rawRows rebased native startupRate prep normalizer replay exit publicWork : ℕ}
    (width : bits = (d+1)*baseBits) (basePositive : 0 < baseBits) (nPositive : 0 < n)
    (capacity : inputEdges ≤ m)
    (rebasing : rebased ≤ rawRows)
    (initial : prep ≤ (5*baseBits+28+(d+4+(4*bits+6)+8))+(64+8*bits+26*inputEdges)+
      (4*bits+18)*native+2+(regs*(4*bits+11)+24+(2*(4*bits+6)+8)+3)+2+normalizer)
    (normalize : normalizer ≤ 4*bits+24+7*(3*rawRows+1)+((8*bits+54)*rawRows+2)+
      7+((8*bits+60)*rawRows+2)+7)
    (run : replay ≤ (28*bits+158)*rebased+(8*bits+25)+startupRate*rebased)
    (restore : exit ≤ 6+(12*bits+46+7*(3*rawRows+1)))
    (publicCharge : publicWork ≤ prep+replay+exit+1) :
    publicWork ≤ (startupRate+512*(regs+1)*(bits+1))*(rawRows+native+n+m+1) := by
  have phase := scheduler_first_frame_charge (bits := bits) (rows := rawRows) (rawEdits := rawRows)
    (rebased := rebased) (startupRate := startupRate) (normalize := normalizer) (replay := replay)
    (restore := exit) (total := normalizer+replay+exit+1) le_rfl rebasing normalize run restore le_rfl
  have bitsGe : baseBits ≤ bits := by rw [width]; exact Nat.le_mul_of_pos_left _ (by omega)
  have dGe : d ≤ bits := by rw [width]; nlinarith
  let shell := 5*baseBits+28+(d+4+(4*bits+6)+8)+(64+8*bits+26*inputEdges)+
    (4*bits+18)*native+2+(regs*(4*bits+11)+24+(2*(4*bits+6)+8)+3)+2
  have shellBound : shell ≤ 256*(regs+1)*(bits+1)*(native+n+m+1) := by
    let rate := 256*(regs+1)*(bits+1)
    have registers : 0 ≤ regs*bits := Nat.zero_le _
    have fixed : 5*baseBits+d+20*bits+161+regs*(4*bits+11) ≤ rate := by
      dsimp only [rate]
      nlinarith
    have perNative : 4*bits+18 ≤ rate := by
      dsimp only [rate]
      nlinarith
    have perEdge : 26 ≤ rate := by
      dsimp only [rate]
      nlinarith
    calc
      shell = (5*baseBits+d+20*bits+161+regs*(4*bits+11))+(4*bits+18)*native+26*inputEdges := by
        dsimp only [shell]
        ring
      _ ≤ rate+rate*native+rate*m :=
        Nat.add_le_add (Nat.add_le_add fixed (Nat.mul_le_mul_right native perNative))
          ((Nat.mul_le_mul_left 26 capacity).trans (Nat.mul_le_mul_right m perEdge))
      _ = rate*(native+m+1) := by ring
      _ ≤ rate*(native+n+m+1) := Nat.mul_le_mul_left _ (by omega)
  have phaseRate : startupRate+64*bits+400 ≤ startupRate+512*(regs+1)*(bits+1) := by nlinarith
  have all : publicWork ≤ shell+(normalizer+replay+exit+1) := by dsimp [shell]; omega
  let rate := startupRate+512*(regs+1)*(bits+1)
  have shellTight : shell ≤ rate*(native+n+m) := by
    have double : native+n+m+1 ≤ 2*(native+n+m) := by omega
    calc
      shell ≤ 256*(regs+1)*(bits+1)*(native+n+m+1) := shellBound
      _ ≤ 256*(regs+1)*(bits+1)*(2*(native+n+m)) := Nat.mul_le_mul_left _ double
      _ = (512*(regs+1)*(bits+1))*(native+n+m) := by ring
      _ ≤ rate*(native+n+m) := Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
  calc
    _ ≤ shell+(normalizer+replay+exit+1) := all
    _ ≤ rate*(native+n+m)+rate*(rawRows+1) :=
      Nat.add_le_add shellTight (phase.trans (Nat.mul_le_mul_right (rawRows+1) phaseRate))
    _ = rate*(rawRows+native+n+m+1) := by ring

theorem bernsteinFirstExit_ticks {origin s : ArithmeticState} {bits floor reported : ℕ}
    (saved : SchedulerSavedInitialReport origin s)
    (width : origin.nr 2 = bits) (offset : origin.nr 56 = floor)
    (rows : origin.nm (contextAddress bits 1 (floor+childDataCell 0)) = reported)
    (tag : s.nr 63 = 1) :
    bernsteinReplayExitTicks s = 6+(12*bits+46+7*(3*reported+1)) := by
  obtain ⟨sameWidth,sameFloor,backup,_,_⟩ := saved
  have atZero : s.nm (contextAddress bits (2^bits-1) (floor+childDataCell 0)) = reported := by
    have copied := backup 0 (by omega)
    simpa [initialReportCell,width,offset,rows] using copied
  rw [bernsteinReplayExitTicks,if_neg (by omega),sameWidth,sameFloor,width,offset,atZero]

theorem bernsteinInitialized_first_budget
    {C K n m d regs dispatchLimit rows native physical : ℕ} {ε sizeRate nativeRate : ℝ}
    (sparseComplement : 2 ≤ m) (dense : n < m) (positive : 0 < ε) (small : ε ≤ 1)
    (nonnegative : 0 ≤ nativeRate)
    (reported : (rows : ℝ) ≤ (C : ℝ)*(schedulerConductance K m)⁻¹*(n+m+1)*logCapacity n^5)
    (source : (native : ℝ) ≤ (C : ℝ)*(schedulerConductance K m)⁻¹*(n+m+1)*logCapacity n^5)
    (steps : let bits := (d+1)*capacityBits m
      let rate := ⌈nativeRate*logCapacity m^88*ε⁻¹^4⌉₊
      physical ≤ (1024*(regs+1)*(bits+1)^2*(rate+1)+512*(regs+1)*(bits+1))*(rows+native+n+m+1)) :
    let κ := ⌈(K : ℝ)*capacityLogFactor^4⌉₊
    let workRate := 131072*(regs+dispatchLimit+1 : ℕ)*((d+1 : ℝ)*capacityLogFactor+1)^2*(nativeRate+2)
    (physical : ℝ) ≤ initBudget
      (bernsteinResourceBounds C K sizeRate (workRate*(2*(C : ℝ)*κ+1)) workRate ((C : ℝ)*κ^3) 99 90) n m ε := by
  let κ := ⌈(K : ℝ)*capacityLogFactor^4⌉₊
  let workRate := 131072*(regs+dispatchLimit+1 : ℕ)*((d+1 : ℝ)*capacityLogFactor+1)^2*(nativeRate+2)
  have conductance := bernsteinConductance_inverse_bound K m
  have logBound := schedulerLogCapacity_mono dense.le
  have logNonneg : 0 ≤ logCapacity n := by
    unfold logCapacity
    have lower : (1 : ℝ) ≤ (max 2 n : ℕ) := by exact_mod_cast (show 1 ≤ max 2 n by omega)
    linarith [Real.log_nonneg lower]
  have sourceRate : (C : ℝ)*(schedulerConductance K m)⁻¹*(n+m+1)*logCapacity n^5 ≤
      ((C : ℝ)*κ)*(n+m+1)*logCapacity m^9 := by
    calc
      _ ≤ (C : ℝ)*((κ : ℝ)*logCapacity m^4)*(n+m+1)*logCapacity m^5 := by gcongr
      _ = _ := by ring
  have cost := bernsteinScheduler_startup_rate d regs dispatchLimit m nativeRate ε nonnegative positive small sparseComplement
  have hRate : 0 ≤ workRate := by unfold workRate; positivity
  change (physical : ℝ) ≤ initBudget
    (bernsteinResourceBounds C K sizeRate (workRate*(2*(C : ℝ)*κ+1)) workRate ((C : ℝ)*κ^3) 99 90) n m ε
  rw [show 2*(C : ℝ)*κ = 2*((C : ℝ)*κ) by ring]
  apply bernsteinResourceBounds_init C K sizeRate workRate ((C : ℝ)*κ^3) ε workRate ((C : ℝ)*κ)
    hRate (by positivity) positive small 90 90 n m rows native physical (reported.trans sourceRate) (source.trans sourceRate)
  let bits := (d+1)*capacityBits m
  let rate := ⌈nativeRate*logCapacity m^88*ε⁻¹^4⌉₊
  let machineRate : ℕ := 1024*(regs+1)*(bits+1)^2*(rate+1)+512*(regs+1)*(bits+1)
  have physicalBound : (physical : ℝ) ≤ (machineRate : ℝ)*(rows+native+n+m+1) := by
    exact_mod_cast steps
  have total := physicalBound.trans (mul_le_mul_of_nonneg_right cost (by positivity))
  simpa only [workRate,add_assoc] using total

theorem bernstein59_first_publication_budget
    {C K n m d regs dispatchLimit inputEdges rawRows rebased native prep normalizer replay exit publicWork : ℕ}
    {ε sizeRate nativeRate : ℝ}
    (capacity : 2 ≤ m) (dense : n < m) (positive : 0 < n)
    (accuracy : 0 < ε) (accuracySmall : ε ≤ 1) (nativeNonneg : 0 ≤ nativeRate)
    (graphCapacity : inputEdges ≤ m)
    (rebasing : rebased ≤ rawRows)
    (reported : (rawRows : ℝ) ≤ (C : ℝ)*(schedulerConductance K m)⁻¹*(n+m+1)*logCapacity n^5)
    (source : (native : ℝ) ≤ (C : ℝ)*(schedulerConductance K m)⁻¹*(n+m+1)*logCapacity n^5)
    (basePositive : 0 < capacityBits m) :
    let bits := (d+1)*capacityBits m
    let rate := ⌈nativeRate*logCapacity m^88*ε⁻¹^4⌉₊
    let activation := 1024*(regs+1)*(bits+1)^2*(rate+1)
    prep ≤ (5*capacityBits m+28+(d+4+(4*bits+6)+8))+(64+8*bits+26*inputEdges)+
      (4*bits+18)*native+2+(regs*(4*bits+11)+24+(2*(4*bits+6)+8)+3)+2+normalizer →
    normalizer ≤ 4*bits+24+7*(3*rawRows+1)+((8*bits+54)*rawRows+2)+
      7+((8*bits+60)*rawRows+2)+7 →
    replay ≤ (28*bits+158)*rebased+(8*bits+25)+activation*rebased →
    exit ≤ 6+(12*bits+46+7*(3*rawRows+1)) →
    publicWork ≤ prep+replay+exit+1 →
    let kappa := ⌈(K : ℝ)*capacityLogFactor^4⌉₊
    let workRate := 131072*(regs+dispatchLimit+1 : ℕ)*((d+1 : ℝ)*capacityLogFactor+1)^2*(nativeRate+2)
    (publicWork : ℝ) ≤ initBudget
      (bernsteinResourceBounds C K sizeRate (workRate*(2*(C : ℝ)*kappa+1)) workRate ((C : ℝ)*kappa^3) 99 90)
      n m ε := by
  dsimp only
  intro initial normalize run restore publication
  have total := bernsteinInitialized_firstWork (d := d) (baseBits := capacityBits m)
    (n := n) (m := m) (regs := regs) rfl basePositive positive graphCapacity rebasing initial
    normalize run restore publication
  exact bernsteinInitialized_first_budget (d := d) (regs := regs) (dispatchLimit := dispatchLimit)
    capacity dense accuracy accuracySmall nativeNonneg reported source total

theorem bernsteinBirth_array_room {n m inputEdges bits established consumed ceiling : ℕ}
    {s : ArithmeticState} {parents : List ℕ} {edges : Graph}
    (dense : n < m) (cap : inputEdges ≤ m) (width : m < 2^bits) (enough : 2 ≤ 2^bits)
    (old : s.nr 58 ≤ 18*2^bits+childInputCells n inputEdges+4*(established+consumed))
    (paid : established+consumed+pieceEditRecords (.create 0 parents edges) ≤ ceiling)
    (space : ceiling ≤ 2^bits) :
    s.nr 58+childInputCells parents.length edges.length ≤ 32*2^bits := by
  unfold childInputCells at old ⊢
  simp [pieceEditRecords] at paid
  omega

theorem BernsteinReplayReach.advance_child_visit
    {P : OnlineProgram} {slots entry n m T time mount callback lo hi ticks selected : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {full unread : Fin (slots+1) → BucketTape}
    {s : InteractionState}
    (reach : BernsteinReplayReach P slots entry n m T ε G S full time s unread)
    {callbackEnd : ℕ}
    (visit : SchedulerChildVisit P
      (fun i => ((bernsteinRoutedStep slots P n m T ε G S)^[i] (s,unread)).1)
      mount callback lo hi selected ticks callbackEnd)
    (prepare : BernsteinQuiet P slots n m T ε G S (s,unread) mount [entry])
    (callbackPast : entry < callback)
    (context : ∀ i, mount ≤ i → i < visit.index →
      ((bernsteinRoutedStep slots P n m T ε G S)^[i] (s,unread)).1.machine.nr 1 = selected)
    (selectedFits : selected < slots+1)
    (allocation : s.machine.nr 59 ≤
      ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)).1.machine.nr 59)
    (issued : selected < ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)).1.machine.nr 59) :
    let t := (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)
    BernsteinReplayReach P slots entry n m T ε G S full (ticks+time) t.1 t.2 ∧
      ∀ j : Fin (slots+1), j.val ≠ selected → t.2 j = unread j := by
  let step := bernsteinRoutedStep slots P n m T ε G S
  have usesSelected (i : ℕ) (before : i < ticks) :
      let q := (step^[i] (s,unread)).1
      q.machine.pc = entry ∨ q ∈ schedulerDrawStates P → q.machine.nr 1 = selected := by
    dsimp only
    intro hit
    by_cases settingUp : i < mount
    · rcases hit with pc | read
      · exact (prepare.avoid i settingUp (List.mem_singleton.mpr pc)).elim
      · exact (prepare.no_draw i settingUp read).elim
    by_cases inside : i < visit.index
    · exact context i (by omega) inside
    obtain ⟨above,_,quiet,_⟩ := visit.callbackWindow i (by omega) before
    rcases hit with pc | read
    · exact (ne_of_gt (callbackPast.trans_le above) pc).elim
    · exact (quiet read).elim
  refine ⟨reach.advance (ticks := ticks) allocation (fun i hi hit => (usesSelected i hi hit).trans_lt issued),?_⟩
  intro j different
  apply bernsteinRouted_preserves_other_slot j
  intro i hi
  dsimp only
  intro draw same
  have active := congrArg Fin.val same
  have selectedAt := usesSelected i hi (Or.inr draw)
  change ((bernsteinRoutedStep slots P n m T ε G S)^[i] (s,unread)).1.machine.nr 1 = selected at selectedAt
  simp [schedulerActiveSlot,selectedAt,show selected ≤ slots by omega] at active
  exact different active.symm

set_option linter.defProp false in
private abbrev SchedulerEraseMountTrace.routed := @scheduler_mounted_edit_specifications.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev BernsteinQuiet.raw_history := @scheduler_quiet_control_specifications.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev BernsteinCheckpointTime.extend := @scheduler_quiet_control_specifications.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev BernsteinReplayEdits.create_fresh := @scheduler_replay_invariant_specifications.2.2.1

set_option linter.defProp false in
private abbrev BernsteinReplayEdits.erase_present := @scheduler_replay_invariant_specifications.2.1

set_option linter.defProp false in
private abbrev BernsteinRootReservation.occupied_le := @scheduler_source_checkpoint_specifications.2.2.1

set_option linter.defProp false in
private abbrev BernsteinSourceYield.resume := @scheduler_source_checkpoint_specifications.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev BernsteinLifetimeCost.erase := @scheduler_lifetime_accounting_specifications.2.1

set_option linter.defProp false in
private abbrev SchedulerFrameAccounts.erase_at_entries := @scheduler_lifetime_accounting_specifications.2.2.2.2.2

set_option linter.defProp false in
private abbrev BernsteinSamplerArena.outside_other_update := @scheduler_sampler_geometry_specifications.2.1

set_option linter.defProp false in
private abbrev BernsteinSamplerInput.transport_ranges := @scheduler_sampler_geometry_specifications.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev BernsteinSamplerInput.transport_region := @scheduler_sampler_geometry_specifications.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev BernsteinSlotObservation.advance_other := @scheduler_slot_observation_specifications.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev BernsteinSamplerArchive.output_rows := @scheduler_sampler_archive_specifications.2.2.2.1

set_option linter.defProp false in
private abbrev BernsteinSlotObservation.resume_anchor := @scheduler_resume_delivery_specifications.2.2.2.1

set_option linter.defProp false in
private abbrev BernsteinPublicCheckpoint.update_allocation := @scheduler_public_checkpoint_specifications.2.2.2.2.1

set_option linter.defProp false in
private abbrev BernsteinSamplerArchive.native_transcript := @scheduler_visit_observation_specifications.2.2.2.2.1

set_option linter.defProp false in
private abbrev SchedulerLiveLedger.rows_bound := @scheduler_ledger_invariant_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxHeartbeats 3000000 in
private theorem bernstein59_installed_initial : Bernstein59InstalledPhase (some false) := by
  intro h c decomposer C K hc hC hK kappa exponent d confidence
  intro samplingK samplingPositive sizeRate nativeRate sizePositive nativePositive rates
  intro child entry regs targets coord loc rate B n m T ε G S hn dense ep small valid cap weight unit horizon measurable
  intro slots root φ η A program full clean sourceGood childGood
  intro pieceEntry strength samplerBounds maxBirth limit bits floor rootStrategy authority rootRate birthRate eraseRate carry
  let callbackRate := 2048*(regs.length+targets.length+1)*(bits+1)^2
  let virtualRate := ⌈nativeRate*logCapacity m^88*ε⁻¹^4⌉₊
  let Authorized := bernsteinSamplerAuthority program slots coord loc.child loc.resume n m T ε G S full
  let Lifetime {children : List PieceBatch} {q : ArithmeticState} (ledger : SchedulerLiveLedger regs children q) :=
    fun accounts => BernsteinLifetimeAccounts ledger accounts strength maxBirth callbackRate samplerBounds η Authorized
  have sameAuthority {slot : ℕ} {s₁ s₂ : Strategy} {t₁ t₂ : BucketTape}
      (x : Authorized slot s₁ t₁) (y : Authorized slot s₂ t₂) : s₁ = s₂ ∧ t₁ = t₂ := by
    obtain ⟨fit,hStrategy,hTape⟩ := x
    obtain ⟨fit',hStrategy',hTape'⟩ := y
    exact ⟨hStrategy.trans hStrategy'.symm,hTape.trans hTape'.symm⟩
  have rootSlot : 1 ≤ slots := Nat.le_of_lt_succ root.isLt
  let gate := (bernsteinSchedulerProgram C K samplingK d decomposer true).length
  let normalize := gate+4
  let restore := normalize+(schedulerInitialReportCode normalize loc.prepass).length
  let ω : BucketTape := fun _ => 0
  have mTwo : 2 ≤ m := by omega
  have exponentPositive : 0 < exponent := by
    dsimp [exponent]
    omega
  have twoFits : 2 ≤ maxBirth := by
    change 2 ≤ (max 2 m)^exponent
    calc
      2 ≤ max 2 m := le_max_left _ _
      _ = (max 2 m)^1 := (pow_one _).symm
      _ ≤ (max 2 m)^exponent := Nat.pow_le_pow_right (by omega) exponentPositive
  obtain ⟨arenaSlots,arenaWidth,arenaPacked,_,_⟩ := scheduler_ledger_arena m exponent mTwo
  have slotReserve : limit ≤ slots := by
    simpa [limit,maxBirth,slots,bernsteinSlotCount,d,max_eq_right mTwo] using arenaSlots
  have widthRoom : maxBirth ≤ 2^bits := by
    simpa [maxBirth,bits,d,max_eq_right mTwo] using arenaWidth
  have packed : 3*(limit*maxBirth+1) < 8*2^bits := by
    simpa [limit,maxBirth,bits,d,max_eq_right mTwo] using arenaPacked
  have rootFits : 1 < 2^bits := twoFits.trans widthRoom
  have basePositive : 0 < capacityBits m := by
    unfold capacityBits
    simp [show m ≠ 0 by omega]
  have strengthPositive : 0 < (strength : ℝ) := by
    dsimp [strength]
    rw [max_eq_right mTwo]
    have : 0 < samplingK := samplingPositive
    positivity
  have samplerPositive : PositiveBounds samplerBounds := by
    refine ⟨?_,?_,?_⟩ <;> dsimp [samplerBounds,RAMImplementation.sampledTransferBounds] <;> positivity
  have tapeRoom : limit ≤ slots+1 := slotReserve.trans (Nat.le_succ _)
  have nonnegative : 0 ≤ ε*φ^5/(2*(C : ℝ)^2) := by dsimp [φ]; unfold schedulerConductance; positivity
  have seed : (true,2000) ∈ regs := by
    simp [regs,schedulerRegisters,switchRegisters_strength_mem]
  have tracked : ∀ r ∈ switchRegisters [] child, r ∈ regs := by
    intro r member
    have covered : r ∈ switchRegisters decomposer child := by
      simp only [switchRegisters,List.mem_eraseDups,List.nil_append] at member ⊢
      rw [List.filterMap_append]
      exact List.mem_append_right _ member
    simp [regs,schedulerRegisters,switchRegisters_le_withStrength decomposer child r covered]
  have uniform : ∀ labels birth, birth ≤ maxBirth →
      sizeBudget samplerBounds labels birth η ≤ A*labels := by
    intro labels birth birthFit
    exact (rates labels m birth (max_le twoFits birthFit) ε ep).1
  have coordinate := bernsteinInitializedScheduler_coordinator_blocks C K samplingK d decomposer
  have reportGates := bernsteinInitializedScheduler_initial_blocks C K samplingK d decomposer
  have views := bernsteinInitializedScheduler_child_views C K samplingK d decomposer
  obtain ⟨rootCallback,retireBlock,eraseBlock,birthBlock,publishBlock,parkBlock,resumeBlock,scanBlock,replayBlock⟩ := coordinate
  obtain ⟨updateGate,exitGate,normalizer,restoreBlock⟩ := reportGates
  obtain ⟨rootView,childView⟩ := views
  obtain ⟨rootTail,rootProgram⟩ := rootView
  obtain ⟨rootPre,rootPost,rootPC',rootLayout⟩ := rootCallback
  obtain ⟨scanPre,scanPost,scanPC,scanLayout⟩ := scanBlock
  obtain ⟨replayPre,replayPost,replayPC,replayLayout⟩ := replayBlock
  obtain ⟨retirePre,retirePost,retirePC,retireLayout⟩ := retireBlock
  obtain ⟨birthPre,birthPost,birthPC,birthLayout⟩ := birthBlock
  obtain ⟨erasePre,erasePost,erasePC,eraseLayout⟩ := eraseBlock
  obtain ⟨parkPre,parkPost,parkPC,parkLayout⟩ := parkBlock
  obtain ⟨childLead,childTail,childEntry,childProgram⟩ := childView
  change childLead.length = pieceEntry at childEntry
  obtain ⟨publishPre,publishPost,publishPC,publishLayout⟩ := publishBlock
  obtain ⟨gatePre,gatePost,gatePC,gateLayout⟩ := exitGate
  obtain ⟨restorePre,restorePost,restorePC,restoreLayout⟩ := restoreBlock
  change parkPre.length = loc.child at parkPC
  change scanPre.length = loc.prepass at scanPC
  have scanShape : program = scanPre++
      (schedulerFramePrepassCode scanPre.length retirePre.length replayPre.length).map .core++scanPost := by
    simpa only [scanPC,retirePC,replayPC] using scanLayout
  have retireShape : program = retirePre++schedulerRetireCode retirePre.length scanPre.length++retirePost := by
    simpa only [retirePC,scanPC] using retireLayout
  have replayShape : program = replayPre++
      (schedulerFrameReplayCode replayPre.length gatePre.length erasePre.length birthPre.length).map .core++replayPost := by
    simpa only [replayPC,gatePC,erasePC,birthPC] using replayLayout
  have launchShape : program =
      birthPre++schedulerBirthLaunchCode birthPre.length pieceEntry regs++birthPost := by
    simpa only [birthPC] using birthLayout
  have reconcilePosition : loc.reconcile = loc.child+14*regs.length+24 := by
    simp [loc,schedulerCoordinatorLocations,schedulerParkCode_length,Nat.add_assoc]
  have parkShape : program = parkPre++(schedulerParkCode parkPre.length regs).map .core++
        (schedulerReconcileCode (parkPre.length+14*regs.length+24) replayPre.length).map .core++parkPost := by
    change program = parkPre++((schedulerParkCode loc.child regs).map .core++
      (schedulerReconcileCode loc.reconcile loc.replay).map .core)++parkPost at parkLayout
    rw [reconcilePosition,← parkPC,← replayPC] at parkLayout
    simpa only [List.append_assoc] using parkLayout
  have parkPast : pieceEntry < loc.child := by
    dsimp [loc,schedulerCoordinatorLocations,coord,pieceEntry,schedulerBodyLength]
    omega
  have gateShape : program = gatePre++[.core (.natConst 8 1),
      .core (.natBranch 63 8 restorePre.length publishPre.length)]++gatePost := by
    simpa only [restorePC,publishPC] using gateLayout
  have restoreShape : program = restorePre++
      (schedulerInitialRestoreCode restorePre.length publishPre.length).map .core++restorePost := by
    simpa only [restorePC,publishPC] using restoreLayout
  have publishShape : program = publishPre++schedulerPublishCode publishPre.length loc.resume regs++publishPost := by
    simpa only [publishPC] using publishLayout
  have scanAbove : pieceEntry+1 ≤ scanPre.length := by
    rw [scanPC]
    dsimp [loc,schedulerCoordinatorLocations,coord,pieceEntry,schedulerBodyLength]
    omega
  have retireAbove : pieceEntry+1 ≤ retirePre.length := by
    rw [retirePC]
    dsimp [loc,schedulerCoordinatorLocations,coord,pieceEntry,schedulerBodyLength]
    omega
  have replayAbove : pieceEntry+1 ≤ replayPre.length := by
    rw [replayPC]
    dsimp [loc,schedulerCoordinatorLocations,coord,pieceEntry,schedulerBodyLength]
    omega
  let «protected» := [coord,loc.child,loc.resume]
  have resumeNonempty (pc : ℕ) (addresses : List ℕ) :
      0 < (resumeDispatchCode pc addresses).length := by
    cases addresses <;> simp [resumeDispatchCode]
  have callbackBeforeScan : coord < loc.prepass ∧ loc.child < loc.prepass ∧ loc.resume < loc.prepass := by
    have dispatchPositive := resumeNonempty loc.resume targets
    change 0 < (resumeDispatchCode _ targets).length at dispatchPositive
    dsimp [loc,schedulerCoordinatorLocations] at dispatchPositive ⊢
    omega
  have callbackBeforeRetire : coord < loc.retire := by
    have nonempty : 0 < (schedulerDecompositionCallback 0 0 regs).length := by
      simp [schedulerDecompositionCallback] <;> omega
    change coord < coord+(schedulerDecompositionCallback 0 0 regs).length+
      (schedulerEditDispatchCode 0 0 0 0 0).length
    omega
  have retireEnds : retirePre.length+(schedulerRetireCode retirePre.length scanPre.length).length = loc.erase := by
    have width := schedulerRetireHandler.size retirePre.length scanPre.length
    change (schedulerRetireCode retirePre.length scanPre.length).length = schedulerRetireHandler.words at width
    rw [width,retirePC]
    rfl
  have retireBeforeCallbacks : loc.erase ≤ loc.child ∧ loc.erase ≤ loc.resume := by
    dsimp [loc,schedulerCoordinatorLocations]
    omega
  have protection : BernsteinCoordinatorProtection «protected»
      scanPre.length (schedulerFramePrepassCode scanPre.length retirePre.length replayPre.length).length
      retirePre.length (schedulerRetireCode retirePre.length scanPre.length).length
      replayPre.length (schedulerFrameReplayCode replayPre.length gatePre.length erasePre.length birthPre.length).length := by
    constructor
    · intro pc member
      simp only [«protected»,List.mem_cons,List.not_mem_nil,or_false] at member
      rw [scanPC]
      rcases member with rfl|rfl|rfl
      · exact Or.inl callbackBeforeScan.1
      · exact Or.inl callbackBeforeScan.2.1
      · exact Or.inl callbackBeforeScan.2.2
    · intro pc member
      simp only [«protected»,List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl|rfl|rfl
      · exact Or.inl (by rwa [retirePC])
      · exact Or.inr (by simpa only [retireEnds] using retireBeforeCallbacks.1)
      · exact Or.inr (by simpa only [retireEnds] using retireBeforeCallbacks.2)
    · intro pc member
      have scanBeforeReplay : loc.prepass ≤ loc.replay := by
        dsimp [loc,schedulerCoordinatorLocations]
        omega
      simp only [«protected»,List.mem_cons,List.not_mem_nil,or_false] at member
      rw [replayPC]
      rcases member with rfl|rfl|rfl
      · exact Or.inl (callbackBeforeScan.1.trans_le scanBeforeReplay)
      · exact Or.inl (callbackBeforeScan.2.1.trans_le scanBeforeReplay)
      · exact Or.inl (callbackBeforeScan.2.2.trans_le scanBeforeReplay)
  have rootNativeEnd : schedulerChildEntry entry decomposer decomposer.length ≤ coord := by
    simp [schedulerChildEntry,coord,pieceEntry,schedulerBodyLength] <;> omega
  have rootBeforeChild : coord < loc.child := by
    have earlier : coord < loc.retire := callbackBeforeRetire
    dsimp [loc,schedulerCoordinatorLocations] at earlier ⊢
    omega
  have childBeforeResume : loc.child ≤ loc.resume := by
    dsimp [loc,schedulerCoordinatorLocations]
    omega
  have nativeBeforeRoot : schedulerChildEntry pieceEntry child child.length ≤ coord := by
    change schedulerChildEntry pieceEntry child child.length ≤ pieceEntry+schedulerBodyLength child
    simp [schedulerChildEntry,schedulerBodyLength] <;> omega
  have nativeBeforeChild := nativeBeforeRoot.trans rootBeforeChild.le
  have nativeBeforeResume := nativeBeforeChild.trans childBeforeResume
  have callbackEnd : schedulerCallbackEnd parkPre.length replayPre.length regs = loc.resume := by
    calc
      schedulerCallbackEnd parkPre.length replayPre.length regs =
          loc.child+14*regs.length+24+330 := by
        rw [parkPC]
        simp only [schedulerCallbackEnd,schedulerParkCode_length,schedulerReconcileCode_length]
        omega
      _ = loc.reconcile+330 := congrArg (·+330) reconcilePosition.symm
      _ = loc.resume := rfl
  have birthEnds : birthPre.length+(schedulerBirthLaunchCode birthPre.length pieceEntry regs).length = loc.publish := by
    rw [birthPC,schedulerBirthLaunch_size]
    rfl
  have birthAfterRoot : coord < birthPre.length := by
    rw [birthPC]
    change coord < loc.retire+schedulerRetireHandler.words+(schedulerEraseCode 0 0 regs).length
    exact callbackBeforeRetire.trans_le (by omega)
  have birthBeforeCallbacks : loc.publish ≤ loc.child ∧ loc.publish ≤ loc.resume := by
    dsimp [loc,schedulerCoordinatorLocations]
    omega
  have resumeWithinProgram : loc.resume < gate := by
    obtain ⟨prefixCode,_,_,_,len,_,_,layout,_,_⟩ :=
      scheduledUnweightedProgram_passes_split C K samplingK d decomposer child regs
        schedulerRetireHandler schedulerReconcileHandler
    change prefixCode.length = loc.prepass at len
    change bernsteinSchedulerProgram C K samplingK d decomposer true = _ at layout
    have prepassWithin : loc.prepass ≤ gate := by
      dsimp only [gate]
      rw [layout,List.length_append,List.length_append,len]
      omega
    exact callbackBeforeScan.2.2.trans_le prepassWithin
  have publishBetween : coord < loc.publish ∧ loc.publish < loc.child := by
    have earlier : coord < loc.retire := callbackBeforeRetire
    have nonemptyPublish : 0 < (schedulerPublishCode 0 0 regs).length := by
      simp [schedulerPublishCode]
    dsimp [loc,schedulerCoordinatorLocations] at earlier ⊢
    omega
  let publicationProtected := pieceEntry :: «protected»
  have pieceBeforeCoord : pieceEntry < coord := by
    dsimp only [coord,pieceEntry,schedulerBodyLength]
    omega
  have protectedBeforeGate (pc : ℕ) (member : pc ∈ publicationProtected) : pc < gate := by
    have childBeforeGate := childBeforeResume.trans_lt resumeWithinProgram
    have coordBeforeGate := rootBeforeChild.trans childBeforeGate
    simp only [publicationProtected,«protected»,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl|rfl
    · exact pieceBeforeCoord.trans coordBeforeGate
    · exact coordBeforeGate
    · exact childBeforeGate
    · exact resumeWithinProgram
  have publicationQuiet {q : InteractionState} {tapes : Fin (slots+1) → BucketTape} {childPC : ℕ}
      (ready : BernsteinReplayExit replayPre.length regs C φ ε A samplerBounds bits floor slots n m
        maxBirth strength childPC q tapes authority) :
      BernsteinQuiet program slots n m T ε G S (q,tapes) (bernsteinReplayExitTicks q.machine+1)
        publicationProtected := by
    apply ready.publication_quiet_at ω replayShape gateShape restoreShape publishShape publicationProtected
    · intro pc member
      rcases List.mem_cons.mp member with rfl|blocked
      · exact Or.inl (by omega)
      · exact protection.replay pc blocked
    · intro pc member
      rw [gatePC]
      have below := protectedBeforeGate pc member
      exact Or.inl (by omega)
    · intro pc member
      rw [restorePC]
      have below := protectedBeforeGate pc member
      have gateBeforeRestore : gate ≤ restore := by dsimp [restore,normalize]; omega
      exact Or.inl (below.trans_le gateBeforeRestore)
    · rw [publishPC]
      intro member
      have beforePiece := pieceBeforeCoord.trans publishBetween.1
      have beforeResume := publishBetween.2.trans_le childBeforeResume
      simp only [publicationProtected,«protected»,List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with hit|hit|hit|hit
      · exact (ne_of_gt beforePiece) hit
      · exact (ne_of_gt publishBetween.1) hit
      · exact (ne_of_lt publishBetween.2) hit
      · exact (ne_of_lt beforeResume) hit
  have birthAbove : pieceEntry+1 ≤ birthPre.length := by
    rw [birthPC]
    dsimp [loc,schedulerCoordinatorLocations,coord,pieceEntry,schedulerBodyLength]
    omega
  have samplingCost (labels birth : ℕ) (room : max 2 birth ≤ (max 2 m)^exponent) :=
    (rates labels m birth room ε ep).2.1
  have epsSmall : ε ≤ 1 := by linarith
  have widthPositive : 0 < bits := Nat.mul_pos (Nat.succ_pos d) basePositive
  have rateBound : ((rootRate+256*(bits+1)+max birthRate (2*eraseRate) : ℕ) : ℝ) ≤
      rate*logCapacity m^90*ε⁻¹^4 := by
    apply (bernsteinScheduler_rate_domination d regs.length targets.length m nativeRate ε
      nativePositive.le ep epsSmall mTwo).trans
    dsimp only [rate]
    have logNonnegative : 0 ≤ logCapacity m := by
      unfold logCapacity
      have base : (1 : ℝ) ≤ ((max 2 m : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ max 2 m by omega)
      linarith [Real.log_nonneg base]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg (inv_nonneg.mpr ep.le) _)
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg logNonnegative _)
    apply mul_le_mul_of_nonneg_right _ (add_nonneg nativePositive.le (by norm_num))
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    norm_num
  have restoredMarks {q : InteractionState} {t : ArithmeticState} {rows : Graph} {childPC : ℕ}
      {batches : List PieceBatch}
      (cursor : SchedulerPassInvariant regs replayPre.length childPC bits 1 floor rows ⟨0,fun _ => 0,batches⟩ [] q)
      (frame : SchedulerRootRestoreFrame q.machine t) :
      ∀ key, t.nm (frameRemovalAddress bits floor key) = 0 := by
    intro key
    have unchanged := (frame.banks 0 (by positivity) (by decide) (8*key+7)).1
    rw [cursor.cursor.width,cursor.cursor.offset] at unchanged
    have mark := cursor.table key
    have memory : t.nm (frameRemovalAddress bits floor key) = q.machine.nm (frameRemovalAddress bits floor key) := by
      simpa only [contextBankView,frameRemovalAddress,Nat.add_assoc] using unchanged
    exact memory.trans mark
  have arenaRows : ∀ rows : ℕ, (rows : ℝ) ≤ C*φ⁻¹*(n+m+1)*logCapacity n^5 →
      limit+rows+2 ≤ 2^bits := by
    intro rows reported
    have fits := bernsteinInitialized_initialArena C K h n m T dense mTwo hK horizon rows reported
    change m^exponent+2+rows+2 ≤ 2^bits at fits
    simpa [limit,maxBirth,max_eq_right mTwo] using fits
  have nativeGood : SuccessfulDecomposition decomposer C φ n m T G rootStrategy
      (full ⟨1,by omega⟩) := by
    have selected : root = ⟨1,by omega⟩ := by apply Fin.ext; rfl
    simpa only [rootStrategy,selected] using sourceGood
  have setup := bernstein59_boot_to_first_pass (authority := authority) C K samplingK d n m T slots
    limit strength maxBirth decomposer ε η samplerBounds G S rootStrategy ω full rootSlot hn dense
    cap unit (by dsimp [limit]; omega) (by dsimp only [strength]; rw [max_eq_right mTwo]) rfl nativeGood arenaRows
  obtain ⟨arrival,childPC,nativeTicks,pieces,first,origin,parked,normalTicks,ready,atPrepass,kept,memory,
    archive,empty,graph,sourceYield,firstGraph,parkedGraph,decomposition,continuation,decoded,editsValid,related,rootOutput,work,
    normalization,recordCost,nativeBudget,reportBudget,savedRows,unallocated,inputCursor,rootTape,bootScope,rootObserved,
    bootCalibration⟩ := setup
  obtain ⟨nativeYield,nativeTick⟩ := sourceYield
  obtain ⟨sourceTail⟩ := continuation
  have rowsFit : first.H.length ≤ maxBirth := by
    simpa [maxBirth,max_eq_right mTwo] using
      bernsteinInitialized_initialRows C K h n m T dense mTwo hK horizon first.H.length reportBudget
  have birthsFit : _ := (creation_count_le_edit_records (initialSamplerEdits pieces)).trans
    (recordCost.trans rowsFit)
  let step := bernsteinRoutedStep slots program n m T ε G S
  let boot := step^[arrival] (({G := G} : InteractionState),full)
  let rows := readOutput (activeChildState boot.1.machine childPC)
  change boot.1.machine.nr 59 = 2 at unallocated
  change boot.1.machine.nr 58 = 18*2^bits+childInputCells n G.length at inputCursor
  have available : boot.1.machine.nr 59+(initialSamplerEdits pieces).countP PieceEdit.creates ≤ limit := by
    rw [unallocated]
    dsimp [limit]
    omega
  have inputValid : ValidGraph n boot.1.G := by rw [graph]; exact valid
  have inputCapacity : boot.1.G.length ≤ m := by rw [graph]; exact cap
  have inputUnit : UnweightedInput boot.1.G := by rw [graph]; exact unit
  have inputDecomp : ValidDecomposition C φ n m boot.1.G (pieces.map PieceBatch.checkpoint) := by
    rwa [graph,← firstGraph]
  have bootEvidence := kept
  obtain ⟨_,⟨bootParked⟩⟩ := bootEvidence
  let ObserveFirst (q : InteractionState) {children : List PieceBatch}
      (ledger : SchedulerLiveLedger regs children q.machine) (unread : Fin (slots+1) → BucketTape) : Prop :=
    BernsteinPublicObservations program slots coord loc.child loc.resume n m T ε G S full
      q ledger unread root parked.history ∧ BernsteinSamplerGeometry child pieceEntry bits floor limit maxBirth η ledger ∧
      Nonempty (BernsteinSamplerArena floor bootParked.saved.buffer ledger) ∧
      BernsteinReplayCalibrated bits floor strength q.machine
  have observeBoot : ObserveFirst boot.1 ready.pieces boot.2 := by
    obtain ⟨children,time⟩ := BernsteinLedgerObservation.boot_at
      (decomposition := coord) (piece := loc.child) (resume := loc.resume)
      ready.pieces (by rw [unallocated]) (by
      intro i bound
      dsimp only
      intro event
      have within : loc.resume < gate+4 := by omega
      have atRoot := bootScope coord rootNativeEnd (by omega) i bound
      have atChild := bootScope loc.child (rootNativeEnd.trans rootBeforeChild.le) (by omega) i bound
      have atResume := bootScope loc.resume (rootNativeEnd.trans (rootBeforeChild.le.trans childBeforeResume))
        within i bound
      rcases event with pause | draw | deliver
      · change _ = coord ∨ _ = loc.child at pause
        exact pause.elim (fun pc => atRoot (Or.inl pc)) (fun pc => atChild (Or.inl pc))
      · exact atRoot (Or.inr draw)
      · exact atResume (Or.inl deliver.2.2.1))
    refine ⟨⟨children,?_⟩,BernsteinSamplerGeometry.empty ready.pieces,
      ⟨BernsteinSamplerArena.empty ready.pieces bootParked.reservation⟩,bootCalibration⟩
    rw [time]
    simpa only [root,bernsteinRootSlot] using rootObserved
  let firstReady := SchedulerPassInvariant.relabel_entry ready scanPC.symm
  have normalized := bernstein59_run_first_pass (authority := authority) program decomposer
    scanPre scanPost replayPre replayPost retirePre retirePost regs entry pieceEntry gatePre.length
    erasePre.length birthPre.length childPC bits floor slots limit n m T strength maxBirth birthRate
    ε C φ A samplerBounds G rows S ω pieces boot.1 full boot.2 origin parked.machine arrival root
    scanShape retireShape replayShape scanAbove retireAbove replayAbove «protected» protection rootFits decoded editsValid
    firstReady archive memory available atPrepass inputValid inputCapacity inputUnit empty
    related inputDecomp (by rfl) rfl packed uniform ObserveFirst observeBoot
    (by
      intro q unread ticks before after prior t next known packedNow width offset descriptor draws frame survive window
      obtain ⟨geometry,arena⟩ := samplerMemory_administrative rfl width offset descriptor packedNow
        (bootParked.inputAbove 17 (by decide) (by decide)) frame known.2.1 known.2.2.1 survive
      refine ⟨BernsteinPublicObservations.administrative known.1 ω rfl draws frame.allocation.symm.le
        survive (fun i bound => (window i bound).2),geometry,arena,
        known.2.2.2.advance frame.calibration⟩) ⟨kept,rfl⟩
  obtain ⟨replayTicks,exit,exitRoot,exitPieces,exitSamplers,exitTime,exitEmpty,exitGraph,exitAllocation,
    ⟨exitKept,exitTape⟩,exitObserved,exitMemory,exitCredit,exitWork⟩ :=
    normalized (by
      intro scan key parents edges qRest q unread cursor member logical archived memory parked observed allocation survives records fits credit
      have born := logical.create_valid survives related inputDecomp
      have width : m < 2^bits := (installedBoundary_capacity_lt_two_pow_bits m).trans_le
        (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (Nat.le_mul_of_pos_left _ (by omega)))
      have arrayRoom : q.machine.nr 58+childInputCells parents.length edges.length ≤ floor :=
        bernsteinBirth_array_room (established := 0) (consumed := records) (ceiling := maxBirth)
          dense cap width rootFits (by rw [inputCursor] at credit; simpa only [Nat.zero_add] using credit)
          (by simpa [pieceEditRecords] using fits.trans (recordCost.trans rowsFit)) widthRoom
      have edgeCount : edges.length ≤ maxBirth := by
        have sizes := fits.trans (recordCost.trans rowsFit)
        simp only [pieceEditRecords] at sizes
        omega
      obtain ⟨birthTime,⟨prior⟩⟩ := parked.1
      have room : q.machine.nr 59 < limit := by
        simp [List.countP_cons,PieceEdit.creates] at allocation
        omega
      have childFits : q.machine.nr 59 < 2^bits := by
        have fits := memory.limitFits
        rw [cursor.cursor.width] at fits
        omega
      have calibration := observed.2.2.2
      have logBase : q.machine.nr 38 = ledgerLogAddress bits floor 0 := calibration.1
      have rootStride : q.machine.nr 61 = 2*2^bits := calibration.2.1
      have branch : q.machine.nm (frameRemovalAddress bits floor key) = 0 :=
        (schedulerReplay_live_unmarked cursor key (Or.inr ⟨parents,edges,rfl⟩)
          (congrArg FrameScanState.ranks logical.identity) survives).2
      let startupProtected := [pieceEntry,coord,loc.child,loc.resume]
      have beforeHeader : ∀ pc ∈ startupProtected, pc < replayPre.length ∨
          replayPre.length+(schedulerFrameReplayCode replayPre.length gatePre.length erasePre.length birthPre.length).length ≤ pc := by
        intro pc member
        rcases List.mem_cons.mp member with rfl|coordinator
        · exact Or.inl (by omega)
        · rcases protection.replay pc coordinator with before|after
          · exact Or.inl before
          · exact Or.inr after
      have beforeLaunch : ∀ pc ∈ startupProtected, pc < birthPre.length ∨
          birthPre.length+(schedulerBirthLaunchCode birthPre.length pieceEntry regs).length ≤ pc := by
        intro pc member
        simp only [startupProtected,List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl|rfl|rfl|rfl
        · exact Or.inl (by omega)
        · exact Or.inl birthAfterRoot
        · exact Or.inr (by simpa only [birthEnds] using birthBeforeCallbacks.1)
        · exact Or.inr (by simpa only [birthEnds] using birthBeforeCallbacks.2)
      have head := bernsteinReplay_birthHeader_quiet replayPre replayPost gatePre.length erasePre.length
        birthPre.length childPC bits 1 floor slots n m T ε G S ω rows key parents edges qRest q unread startupProtected
        cursor.cursor cursor.cursor.running branch arrayRoom beforeHeader
      dsimp only at head
      rw [← replayShape] at head
      have physical := schedulerRouted_of_no_draw slots program n m T ε G S q unread ω
        (4*bits+48) (head.1.raw_history ω)
      change (bernsteinRoutedStep slots program n m T ε G S)^[4*bits+48] (q,unread) = _ at physical
      have cover := bernsteinInitializedScheduler_register_cover C K samplingK d decomposer
      have supported := bernsteinRouted_registers_supported program regs slots n m T ε G S full
        cover (4*bits+48+birthTime) 0
      rw [Function.iterate_add_apply,prior.reach.position,physical] at supported
      have coefficient : ((onlineStep program n m 0 T ε G false S ω)^[4*bits+48] q).machine.rr 62 =
          (10000*strength : ℕ) :=
        (schedulerBirthHeader_calibration (ω := ω) replayShape cursor.cursor branch arrayRoom).samplerStrength.trans
          calibration.2.2
      have prepared := bernstein59_prepare_installed_birth program replayPre replayPost birthPre birthPost regs
        gatePre.length erasePre.length pieceEntry childPC bits floor slots n m T limit ε G rows S ω
        key parents edges qRest q unread startupProtected replayShape launchShape cursor.cursor cursor.cursor.running
        branch arrayRoom memory room logBase prior.parameters.registers.logStride beforeHeader beforeLaunch
        (by rw [physical]; exact supported) seed
      let nativeRateNat := ⌈nativeRate*logCapacity m^88*ε⁻¹^4⌉₊
      have initCharge := samplingCost parents.length edges.length (max_le twoFits edgeCount)
      have bornRun := bernstein59_birth_on_fresh_tape childLead childTail parkPre parkPost replayPre replayPost
        birthPre birthPost regs (rootCallback := coord) (callback := loc.child) (resume := loc.resume)
        (gate := gatePre.length) (erase := erasePre.length) (slots := slots) (n := n) (m := m) (T := T)
        (K := samplingK) (confidence := confidence) (ε := ε) (G := G) (S := S) (ω := ω)
        (full := full) (unread := unread) (time := birthTime)
        cursor logical memory survives nonnegative tracked seed
        arrayRoom room tapeRoom widthRoom edgeCount born.1 born.2 nativeRateNat
      dsimp only [bernstein59BirthSpec] at bornRun
      rw [← childProgram,childEntry] at bornRun
      obtain ⟨ticks,next,stored,mem,outputs,graph,work,issued,arrays,charged,
          selectedSlot,firstOrdinal,retained,counter,⟨visit⟩,reached',others,storedInput⟩ := bornRun
          logBase
          prior.parameters.registers.logStride
          rootStride
          prior.parameters.tolerance packed prior.parameters.registers.descriptor prior.parameters.inputBase
          archived samplerPositive initCharge replayShape
          launchShape parkShape parkPC parkPast
          supported coefficient
          prior.reach
          (by
            refine ⟨prepared.1.noread,?_⟩
            intro i bound
            dsimp only
            intro inside
            exact prepared.1.avoid i bound
              ((List.mem_singleton.mp inside).symm ▸ List.mem_cons_self))
          clean childGood
      have reached : BernsteinReplayReach program slots pieceEntry n m T ε G S full
          (ticks+birthTime) (step^[ticks] (q,unread)).1 (step^[ticks] (q,unread)).2 := reached'
      have rootSame := others root (by
        have allocated := memory.allocation.1
        change 1 ≠ q.machine.nr 59
        omega)
      obtain ⟨⟨observed,parkedRoot⟩,geometry,⟨arena⟩,calibration⟩ := observed
      let selected : Fin (slots+1) := ⟨q.machine.nr 59,room.trans_le tapeRoom⟩
      have oldBatches : ∀ b ∈ (advanceFrameReplay scan (.create key parents edges)).batches,
          b = initialPieceBatch (newPiece key parents edges) ∨ b ∈ scan.batches := by
        have rank : scan.ranks key = 0 := by
          rw [congrArg FrameScanState.ranks logical.identity,lastRemovalRank_eq_zero]
          simpa using survives
        intro b member
        simpa [advanceFrameReplay,advancePieceBatches,rank,or_comm] using member
      have selectedKey (b : PieceBatch) (member : b ∈ (advanceFrameReplay scan (.create key parents edges)).batches)
          (atSlot : next.pieces.slot b.start.key = selected.val) : b.start.key = key := by
        rcases oldBatches b member with rfl|prior
        · rfl
        · by_contra different
          have priorSlot := (cursor.pieces.allocated b prior).2
          rw [(retained b.start.key different).1] at atSlot
          exact (Nat.ne_of_lt priorSlot) atSlot
      have scope : BernsteinQuiet program slots n m T ε G S (q,unread)
          (4*bits+48+(((regs.length+1)*(4*bits+11)+4)+((12*bits+45)+(7*parents.length+26*edges.length+43))))
          «protected» := by
        refine ⟨prepared.1.noread,?_⟩
        intro i bound
        dsimp only
        intro hit
        exact prepared.1.avoid i bound (List.mem_cons_of_mem pieceEntry hit)
      have terminalPC := next.cursor.pc
      have returns : loc.child < (step^[ticks] (q,unread)).1.machine.pc := by
        rw [terminalPC,replayPC]
        have ordered : loc.prepass ≤ loc.replay := by dsimp [loc,schedulerCoordinatorLocations]; omega
        exact callbackBeforeScan.2.1.trans_le ordered
      have strict : visit.index < ticks := by
        by_contra! early
        have timeEq : visit.index = ticks := Nat.le_antisymm visit.beforeReturn early
        have callbackAt := visit.callbackPC
        rw [timeEq] at callbackAt
        exact (ne_of_gt returns) callbackAt
      have nativeContext := installedSampler_context childProgram childEntry
        visit.toSchedulerPrivateVisit visit.mountedSlot
      have birthObservation :
          ∃ continued : BernsteinLedgerObservation program slots coord loc.child loc.resume n m T ε G S full
            (step^[ticks] (q,unread)).1 next.pieces (step^[ticks] (q,unread)).2,
            continued.time = ticks+observed.time := by
        refine bernstein59_observe_birth observed selected rfl visit scope nativeBeforeRoot nativeBeforeChild
          rootBeforeChild nativeBeforeResume callbackEnd.le strict returns nativeContext next.pieces issued ?_ ?_ ?_ ?_
        · intro b member different
          rcases oldBatches b member with rfl|prior
          · exact (different selectedSlot).elim
          · have keyNe := logical.create_fresh b prior
            exact ⟨b,prior,(retained b.start.key keyNe).1,congrArg InteractionState.history (retained b.start.key keyNe).2⟩
        · intro b member assigned
          have same := selectedKey b member assigned
          have one : (next.pieces.paused b.start.key).outputs.length = 1 := by rwa [same]
          exact (stored.native_transcript b member selected assigned).1.trans one
        · intro b member assigned
          exact (stored.native_transcript b member selected assigned).2
        · intro b member assigned
          rw [selectedKey b member assigned]
          exact counter full _ (bernsteinMonitor_reached (decomposition := coord) (piece := loc.child)
            observed.position.reached).2
      have observedNext : ObserveFirst (step^[ticks] (q,unread)).1 next.pieces (step^[ticks] (q,unread)).2 := by
        obtain ⟨continued,time⟩ := birthObservation
        have onlyChild := SchedulerChildVisit.monitorScope selected visit scope rootBeforeChild nativeBeforeResume
          callbackEnd.le returns nativeContext
        have rootUnselected : selected ≠ root := by
          intro equal
          have values := congrArg Fin.val equal
          have nonRoot := memory.allocation.1
          change q.machine.nr 59 = 1 at values
          omega
        have rootStayed := parkedRoot.advance_other observed.position (ticks := ticks) (by
          intro i bound
          dsimp only
          intro event active
          have chosen := onlyChild.1 i bound (event.elim Or.inl (fun drew => Or.inr (Or.inl drew)))
          exact rootUnselected (chosen.symm.trans active)) (by
          intro i bound delivered
          exact onlyChild.2 i bound delivered.2.2.1)
        have retainedMemory (b : PieceBatch) (previous : b ∈ scan.batches)
            (member : b ∈ (advanceFrameReplay scan (.create key parents edges)).batches) :=
          samplerInput_retained_at_birth (next := next.pieces) (geometry b previous) arena previous member
            (retained b.start.key (logical.create_fresh b previous)).1
            (retained b.start.key (logical.create_fresh b previous)).2
            cursor.cursor.width prior.parameters.registers.descriptor
            (next.cursor.offset.trans cursor.cursor.offset.symm) childFits
            (by rw [cursor.cursor.offset]; exact (Nat.le_add_right _ _).trans arrayRoom)
            prior.parameters.inputBase (bootParked.inputAbove 17 (by decide) (by decide)) packed arrays
        refine ⟨⟨continued,time.symm ▸ rootStayed⟩,?_,?_,calibration.advance arrays.calibration⟩
        · intro b member
          rcases oldBatches b member with rfl|priorMember
          · exact samplerInput_of_birth storedInput prior.parameters.inputBase arrayRoom arrays.base.ge
          · exact (retainedMemory b priorMember member).1
        · refine ⟨arena.append_birth (initialPieceBatch (newPiece key parents edges)) ?_ ?_ selectedSlot ?_ ?_ ?_ ?_⟩
          · rw [arrays.base]
            omega
          · rw [arrays.base]
            exact arrayRoom
          · rw [arrays.base]
            exact storedInput.block.arrays
          · have rank : scan.ranks key = 0 := by
              rw [congrArg FrameScanState.ranks logical.identity,lastRemovalRank_eq_zero]
              simpa using survives
            simp [advanceFrameReplay,advancePieceBatches,rank]
          · exact storedInput.block.labelEnd.trans arrays.base.ge
          · intro b member different
            rcases oldBatches b member with rfl|priorMember
            · exact (different rfl).elim
            · exact ⟨b,priorMember,rfl,(retained b.start.key different).1,rfl,(retainedMemory b priorMember member).2⟩
      have kept := Bernstein59ParkedAt.advance_child prior ⟨ticks+birthTime,reached⟩ rfl packed
        memory.allocation.1 childFits arrays (next.cursor.offset.trans cursor.cursor.offset.symm)
      exact ⟨ticks,next,stored,mem,outputs,graph,work,issued,charged,⟨kept,rootSame.trans parked.2⟩,
        bernsteinReplay_cursor_birth (key := key) arrays credit,observedNext⟩)
  let completed := step^[replayTicks] boot
  let leaving := bernsteinReplayExitTicks completed.1.machine
  obtain ⟨time,⟨held⟩⟩ := exitKept
  have originWidth := exitMemory.width.symm.trans exit.cursor.cursor.width
  have originFloor := held.rootFrame.floor.symm.trans held.parameters.registers.floor
  have originDescriptor := held.rootFrame.metadata.symm.trans held.parameters.registers.descriptor
  have sourceMetadata : metadataHead (atContext origin 1)+9 ≤ origin.nr 56 := by
    simp only [metadataHead,atContext,Function.update_self,Function.update_of_ne (by decide : 57 ≠ 1),
      originDescriptor,originFloor]
    have used : 2 ≤ 2^bits := rootFits
    omega
  have exitDuration : leaving = 6+(12*bits+46+7*(3*first.H.length+1)) :=
    bernsteinFirstExit_ticks exitMemory.root originWidth originFloor savedRows held.parameters.registers.initializeTag
  let count := frameRecordCount (initialSamplerEdits pieces)
  let replayCost := (28*bits+158)*count+(8*bits+25)+birthRate*count
  have totalWork : completed.1.work+leaving+1 ≤ boot.1.work+replayCost+leaving+1 := by
    have stepCost := Nat.mul_le_mul_left (28*bits+158) (frameRecordCount_ge_length (initialSamplerEdits pieces))
    change completed.1.work ≤ boot.1.work+(28*bits+158)*(initialSamplerEdits pieces).length+
      (8*bits+25)+birthRate*count at exitWork
    have replayBound := Nat.add_le_add_right
      (Nat.add_le_add_right (Nat.add_le_add_left stepCost boot.1.work) (8*bits+25)) (birthRate*count)
    have total := Nat.add_le_add_right (Nat.add_le_add_right (exitWork.trans replayBound) leaving) 1
    simpa only [replayCost,Nat.add_assoc] using total
  have budget : ((completed.1.work+leaving+1 : ℕ) : ℝ) ≤ initBudget B n m ε :=
    bernstein59_first_publication_budget (d := d) (regs := regs.length) (dispatchLimit := targets.length)
      (rebased := count) (sizeRate := sizeRate) mTwo dense hn ep (by linarith) nativePositive.le
      cap recordCost reportBudget nativeBudget basePositive work normalization le_rfl exitDuration.le totalWork
  have outGraph : parked.G = completed.1.G := by rw [exitGraph,graph,parkedGraph]
  have outAllocation : completed.1.machine.nr 59 ≤ 2+first.H.length := by
    change completed.1.machine.nr 59 ≤ boot.1.machine.nr 59+(initialSamplerEdits pieces).countP PieceEdit.creates at exitAllocation
    rw [unallocated] at exitAllocation
    have creates := creation_count_le_edit_records (initialSamplerEdits pieces)
    exact exitAllocation.trans (Nat.add_le_add_left (creates.trans recordCost) 2)
  have remaining : BernsteinSourceContinuation decomposer n m T C φ G rootStrategy
      (full ⟨1,by omega⟩) parked exit.pieces := by rwa [exitPieces]
  have result := bernstein59_publish_first (B := B) (rootRate := rootRate) (adminRate := 256*(bits+1))
    (birthRate := birthRate) (eraseRate := eraseRate) (resume := loc.resume) ω replayShape gateShape restoreShape
    publishShape exit exitMemory nativeYield exitRoot outGraph rootOutput unit exitEmpty outAllocation remaining
    nonnegative held.saved held.rootFrame sourceMetadata exitTime budget
  obtain ⟨_,_,_,⟨publicCheckpoint,publicRoot,publicBuffer,sameLedger,publicAccounts⟩,allocationKept,publicRegisters⟩ := result
  have quiet := publicationQuiet exit
  have final := bernstein59_after_publication_carry held.reach quiet (by simp [publicationProtected])
    (by rw [Function.iterate_succ_apply',allocationKept])
    (by rw [Function.iterate_succ_apply']; exact ⟨publicCheckpoint⟩)
  have finalTape := congrFun (quiet.noread _ le_rfl).1 root
  have originalRoot : root = (⟨1,Nat.lt_succ_of_le rootSlot⟩ : Fin (slots+1)) := Fin.ext rfl
  have view := finalTape.trans (exitTape.trans (by simpa only [originalRoot] using rootTape))
  rw [← publicRoot] at view
  refine ⟨replayTicks+arrival,childPC,?_⟩
  dsimp only
  rw [exitTime.reached]
  refine ⟨⟨by simpa only [replayPC] using exit⟩,exitEmpty,budget,?_⟩
  have finalReach := final.2
  simp only [Function.iterate_succ_apply'] at finalReach
  refine ⟨publicCheckpoint,finalReach,?_,publicRegisters.width.trans exit.cursor.cursor.width,
    publicRegisters.floor.trans exit.cursor.cursor.offset,
    publicRegisters.metadata.trans held.parameters.registers.descriptor,
    (publicRegisters.registers 41 (by decide)).trans held.parameters.registers.logStride,
    restoredMarks exit.cursor publicRegisters,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa [root,bernsteinRootSlot,Function.iterate_succ_apply'] using view
  · intro j lower upper
    rw [publicBuffer]
    exact held.inputAbove j lower upper
  · exact (publicRegisters.registers 38 (by decide)).trans exitObserved.2.2.2.1
  · exact (publicRegisters.registers 61 (by decide)).trans exitObserved.2.2.2.2.1
  · exact publicRegisters.strength.trans exitObserved.2.2.2.2.2
  · rw [publicRegisters.metadata]
    have below : completed.1.machine.nr 57 < completed.1.machine.nr 56 := by
      rw [held.parameters.registers.descriptor,held.parameters.registers.floor]
      omega
    exact (publicRegisters.arrays _ below).2.trans held.parameters.tolerance
  · have publishing : BernsteinQuiet program slots n m T ε G S (completed.1,completed.2)
        (leaving+1) «protected» := by
      exact ⟨quiet.noread,fun i bound member =>
        quiet.avoid i bound (List.mem_cons_of_mem pieceEntry member)⟩
    have advance := BernsteinPublicObservations.advance_publication (ticks := leaving+1)
      (after := publicCheckpoint.publication.samplers) exitObserved.1
    rw [Function.iterate_succ_apply'] at advance
    have continued := advance publicCheckpoint.publication.ledger sameLedger allocationKept publishing
    simpa only [publicRoot,Function.iterate_succ_apply'] using continued
  · intro b member
    have earlier : b ∈ exit.samplers := by rwa [sameLedger.batches] at member
    obtain ⟨slot,paused⟩ := sameLedger.parked b earlier
    exact (exitObserved.2.1 b earlier).transport_memory earlier member slot paused exit.cursor.cursor.offset
      publicRegisters.floor publicRegisters.metadata (publicRegisters.registers 58 (by decide)).ge
      (exit.metadataRoom b earlier) publicRegisters.arrays
  · obtain ⟨arena⟩ := exitObserved.2.2.1
    have rebase := arena.retain (next := publicCheckpoint.publication.ledger)
      (by rw [publicRegisters.registers 58 (by decide)]) (by
        intro b member
        have earlier : b ∈ exit.samplers := by rwa [sameLedger.batches] at member
        obtain ⟨slot,_⟩ := sameLedger.parked b earlier
        refine ⟨b,earlier,rfl,slot,rfl,exit.cursor.pieces.retained_input_registers b b earlier member slot
          publicRegisters.metadata ?_⟩
        intro i bound
        exact (publicRegisters.arrays _ (by have fits := exit.metadataRoom b earlier; omega)).1)
    exact ⟨rebase.rebind_root_ranges (fun j lo hi =>
      (congrFun publicBuffer j).trans (held.saved.input_registers_agree bootParked.saved j lo hi))⟩
  · intro b hb actual received
    have member : b ∈ pieces.map PieceBatch.initialSampler := by
      rwa [sameLedger.batches,exitSamplers,initialSamplerEdits_fold] at hb
    obtain ⟨prior,_,rfl⟩ := List.mem_map.mp member
    have fit := publicCheckpoint.account_index _ hb
    rw [publicAccounts,List.length_replicate] at fit
    refine ⟨⟨0,0,0,0⟩,?_,BernsteinLifetimeCost.at_birth actual ?_⟩
    · rw [publicAccounts,List.getElem?_replicate,if_pos fit]
    · simpa [PieceBatch.initialSampler,initialPieceBatch] using actual.ordinal
  · rw [publicRegisters.registers 58 (by decide),publicRoot,rootOutput]
    rw [List.map_singleton,List.sum_singleton]
    rw [inputCursor] at exitCredit
    exact exitCredit.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 4 recordCost) _)

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main.Reduction

theorem solution : Bernstein59InstalledPhase (some false) :=
  bernstein59_installed_initial

#print axioms solution
