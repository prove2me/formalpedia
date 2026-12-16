-- Prove2me | Theorems.hex_3a.hex_be.Thm_AdaptiveRefresh_Main_Reduction_scheduler_initialized_entry_specifications
-- name    : AdaptiveRefresh.Main.Reduction.scheduler_initialized_entry_specifications
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-16T09:46:51.57365+00:00
-- url     : https://prove2.me/theorems/3abed938-c42b-5963-8031-035e4ad9198e
-- title:
--   The initialized Bernstein program is exactly the dense scheduler entered by the unweighted dispatch
-- statement:
--   Adding the two first-report gates and their blocks preserves the arena entry and keeps every new branch past the reserved prefix.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 950000
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

theorem scheduler_initialized_entry_specifications :
  (∀ (C K samplingK d : ℕ) (decomposer : OnlineProgram),
    ∃ source, unweightedSchedulerProgram (denseSchedulerWithArena C K d source) =
      bernsteinInitializedSchedulerProgram C K samplingK d decomposer) ∧
  (∀ (C K samplingK d : ℕ) (decomposer : OnlineProgram),
    ∃ dense, unweightedSchedulerProgram dense = bernsteinInitializedSchedulerProgram C K samplingK d decomposer) := by sorry

end AdaptiveRefresh.Main.Reduction
