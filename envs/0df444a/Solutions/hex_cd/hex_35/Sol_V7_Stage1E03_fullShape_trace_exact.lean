-- Prove2me | solution 1 for V7.Stage1E03.fullShape_trace_exact
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:52:33.647364+00:00
-- url     : https://prove2.me/submissions/68f5b27f-f1b6-4d75-bc11-3d1e08b17d85

import Definitions.hex_7c.hex_ef.Def_V7_Proofs_Stage1E03_AnalyticBridge
import Definitions.hex_af.hex_db.Def_V7_Proofs_Stage1E03_Certificate
import Theorems.hex_a6.hex_99.Thm_V7_Stage1E03_sourcePlannedTrace_exact
import Theorems.hex_ed.hex_ff.Thm_V7_Stage1E03_fullShape_prefixes


set_option autoImplicit true
open V7
open V7.Stage1E03
attribute [local instance] V7.Stage1E03.certificatePropDecidable
namespace V7.Stage1E03
theorem _root_.solution (inst : PositiveInstance 2 d x0)
    (eps M : ℝ) (n : ℕ) (report : TrialReport d)
    (hshape : FullReportShape inst eps M n report) :
    TraceExact inst.oracle report.trace := by
  intro obs hmem
  exact sourcePlannedTrace_exact inst M n obs
    ((fullShape_prefixes hshape).1.subset hmem)
end V7.Stage1E03
