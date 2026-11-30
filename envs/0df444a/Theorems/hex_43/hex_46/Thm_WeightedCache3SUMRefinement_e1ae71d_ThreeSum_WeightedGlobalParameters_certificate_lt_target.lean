-- Prove2me | Theorems.hex_43.hex_46.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalParameters_certificate_lt_target
-- name    : WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedGlobalParameters.certificate_lt_target
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T10:06:19.626034+00:00
-- url     : https://prove2.me/theorems/4346355a-5973-4859-b70c-08cee094fa12
-- title:
--   certificate_lt_target
-- statement:
--   Refined weighted-cache 3SUM lemma. Its formal statement preserves the complete source hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/e1ae71db2231f172c6541820e2ce0a54aa14fc64/Submission/Weighted/GlobalParameters.lean#L254-L255
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/e1ae71db2231f172c6541820e2ce0a54aa14fc64/Submission/Weighted/GlobalParameters.lean#L254-L255

import Definitions.hex_1f.hex_ac.Def_Submission_Weighted_Parameters_w3sum_e1ae71d
import Definitions.hex_cb.hex_a3.Def_Submission_ThreeSum_BinomialEntropy
import Definitions.hex_3d.hex_ef.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_GlobalParameters
import Theorems.hex_57.hex_1d.Thm_ThreeSum_Parameters_certificate_lt_target

set_option autoImplicit false
open WeightedCache3SUMRefinement_e1ae71d
open _root_.ThreeSum
noncomputable section
open WeightedCache3SUMRefinement_e1ae71d.ThreeSum WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedGlobalParameters
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedGlobalParameters.certificate_lt_target : certificateExponent < targetExponent := by sorry
