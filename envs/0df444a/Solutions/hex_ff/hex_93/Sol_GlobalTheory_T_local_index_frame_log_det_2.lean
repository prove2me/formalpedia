-- Prove2me | solution 2 for GlobalTheory.T.local_index_frame_log_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:56:50.557962+00:00
-- url     : https://prove2.me/submissions/7009a468-730d-4816-ae7f-f54294ecb5c5

import Mathlib
import Definitions.hex_b7.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalIndexFrameLogDet
import Definitions.hex_07.hex_11.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PlaceEqOneOfNotMem
import Definitions.hex_d9.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalIndexFrameLogDetStatement
import Theorems.hex_ca.hex_3e.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_LocFrame_gIdx_locAt_frame


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix IsDedekindDomain GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (L : Type) [Field L] [NumberField L] (n : ℕ) (v : FinitePlace L) (T : Matrix (Fin n) (Fin n) L), T.det ≠ 0 → gIdx (locAt v (frame T)).toAddSubgroup (locAt v (frame (1 : Matrix (Fin n) (Fin n) L))).toAddSubgroup = Real.log (v T.det) := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame.gIdx_locAt_frame | exact GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame.gIdx_locAt_frame | (intros; apply GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame.gIdx_locAt_frame <;> assumption)
end _root_.GlobalTheory.T
