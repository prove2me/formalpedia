-- Prove2me | solution 2 for V7.Stage1E03.sourceEstimateState_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T04:47:16.239865+00:00
-- url     : https://prove2.me/submissions/0da517a6-53c8-402e-93b0-b4744918543a

import Mathlib
import Definitions.hex_bb.hex_7f.Def_V7_Proofs_Stage1E03_Ledger
import Definitions.hex_37.hex_8a.Def_V7_Proofs_Stage1E03_SourceData
set_option autoImplicit true
open scoped BigOperators
open V7
open V7.Stage1E03
set_option maxHeartbeats 120000
theorem solution (oracle : PairOracle d) (M : ℝ)
    (x0 : Point d) : sourceEstimateState oracle M x0 0 = ⟨x0, 0⟩ := by
  try intros
  first | rfl | trivial | simp | (ext; simp) | omega | norm_num | simp_all
