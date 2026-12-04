-- Prove2me | solution 1 for GlobalTheory.HCF.expCurve_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T20:16:35.767152+00:00
-- url     : https://prove2.me/submissions/fc14f995-e099-4abe-a9c0-1893832b67bd

import Mathlib
import Definitions.hex_2a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemBand
import Definitions.hex_fd.hex_15.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHasCentChar
import Definitions.hex_55.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemExpSolCons
import Theorems.hex_b0.hex_d0.Thm_GlobalTheory_CuspRep_expU_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep
open GlobalTheory GlobalTheory.HCF
variable (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ)
variable {E a}
namespace GlobalTheory.HCF
theorem _root_.solution : expCurve E a 0 = 1 := by
  unfold expCurve
  rw [zero_smul, expU_zero, map_one, map_one]
end GlobalTheory.HCF
