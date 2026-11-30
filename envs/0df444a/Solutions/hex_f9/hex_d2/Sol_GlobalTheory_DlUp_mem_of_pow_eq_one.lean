-- Prove2me | solution 1 for GlobalTheory.DlUp.mem_of_pow_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:19:42.890171+00:00
-- url     : https://prove2.me/submissions/a0729c07-edac-4a8e-93c8-ade7477ae53f

import Mathlib
import Definitions.hex_6c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsRootOfIsAlgClosed
import Definitions.hex_ea.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EeProd
import Definitions.hex_fe.hex_02.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TowerExpSlashUpperTriangularEqSubstStatement
import Definitions.hex_f7.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SubstUpperTriangularHahnMulAndOneStatement
import Definitions.hex_bb.hex_02.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HahnSeriesQDerivativeSubstUpperTriangularStatement
import Definitions.hex_63.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLogDerivQExpansionUpperTriangularAction

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.KZ GlobalTheory.CyclotomicQExpansion GlobalTheory.Glue
open scoped MatrixGroups
open GlobalTheory GlobalTheory.DlUp
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω]
namespace GlobalTheory.DlUp
theorem _root_.solution (A : ValuationSubring Ω) {y : Ω} {k : ℕ} (hk : k ≠ 0) (hy : y ^ k = 1) : y ∈ A := by
  rw [← A.valuation_le_one_iff]
  by_contra hlt
  push_neg at hlt
  have h := one_lt_pow' hlt hk
  rw [← map_pow, hy, map_one] at h
  exact lt_irrefl _ h
end GlobalTheory.DlUp
