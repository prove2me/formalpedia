-- Prove2me | solution 1 for GlobalTheory.LeviCut.GridProof.keeps_pair_row
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T22:56:30.558939+00:00
-- url     : https://prove2.me/submissions/269c2e56-c48f-4217-8a9c-d118b27c55f4

import Mathlib
import Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaSchur
import Definitions.hex_ef.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommutatorPowOfCommutatorEqSmul
import Definitions.hex_6c.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridInvarianceOfRankOneTwo
import Theorems.hex_a4.hex_f4.Thm_GlobalTheory_LeviCut_GridProof_commute_diag_rootP
import Theorems.hex_6f.hex_5a.Thm_GlobalTheory_LeviCut_GridProof_zero_of_comm
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply



set_option autoImplicit false
open GlobalTheory.LeviCut
noncomputable section
open GlobalTheory GlobalTheory.LeviCut GlobalTheory.LeviCut.GridProof
variable {W : Type} [AddCommGroup W] [Module ℚ W]
variable {N : ℕ} {D : ℕ → ℕ → Module.End ℚ W}
namespace GlobalTheory.LeviCut.GridProof
theorem _root_.solution (hD : GlRel N D) {K : ℕ} (hB : Bdd N (2 * K) D) (h2 : RankTwo) {k i : ℕ} (hk : k + 1 < N)
    (hi : i < k) : Keeps (PZ N D k) (rootP D K i k * rootP D K i (k + 1)) := by
  rintro x ⟨h0, h1⟩
  refine ⟨fun c hc => ?_, ?_⟩
  · rw [Module.End.mul_apply]
    exact zero_of_comm (commute_diag_rootP hD K hc (by omega) (by omega))
      (zero_of_comm (commute_diag_rootP hD K hc (by omega) hk) (h0 c hc))
  · have := h2 W N K D hD hB i k (k + 1) (by omega) (by omega) hk (by omega) (by omega) (by omega) (k - i - 1) x
      (h0 i (by omega)) (h0 k (by omega)) (h0 (k + 1) hk) h1
    have e : k + 1 - i - 1 = k - i - 1 + 1 := by omega
    simpa only [Module.End.mul_apply, rootP, e] using this
end GlobalTheory.LeviCut.GridProof
