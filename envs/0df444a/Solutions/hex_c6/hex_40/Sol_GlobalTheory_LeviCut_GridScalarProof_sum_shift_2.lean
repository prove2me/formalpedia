-- Prove2me | solution 2 for GlobalTheory.LeviCut.GridScalarProof.sum_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:20:28.113023+00:00
-- url     : https://prove2.me/submissions/5574230e-47d5-4396-b96f-90e565243c46

import Mathlib
import Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaSchur
import Definitions.hex_9b.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectorGridScalarOfProjectorScalar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LeviCut
noncomputable section
open GlobalTheory GlobalTheory.LeviCut GlobalTheory.LeviCut.GridScalarProof
variable {V : Type} [AddCommGroup V] [Module ℚ V]
namespace GlobalTheory.LeviCut.GridScalarProof
theorem _root_.solution (s : Finset ℕ) (μ : ℕ → ℤ) (c d : ℕ) :
    ∑ k ∈ s, (μ k + ((if k = c then 1 else 0) - (if k = d then 1 else 0))) =
      ∑ k ∈ s, μ k + ((if c ∈ s then 1 else 0) - (if d ∈ s then 1 else 0)) := by
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
end GlobalTheory.LeviCut.GridScalarProof
