-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_VandermondeBranch_proof_4da323a0d5f7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:46:14.843587+00:00
-- url     : https://prove2.me/submissions/d2a422da-4372-4d83-9ffa-2c527fcbae50

import Mathlib
import Definitions.hex_94.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsVandermondeBranch
import Definitions.hex_01.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PVandermondeBranch
import Theorems.hex_df.hex_05.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_VandermondeBranch_det_vandermonde_eq_descPochhammer_00065cebaee4
import Theorems.hex_49.hex_23.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_VandermondeBranch_term_f40617f853b4

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open Polynomial Finset Equiv
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
namespace VandermondeBranch
theorem _root_.solution : VandermondeBranch.Statement := by
  intro j v
  simp only [VandermondeBranch.det_vandermonde_eq_descPochhammer]
  simp only [Matrix.det_apply', Matrix.of_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have h1 : ∀ a, v a * (↑↑(Perm.sign σ) * ∏ i : Fin j, (descPochhammer ℚ (i : ℕ)).eval
        (Function.update v a (v a - 1) (σ i))) =
      ↑↑(Perm.sign σ) * (v a * ∏ i : Fin j, (descPochhammer ℚ (i : ℕ)).eval
        (Function.update v a (v a - 1) (σ i))) := fun a => by ring
  simp only [h1]
  rw [← Finset.mul_sum, ← Equiv.sum_comp σ]
  simp only [VandermondeBranch.term, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Equiv.sum_comp σ v]
  ring
end VandermondeBranch
end GroundTheory.Heights₂.Heights.LowerBoundFree
