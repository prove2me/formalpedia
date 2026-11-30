-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.HSt.gset_sub_domZ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T03:29:36.426055+00:00
-- url     : https://prove2.me/submissions/48f45275-5026-493d-8452-a68925a7a222

import Mathlib
import Definitions.hex_05.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_CruxSt
import Definitions.hex_16.hex_8e.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AnalyticDeterminants_AnalyticAtDet
import Definitions.hex_70.hex_34.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AnalyticDeterminants_SecondCayleyBlockMulConjTransposeEq
import Definitions.hex_2e.hex_7e.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_AnalyticAtInverseFirstBlock
import Theorems.hex_33.hex_cd.Thm_PositivityTheory_Rg_Sw_LVs_det_first_cayley_block_ne_zero
import Theorems.hex_47.hex_5b.Thm_PositivityTheory_Rg_Sw_LVs_det_second_cayley_block_ne_zero
import Theorems.hex_28.hex_54.Thm_PositivityTheory_Rg_Sw_LVs_inverse_first_block_eq_of_group
import Theorems.hex_e1.hex_b8.Thm_PositivityTheory_Rg_Sw_LVs_isUnit_det_of_inG__e1b870


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Filter Topology Set
open scoped ContDiff
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.HSt
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.LVs
variable {n : ℕ}
namespace PositivityTheory.Rg.Sw.HSt
theorem _root_.solution : GSet n ⊆ DomZ n := by
  intro g hg
  have hG : InG g := hg
  have hu : (u1 g).det ≠ 0 := det_first_cayley_block_ne_zero hG
  have hub : ub1 g = (u1 g)ᴴ := inverse_first_block_eq_of_group hG
  have hp : (u1 g).det * (ub1 g).det = ((Complex.normSq (u1 g).det : ℝ) : ℂ) := by
    rw [hub, Matrix.det_conjTranspose, Complex.star_def, Complex.mul_conj]
  show (IsUnit (det g) ∧ (u1 g).det ≠ 0 ∧ (u2 g).det ≠ 0 ∧ (ub1 g).det ≠ 0) ∧
    (u1 g).det * (ub1 g).det ∈ Complex.slitPlane
  refine ⟨⟨isUnit_det_of_inG hG, hu, det_second_cayley_block_ne_zero hG, ?_⟩, ?_⟩
  · rw [hub, Matrix.det_conjTranspose]
    exact star_ne_zero.mpr hu
  · rw [hp, Complex.ofReal_mem_slitPlane]
    exact Complex.normSq_pos.mpr hu
end PositivityTheory.Rg.Sw.HSt
