-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.HSt.LoweringDerivative.diff_fz
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:29:16.125129+00:00
-- url     : https://prove2.me/submissions/d16162e6-50bb-4fa7-9123-2f94853ea8fa

import Definitions.hex_a4.hex_f8.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_ContDiffOnInverseFirstBlock
import Definitions.hex_cd.hex_2b.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_LoweringDerivativeVacuum
import Theorems.hex_a7.hex_bb.Thm_PositivityTheory_Rg_Sw_HSt_LoweringDerivative_diffAt_of_cdo
import Theorems.hex_b6.hex_7e.Thm_PositivityTheory_Rg_Sw_HSt_LoweringDerivative_det_product_mem_slitPlane
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_8f.hex_fd.Thm_PositivityTheory_Rg_Sw_HSt_LoweringDerivative_contDiffOn_inverse_first_block
import Theorems.hex_5d.hex_e6.Thm_PositivityTheory_Rg_Sw_HSt_LoweringDerivative_det_first_block_ne_zero_group
import Theorems.hex_5e.hex_7f.Thm_PositivityTheory_Rg_Sw_HSt_LoweringDerivative_isOpen_det_ne
import Theorems.hex_3c.hex_c4.Thm_PositivityTheory_Rg_Sw_HSt_LoweringDerivative_isUnit_det_of_inG
import Theorems.hex_b5.hex_9d.Thm_PositivityTheory_Rg_Sw_LVs_cdo_det
import Theorems.hex_6c.hex_b8.Thm_PositivityTheory_Rg_Sw_LVs_contDiffOn_first_cayley_block_entries
import Theorems.hex_48.hex_5a.Thm_PositivityTheory_Rg_Sw_LVs_contDiffOn_inverse_first_block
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
open Matrix Filter Topology Polynomial
open scoped ContDiff
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.HSt PositivityTheory.Rg.Sw.HSt.LoweringDerivative
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.LVs PositivityTheory.Rg.Sw.HSt
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
namespace PositivityTheory.Rg.Sw.HSt.LoweringDerivative
theorem _root_.solution {x : M2 n} (hx : InG x) (m : ℕ) (e : ℤ) (z : ℂ) : DifferentiableAt ℂ (fz m e z) x := by
  have hU : IsOpen {y : M2 n | det y ≠ 0} := isOpen_det_ne
  have hxU : x ∈ {y : M2 n | det y ≠ 0} := (isUnit_det_of_inG hx).ne_zero
  have hdet : DifferentiableAt ℂ (fun y : M2 n => det y) x :=
    diffAt_of_cdo (cdo_det (fun i j => (contDiff_apply_apply ℂ ℂ i j).contDiffOn)) hU hxU
  have hu1 : DifferentiableAt ℂ (fun y : M2 n => (u1 y).det) x :=
    diffAt_of_cdo (cdo_det (fun i j => LVs.contDiffOn_first_cayley_block_entries _ i j)) hU hxU
  have hub1 : DifferentiableAt ℂ (fun y : M2 n => (ub1 y).det) x :=
    diffAt_of_cdo (cdo_det (fun i j => PositivityTheory.Rg.Sw.HSt.LoweringDerivative.contDiffOn_inverse_first_block i j)) hU hxU
  unfold fz
  refine ((hdet.zpow (Or.inl hxU)).mul (hu1.zpow (Or.inl (det_first_block_ne_zero_group hx)))).mul ?_
  exact (hu1.mul hub1).cpow (differentiableAt_const _) (det_product_mem_slitPlane hx)
end PositivityTheory.Rg.Sw.HSt.LoweringDerivative
