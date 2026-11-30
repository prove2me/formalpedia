-- Prove2me | solution 1 for PositivityTheory.KB.BlockInvariants.blockSum_preserves_cone
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:44:06.523683+00:00
-- url     : https://prove2.me/submissions/7013638b-d19c-45ac-a1aa-a9b0f5b05a7e

import Definitions.hex_e5.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_PStab
import Definitions.hex_0b.hex_c5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_Transport
import Theorems.hex_24.hex_0e.Thm_PositivityTheory_KB_BlockInvariants_BlockSumPreservesCone_mat_blkL
import Theorems.hex_8f.hex_78.Thm_PositivityTheory_KB_BlockInvariants_BlockSumPreservesCone_kr_conjTranspose
import Theorems.hex_41.hex_df.Thm_PositivityTheory_KB_BlockInvariants_BlockSumPreservesCone_kr_mul
import Theorems.hex_2e.hex_69.Thm_PositivityTheory_KB_BlockInvariants_BlockSumPreservesCone_coe_psi
import Theorems.hex_f8.hex_12.Thm_PositivityTheory_KB_BlockInvariants_BlockSumPreservesCone_compCLM_comp
import Theorems.hex_22.hex_dc.Thm_PositivityTheory_KB_BlockInvariants_BlockSumPreservesCone_kr_posDef

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open scoped Kronecker ComplexOrder
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.BlockInvariants
open BlockSumPreservesCone
namespace PositivityTheory.KB.BlockInvariants
theorem _root_.solution : PBlk := by
  intro L _ _ d n q ω hω g h hh
  let g' : Gp L (d * n) := fun w => psi ℂ d n (g w)
  have hg' : ∀ w, (((g' w)⁻¹ : GL (Fin (d * n)) ℂ) : Matrix (Fin (d * n)) (Fin (d * n)) ℂ) =
      kr d (((g w)⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) := fun w => by
    show (((psi ℂ d n (g w))⁻¹ : GL (Fin (d * n)) ℂ) : Matrix (Fin (d * n)) (Fin (d * n)) ℂ) = _
    rw [← map_inv, coe_psi]
  have hJ : blkL d n (actL g h) + 0 = actL g' (blkL d n h + 0) := HS_ext fun w => by
    rw [add_zero, add_zero, mat_actL, mat_blkL, mat_blkL, mat_actL, hg', kr_conjTranspose, kr_mul, kr_mul]
  have hP : (blkL d n).comp (actL g) = (actL g').comp (blkL (L := L) d n) := by
    ext1 Y
    apply HS_ext
    intro w
    simp only [ContinuousLinearMap.comp_apply]
    rw [mat_blkL, mat_actL, mat_actL, mat_blkL, hg', kr_conjTranspose, kr_mul, kr_mul]
  have hpos : blkL d n h + 0 ∈ Pos L (d * n) := fun w => by
    rw [add_zero, mat_blkL]
    exact kr_posDef d (hh w)
  show ((ω (blkL d n (actL g h) + 0)).compContinuousLinearMap (blkL d n)).compContinuousLinearMap
      (actL g) = (ω (blkL d n h + 0)).compContinuousLinearMap (blkL d n)
  rw [hJ, compCLM_comp, hP, ← compCLM_comp, hω g' _ hpos]
end PositivityTheory.KB.BlockInvariants
