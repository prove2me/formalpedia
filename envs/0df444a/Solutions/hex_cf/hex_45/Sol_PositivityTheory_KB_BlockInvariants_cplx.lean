-- Prove2me | solution 1 for PositivityTheory.KB.BlockInvariants.cplx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:25:33.927135+00:00
-- url     : https://prove2.me/submissions/1bcb8149-3212-40e7-931a-7b068c09e8ab

import Definitions.hex_e5.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_PStab
import Definitions.hex_29.hex_9b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_BlkConjTranspose
import Theorems.hex_0a.hex_18.Thm_PositivityTheory_KB_BlockInvariants_ComplexBlocks_tp_mul
import Theorems.hex_88.hex_30.Thm_PositivityTheory_KB_BlockInvariants_ComplexBlocks_tp_one
import Theorems.hex_c7.hex_4c.Thm_P2M_PositivityTheory_KB_BlockInvariants_ComplexBlocks_fT__conj_731828a8437c
import Theorems.hex_e3.hex_4d.Thm_PositivityTheory_KB_BlockInvariants_ComplexBlocks_blk_mul
import Theorems.hex_dc.hex_5f.Thm_PositivityTheory_KB_BlockInvariants_ComplexBlocks_blk_one
import Theorems.hex_12.hex_08.Thm_PositivityTheory_KB_BlockInvariants_ComplexBlocks_blk_transpose
import Theorems.hex_ee.hex_ed.Thm_PositivityTheory_KB_BlockInvariants_ComplexBlocks_blk_map_star
import Theorems.hex_1c.hex_1e.Thm_PositivityTheory_KB_BlockInvariants_ComplexBlocks_blk_conjTranspose
import Theorems.hex_7e.hex_26.Thm_P2M_PositivityTheory_KB_BlockInvariants_ComplexBlocks_fT__expand_e9fb1c128b21
import Theorems.hex_44.hex_c4.Thm_P2M_PositivityTheory_KB_BlockInvariants_ComplexBlocks_fT__Tm_herm_d6018ab1f49f
import Theorems.hex_38.hex_a1.Thm_PositivityTheory_KB_BlockInvariants_ComplexBlocks_Tm_supp
import Theorems.hex_02.hex_9b.Thm_PositivityTheory_KB_BlockInvariants_ComplexBlocks_conj_supp
import Theorems.hex_27.hex_f5.Thm_PositivityTheory_KB_BlockInvariants_ComplexBlocks_uniq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix UpperTheory.V.KT UpperTheory.V.KL
open Classical
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.BlockInvariants
open ComplexBlocks
namespace PositivityTheory.KB.BlockInvariants
theorem _root_.solution : Cplx := by
  intro L _ _ N q f hf
  refine ⟨Tm f, fun Y => ?_, fun d hd => ?_⟩
  · show f Y = (fT' (Tm f) (fun i => blk fun w => mat (Y i) w)).re
    rw [fT'_Tm_herm, Complex.ofReal_re]
  · have hd1 : ∀ w, d w * (d w)ᴴ = 1 := fun w => by
      simpa [Matrix.star_eq_conjTranspose] using mem_unitaryGroup_iff.1 (hd w)
    have hd2 : ∀ w, (d w)ᴴ * d w = 1 := fun w => by
      simpa [Matrix.star_eq_conjTranspose] using mem_unitaryGroup_iff'.1 (hd w)
    set d' : InfinitePlace L → Matrix (Fin N) (Fin N) ℂ := fun w => (d w)ᵀ with hd'
    have ct : ∀ w, (d' w)ᴴ = ((d w)ᴴ)ᵀ := fun w => by ext i j; rfl
    have hu1 : ∀ w, d' w * (d' w)ᴴ = 1 := fun w => by
      rw [ct, hd', ← transpose_mul, hd2, transpose_one]
    have hu2 : ∀ w, (d' w)ᴴ * d' w = 1 := fun w => by
      rw [ct, hd', ← transpose_mul, hd1, transpose_one]
    let u : Gp L N := fun w => ⟨d' w, (d' w)ᴴ, hu1 w, hu2 w⟩
    have hmat : ∀ (Y : HS L N) w, mat (actL u Y) w = d' w * mat Y w * (d' w)ᴴ := by
      intro Y w
      rw [mat_actL]
      simp [u, Units.inv_mk, conjTranspose_conjTranspose]
    have hone : actL u (one L N).1 = (one L N).1 := HS_ext fun w => by
      rw [hmat]
      simp [one, hu1]
    have hinv := hf u hone
    have e1 : (blk d')ᵀ = blk d := by
      rw [blk_transpose]; rfl
    have e2 : (blk d').map star = blk fun w => (d w)ᴴ := by
      rw [blk_map_star]; rfl
    have key : tp q (blk d) * Tm f * tp q (blk fun w => (d w)ᴴ) = Tm f := by
      apply uniq
      · exact conj_supp _ _ _ (Tm_supp f)
      · exact Tm_supp f
      · intro Z
        rw [fT'_expand, fT'_expand]
        refine Finset.sum_congr rfl fun κ _ => ?_
        congr 1
        rw [← e1, ← e2, ← fT'_conj, fT'_Tm_herm]
        have hb : ∀ i, blk d' * blk (fun w => mat (MH (κ i)) w) * (blk d')ᴴ =
            blk fun w => mat (actL u (MH (κ i))) w := fun i => by
          rw [blk_conjTranspose, blk_mul, blk_mul]
          congr 1
          funext w
          rw [hmat]
        simp only [hb]
        rw [fT'_Tm_herm, hinv]
    calc tp q (blk d) * Tm f
        = tp q (blk d) * Tm f * (tp q (blk fun w => (d w)ᴴ) * tp q (blk d)) := by
          rw [← tp_mul, blk_mul, show (fun w => (d w)ᴴ * d w) = fun _ => 1 from funext hd2, blk_one, tp_one,
            Matrix.mul_one]
      _ = (tp q (blk d) * Tm f * tp q (blk fun w => (d w)ᴴ)) * tp q (blk d) := by
          simp only [Matrix.mul_assoc]
      _ = Tm f * tp q (blk d) := by rw [key]
end PositivityTheory.KB.BlockInvariants
