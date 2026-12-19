-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.BW.Dat.sum_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T01:45:06.827331+00:00
-- url     : https://prove2.me/submissions/0b4e2c43-b859-452f-a9a7-f618aaac56a9

import Definitions.hex_a7.hex_2a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_SliceShift
import Definitions.hex_2f.hex_fd.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_UmgOps
import Definitions.hex_47.hex_9a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_SliceBound
import Definitions.hex_48.hex_b3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_SliceUmg
import Definitions.hex_33.hex_f9.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_DatCons
import Theorems.hex_1b.hex_18.Thm_UpperTheory_ConvolutionTheory_BW_Dat_sc_ne
import Theorems.hex_2b.hex_59.Thm_UpperTheory_ConvolutionTheory_BW_Dat_idx_left
import Theorems.hex_10.hex_9d.Thm_UpperTheory_ConvolutionTheory_BW_Dat_idx_right
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.CompanionTheory.CTFin
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction UpperTheory.V.Cm
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.BW
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {S : Set (Pl E)} {n r s : ℕ}
open UpperTheory.ConvolutionTheory.BW.Dat
variable (b : Blo S r) (d : Dat S s)
namespace UpperTheory.ConvolutionTheory.BW.Dat
theorem _root_.solution {M : Type} [AddCommMonoid M] (f : Fin (r + s) → M) :
    ∑ i ∈ Finset.univ.filter (fun i => (cons b d).idx i = z0 b d), f i = ∑ i : Fin r, f (Fin.castAdd s i) := by
  rw [Finset.sum_filter, Fin.sum_univ_add]
  rw [Finset.sum_congr rfl fun i _ => if_pos (idx_left b d i), Finset.sum_eq_zero fun i _ => if_neg ?_, add_zero]
  rw [idx_right]
  exact sc_ne b d _
end UpperTheory.ConvolutionTheory.BW.Dat
