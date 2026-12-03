-- Prove2me | solution 1 for GlobalTheory.EtC.CupFlip.d_pv_cyc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T01:43:41.333157+00:00
-- url     : https://prove2.me/submissions/ec06900a-bdda-4ce8-b985-ec856e4826db

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_18.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImageCochainExists
import Definitions.hex_4b.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAlexanderWhitneyDiagonalSwapHomotopyStatement
import Definitions.hex_50.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CupGradedCommOfIsFlip
import Theorems.hex_05.hex_1f.Thm_GlobalTheory_EtC_CupFlip_pv_zero_left
import Theorems.hex_f5.hex_4c.Thm_GlobalTheory_EtC_CupFlip_pv_zero_right
import Theorems.hex_84.hex_6e.Thm_GlobalTheory_EtC_CupSpec_d_pv
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
import Theorems.hex_2c.hex_89.Thm_P2M_UpperTheory_Reformulated_B_AlternatingSumZero_alt_sum_zero__63f680df5f4c
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.CupFlip
open GlobalTheory.EtC.CupSpec
variable {R : Type} [CommRing R] {I J K : Cx R} (μ : Pair I J K) {E : Spc} {U : Scheme.{0}} {n m : ℤ}
variable (a : Cochain ((chains R).obj E) I n) (b : Cochain ((chains R).obj E) J m)
namespace GlobalTheory.EtC.CupFlip
theorem _root_.solution (α : Cocycle ((chains R).obj E) I n) (β : Cocycle ((chains R).obj E) J m) (w w' : ℤ) (hw : w + 1 = w')
    (p r : ℕ) (y : Sx E p U) (z : Sx E r U) :
    Sec.map (K.d w w') (pv μ α.1 β.1 w p r y z) =
      -(sg (n + 1) • bdL (pv μ α.1 β.1 w') p r y z) - sg (-(p : ℤ) + n) • sg (m + 1) • bdR (pv μ α.1 β.1 w') p r y z := by
  by_cases h : (-(p : ℤ) + n) + (-(r : ℤ) + m) = w
  · rw [d_pv μ rfl rfl α.1 β.1 w w' hw p r y z h, Cocycle.δ_eq_zero, Cocycle.δ_eq_zero, pv_zero_left, pv_zero_right,
      zero_sub, zero_sub, smul_neg, ← sub_eq_add_neg]
  · have h0 : pv μ α.1 β.1 w p r y z = 0 := dif_neg h
    have hL : bdL (pv μ α.1 β.1 w') p r y z = 0 := by
      cases p with
      | zero => rfl
      | succ p =>
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [pv, dif_neg (by push_cast at h ⊢; omega), smul_zero]
    have hR : bdR (pv μ α.1 β.1 w') p r y z = 0 := by
      cases r with
      | zero => simp [bdR]
      | succ r =>
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [pv, dif_neg (by push_cast at h ⊢; omega), smul_zero]
    rw [h0, hL, hR]
    simp
end GlobalTheory.EtC.CupFlip
