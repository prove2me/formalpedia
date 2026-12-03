-- Prove2me | solution 1 for GlobalTheory.EtC.CupFlip.phi_d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T02:25:48.417738+00:00
-- url     : https://prove2.me/submissions/3dfad767-6226-4642-84ab-938cd6fe367d

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_18.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImageCochainExists
import Definitions.hex_4b.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAlexanderWhitneyDiagonalSwapHomotopyStatement
import Definitions.hex_50.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CupGradedCommOfIsFlip
import Theorems.hex_a2.hex_9b.Thm_GlobalTheory_EtC_CupFlip_phi_single
import Theorems.hex_b1.hex_a1.Thm_P2M_GlobalTheory_EtC_CupFlip_phi_d__3ce3ab42089a
import Theorems.hex_ff.hex_b9.Thm_P2M_GlobalTheory_EtC_CupFlip_phi_d__96d3dd882994
import Theorems.hex_d6.hex_b0.Thm_GlobalTheory_EtC_CupFlip_d_pv_cyc
import Theorems.hex_06.hex_17.Thm_GlobalTheory_EtC_CupSpec_sg_add
import Theorems.hex_b4.hex_6e.Thm_GlobalTheory_EtC_CupSpec_sg_nat
import Theorems.hex_ca.hex_6b.Thm_GlobalTheory_EtC_CupSpec_sg_neg
import Theorems.hex_6b.hex_4d.Thm_GlobalTheory_EtC_CupSpec_sg_one
import Theorems.hex_c5.hex_b1.Thm_GlobalTheory_EtC_CupSpec_sg_sq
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
    {N : ℕ} (x : Sx E N U) (c : Pr N →₀ ℤ) :
    Sec.map (K.d w w') (phi μ α.1 β.1 w x c) = sg (n + m) • phi μ α.1 β.1 w' x (Pr.d N c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add f f' hf hf' => rw [map_add, map_add, map_add, smul_add, ← hf, ← hf']; exact map_add _ _ _
  | single z t =>
    obtain ⟨p, r, a', b'⟩ := z
    have e1 : Sec.map (K.d w w') (phi μ α.1 β.1 w x (Finsupp.single ⟨p, r, a', b'⟩ t)) =
        t • sg (m * p) • Sec.map (K.d w w') (pv μ α.1 β.1 w p r (x.along a') (x.along b')) := by
      rw [phi_single]; simp only [Sec.map, map_zsmul]
    rw [e1, d_pv_cyc μ α β w w' hw, Pr.d, Finsupp.linearCombination_single, map_zsmul, map_add, map_zsmul, phi_d₁, phi_d₂]
    dsimp only
    have hm2 := sg_sq m
    simp only [sg_add, sg_neg, sg_one, sg_nat]
    match_scalars <;> first | ring1 | linear_combination (t * sg (m * p) * sg n) * hm2 | linear_combination (-(t * sg (m * p) * sg n)) * hm2
end GlobalTheory.EtC.CupFlip
