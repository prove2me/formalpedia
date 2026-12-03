-- Prove2me | solution 1 for GlobalTheory.EtC.CupFlip.phi_along
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T01:43:23.601892+00:00
-- url     : https://prove2.me/submissions/203c2d85-0114-49c0-a039-35b5be23422d

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_18.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImageCochainExists
import Definitions.hex_4b.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAlexanderWhitneyDiagonalSwapHomotopyStatement
import Definitions.hex_50.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CupGradedCommOfIsFlip
import Theorems.hex_a2.hex_9b.Thm_GlobalTheory_EtC_CupFlip_phi_single
import Theorems.hex_f8.hex_15.Thm_GlobalTheory_EtC_CupSpec_along_along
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
theorem _root_.solution (w : ℤ) {N M : ℕ} (θ : SimplexCategory.mk N ⟶ SimplexCategory.mk M) (x : Sx E M U) (c : Pr N →₀ ℤ) :
    phi μ a b w (x.along θ) c = phi μ a b w x (Pr.push θ c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add f f' hf hf' => rw [map_add, map_add, map_add, hf, hf']
  | single z t =>
    rw [Pr.push, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, phi_single, phi_single, along_along, along_along]
end GlobalTheory.EtC.CupFlip
