-- Prove2me | solution 1 for P2M_GlobalTheory_EtC_PrCx_D__D__ac02a07fe110
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T00:04:42.803658+00:00
-- url     : https://prove2.me/submissions/b1ee3872-00d5-4706-9e5b-9c8c436609df

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_18.hex_7b.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_AlternatingSumZero
import Definitions.hex_2b.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrismChainComplexBoundaryIdentities
import Theorems.hex_61.hex_75.Thm_GlobalTheory_EtC_PrCx_alt_sum_zero
import Theorems.hex_f4.hex_48.Thm_P2M_GlobalTheory_EtC_PrCx_d__zero_2d1ac5459469
import Theorems.hex_1f.hex_1c.Thm_P2M_GlobalTheory_EtC_PrCx_d__succ_ae10677e6be7
import Theorems.hex_2f.hex_fb.Thm_P2M_GlobalTheory_EtC_PrCx_D__single_aaaa0f308ac0
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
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
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.PrCx
open SimplexCategory Finsupp
variable {N : ℕ}
namespace GlobalTheory.EtC.PrCx
theorem _root_.solution (c : Pr N →₀ ℤ) : D₂ N (D₂ N c) = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg, add_zero]
  | single z c =>
    rw [D₂_single, map_zsmul]
    suffices D₂ N (Pr.d₂ z) = 0 by rw [this, smul_zero]
    obtain ⟨p, r, a, b⟩ := z
    rcases r with _ | r
    · simp [d₂_zero]
    rcases r with _ | r
    · simp [d₂_succ, map_sum, D₂_single, d₂_zero]
    have h := alt_sum_zero (n := r) (fun θ => single (⟨p, r, a, θ ≫ b⟩ : Pr N) (1 : ℤ))
    rw [d₂_succ, map_sum]
    simp only [D₂_single, d₂_succ, Finset.smul_sum]
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp [smul_single, Category.assoc]
end GlobalTheory.EtC.PrCx
