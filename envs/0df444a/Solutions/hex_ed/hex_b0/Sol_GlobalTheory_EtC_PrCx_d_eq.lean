-- Prove2me | solution 1 for GlobalTheory.EtC.PrCx.d_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T00:05:24.071149+00:00
-- url     : https://prove2.me/submissions/e43abb9c-3b21-49fe-8df5-a76a63ae24cc

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_18.hex_7b.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_AlternatingSumZero
import Definitions.hex_2b.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrismChainComplexBoundaryIdentities
import Theorems.hex_49.hex_d5.Thm_P2M_GlobalTheory_EtC_PrCx_D__single_69f88ebd0b53
import Theorems.hex_2f.hex_fb.Thm_P2M_GlobalTheory_EtC_PrCx_D__single_aaaa0f308ac0
import Theorems.hex_01.hex_83.Thm_GlobalTheory_EtC_PrCx_d_single
import Theorems.hex_a2.hex_86.Thm_P2M_GlobalTheory_EtC_PrCx_E_d__99606f6e04a2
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
theorem _root_.solution (c : Pr N →₀ ℤ) : Pr.d N c = D₁ N c + E N (D₂ N c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]; abel
  | single z c => simp [d_single, D₁_single, D₂_single, E_d₂]
end GlobalTheory.EtC.PrCx
