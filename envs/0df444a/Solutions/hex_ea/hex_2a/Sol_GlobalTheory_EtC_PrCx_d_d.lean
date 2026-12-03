-- Prove2me | solution 1 for GlobalTheory.EtC.PrCx.d_d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T00:11:29.344624+00:00
-- url     : https://prove2.me/submissions/f8b9fac1-1ebf-4c3a-8f41-52c009651730

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_18.hex_7b.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_AlternatingSumZero
import Definitions.hex_2b.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrismChainComplexBoundaryIdentities
import Theorems.hex_ed.hex_b0.Thm_GlobalTheory_EtC_PrCx_d_eq
import Theorems.hex_1f.hex_e0.Thm_GlobalTheory_EtC_PrCx_E_E
import Theorems.hex_99.hex_01.Thm_P2M_GlobalTheory_EtC_PrCx_D__E_125255ee6915
import Theorems.hex_06.hex_b1.Thm_P2M_GlobalTheory_EtC_PrCx_D__E_5f8cebe1fb69
import Theorems.hex_ee.hex_ef.Thm_P2M_GlobalTheory_EtC_PrCx_D__D__aaf8355fc79e
import Theorems.hex_f1.hex_87.Thm_P2M_GlobalTheory_EtC_PrCx_D__D__ac02a07fe110
import Theorems.hex_b9.hex_89.Thm_P2M_GlobalTheory_EtC_PrCx_D__D__9b452f3d3cf1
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
theorem _root_.solution (c : Pr N →₀ ℤ) : Pr.d N (Pr.d N c) = 0 := by
  rw [d_eq (Pr.d N c), d_eq c]
  simp only [map_add, D₁_E, D₂_E, D₁_D₁, D₂_D₂, D₁_D₂, E_E, map_zero, map_neg]
  abel
end GlobalTheory.EtC.PrCx
