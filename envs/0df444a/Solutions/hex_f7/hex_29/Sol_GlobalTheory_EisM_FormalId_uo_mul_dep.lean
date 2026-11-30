-- Prove2me | solution 1 for GlobalTheory.EisM.FormalId.uo_mul_dep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:17:30.557418+00:00
-- url     : https://prove2.me/submissions/93bc0238-e12e-47cc-bd88-4678e3b4665e

import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_80.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoeffHeckeUVCauchyProductIdentities
import Theorems.hex_cc.hex_2e.Thm_GlobalTheory_EisM_FormalId_uo_mul_vo
import Theorems.hex_51.hex_9a.Thm_P2M_GlobalTheory_EisM_FormalId_mul_comm__283075bda407
import Theorems.hex_8e.hex_a9.Thm_P2M_GlobalTheory_EisM_FormalId_mul_add_right__35c3a8faaea4
import Theorems.hex_02.hex_fc.Thm_P2M_GlobalTheory_EisM_FormalId_mul_add_left__cdaf197999e8
import Theorems.hex_81.hex_0f.Thm_P2M_GlobalTheory_EisM_FormalId_zero_mul__0a8ccbfb1708
import Theorems.hex_93.hex_de.Thm_GlobalTheory_EisM_FormalId_uo_dep
import Theorems.hex_74.hex_ff.Thm_GlobalTheory_EisM_FormalId_uo_vo
import Theorems.hex_78.hex_a5.Thm_GlobalTheory_EisM_FormalId_dep_add
import Theorems.hex_ce.hex_00.Thm_GlobalTheory_EisM_FormalId_uo_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane Complex MeasureTheory CongruenceSubgroup GlobalTheory.EisM UpperTheory.V.Af Filter Topology
open scoped MatrixGroups Real ComplexConjugate Manifold ModularForm
noncomputable section
open GlobalTheory GlobalTheory.EisM GlobalTheory.EisM.FormalId
variable {R : Type} [CommRing R]
namespace GlobalTheory.EisM.FormalId
theorem _root_.solution (l : ℕ) (hl : 0 < l) (a b : ℕ → R) :
    Uo l (mul (dep l a) (dep l b)) = Uo l (mul a b) - mul (Uo l a) (Uo l b) := by
  have e : Uo l (mul a b) = Uo l (mul (dep l a) (dep l b)) + mul (Uo l a) (Uo l b) := by
    conv_lhs => rw [dep_add l hl a, dep_add l hl b]
    rw [mul_add_left', mul_add_right', mul_add_right', uo_add, uo_add, uo_add,
      uo_mul_vo l hl, uo_dep, zero_mul', mul_comm' (Vo l (Uo l a)) (dep l b), uo_mul_vo l hl, uo_dep,
      zero_mul', uo_mul_vo l hl, uo_vo l hl]
    abel
  rw [e]; abel
end GlobalTheory.EisM.FormalId
