-- Prove2me | solution 1 for P2M_Formalism_L2_Th1_H_Inh_idxU__747a24e50d88
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:09:40.01566+00:00
-- url     : https://prove2.me/submissions/db59cb3b-9f3d-402b-b168-2b65724298fb

import Definitions.hex_32.hex_46.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharactersFactTer
import Definitions.hex_7c.hex_5b.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_CayleyGaussianIntegralsCongrFact
import Theorems.hex_0f.hex_25.Thm_Formalism_L2_Th1_H_Inh_relIdx_ne_zero_of_fg
import Theorems.hex_d2.hex_d1.Thm_Formalism_L2_Th1_H_Inh_th_stable
import Theorems.hex_71.hex_83.Thm_Formalism_L2_Th1_H_Inh_smulU_apply
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_e6.hex_6b.Thm_Formalism_L2_Th1_H_mem_stdLat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.H Formalism.L2.Th1.H.Inh
open Formalism.L2.Th1.H
open Formalism.L2.Th1.F (cmPair cmTheta)
namespace Formalism.L2.Th1.H.Inh
theorem _root_.solution (m : Type) [Finite m] :
    relIdx (stdLat L7 m) (imgLat (smulU m : (m → ℂ) →ₗ[ℂ] (m → ℂ)) (stdLat L7 m)) ≠ 0 := by
  refine relIdx_ne_zero_of_fg _ _ 2 two_pos ?_
  rintro _ ⟨x, hx, rfl⟩
  rw [mem_stdLat]
  intro w
  have hx' := (mem_stdLat _ _ _).1 hx w
  have : (2 • (smulU m x)) w = th * (th * x w) := by
    simp only [smulU_apply, Pi.smul_apply, smul_eq_mul, uu, nsmul_eq_mul]
    push_cast; ring
  show (2 • (smulU m x)) w ∈ _
  rw [this]
  exact th_stable (th_stable hx')
end Formalism.L2.Th1.H.Inh
