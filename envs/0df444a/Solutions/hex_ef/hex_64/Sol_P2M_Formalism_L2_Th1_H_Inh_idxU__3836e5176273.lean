-- Prove2me | solution 1 for P2M_Formalism_L2_Th1_H_Inh_idxU__3836e5176273
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:12:09.442392+00:00
-- url     : https://prove2.me/submissions/e85d7455-9f8b-4e8e-a9fa-54bdc8529737

import Definitions.hex_32.hex_46.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharactersFactTer
import Definitions.hex_7c.hex_5b.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_CayleyGaussianIntegralsCongrFact
import Theorems.hex_0f.hex_25.Thm_Formalism_L2_Th1_H_Inh_relIdx_ne_zero_of_fg
import Theorems.hex_c0.hex_18.Thm_Formalism_L2_Th1_H_Inh_thbar_stable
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
    relIdx (imgLat (smulU m : (m → ℂ) →ₗ[ℂ] (m → ℂ)) (stdLat L7 m)) (stdLat L7 m) ≠ 0 := by
  refine relIdx_ne_zero_of_fg _ _ 2 two_pos ?_
  intro x hx
  refine ⟨fun w => conj th * (conj th * x w), ?_, ?_⟩
  · exact (mem_stdLat _ _ _).2 fun w => thbar_stable (thbar_stable ((mem_stdLat _ _ _).1 hx w))
  · ext w
    show uu * (conj th * (conj th * x w)) = (2 • x) w
    have h := th_rel.2.2
    simp only [uu, Pi.smul_apply, nsmul_eq_mul]
    have : th ^ 2 / 2 * (conj th * (conj th * x w)) = (th * conj th) ^ 2 / 2 * x w := by ring
    rw [this, h]; push_cast; ring
end Formalism.L2.Th1.H.Inh
