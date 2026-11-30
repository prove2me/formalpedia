-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Mv.self_intersection_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T18:41:18.781482+00:00
-- url     : https://prove2.me/submissions/da3faedc-7db8-4369-9d1f-2ef3934a9ded

import Definitions.hex_d6.hex_24.Def_Formalism_LocalToGlobal_PairingIndexBounds_ModelLatticeMoves_GenModelXi
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_b0.hex_f8.Def_Formalism_LocalToGlobal_PairingIndexBounds_ModelLatticeMoves_ModelIndexPairings_HeisenbergUnitaryHolds
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_d4.hex_8d.Thm_Formalism_L2_Th1_F_opUComm
import Theorems.hex_ed.hex_2b.Thm_Formalism_L2_Th1_H_interReps
import Theorems.hex_e5.hex_ff.Thm_Formalism_L2_Th1_H_opUComm
import Theorems.hex_93.hex_4e.Thm_Formalism_L2_Th1_H_semiCharBasic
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
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Mv
open Formalism.L2.Th1.H
namespace Formalism.L2.PairingIndexBounds.Mv
theorem _root_.solution : InterSelf := by
  intro V _ _ H α Λ hH hΛ θ hθ
  funext z
  have hS : IsReps Λ Λ {0} := by
    refine ⟨fun x hx => ?_, fun x hx y hy _ => ?_, fun y hy => ⟨0, by simp, by simpa using hy⟩⟩
    · rw [Finset.mem_singleton] at hx; rw [hx]; exact Λ.zero_mem
    · rw [Finset.mem_singleton] at hx hy; rw [hx, hy]
  rw [interReps V H hH Λ Λ α hΛ θ hθ {0} hS z]
  have h1 : relIdx Λ Λ = 1 := by simp [relIdx]
  have hA0 := (semiCharBasic V H hH Λ α hΛ).1
  simp only [h1, Nat.cast_one, Real.sqrt_one, Complex.ofReal_one, inv_one, one_mul, sumU, Finset.sum_singleton, hA0]
  exact (opUComm V H hH θ z).1
end Formalism.L2.PairingIndexBounds.Mv
