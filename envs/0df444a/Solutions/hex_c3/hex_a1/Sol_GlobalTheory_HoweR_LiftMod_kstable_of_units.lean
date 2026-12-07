-- Prove2me | solution 1 for GlobalTheory.HoweR.LiftMod.kstable_of_units
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T10:46:57.62324+00:00
-- url     : https://prove2.me/submissions/6ebe443e-13cd-47a7-9940-f22591751b6a

import Mathlib
import Definitions.hex_b6.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ActAtApply
import Definitions.hex_61.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemTensSpanOfKilled
import Definitions.hex_6c.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHighestWeightLiftModStableSubspace
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_d8.hex_5f.Thm_GlobalTheory_SplitPlace_smul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open Formalism.BasicNotions.TH GlobalTheory.FockAlg GlobalTheory.RealLift GlobalTheory.HoweR
open GlobalTheory GlobalTheory.HoweR GlobalTheory.HoweR.LiftMod
namespace GlobalTheory.HoweR.LiftMod
theorem _root_.solution {p q : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] (act : Mat p q →ₗ[ℂ] Module.End ℂ V)
    (U : Submodule ℂ V) (h : ∀ a b : Ix p q, a.isLeft = b.isLeft → ∀ u ∈ U, units act a b u ∈ U) : KStable act U := by
  intro X hX u hu
  have hXs : X = ∑ a, ∑ b, X a b • Eab a b := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single X]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [Eab, Matrix.smul_single, smul_eq_mul, mul_one]
  rw [hXs, map_sum, LinearMap.sum_apply]
  refine U.sum_mem fun a _ => ?_
  rw [map_sum, LinearMap.sum_apply]
  refine U.sum_mem fun b _ => ?_
  rw [map_smul, LinearMap.smul_apply]
  by_cases hab : sameBlock a b
  · refine U.smul_mem _ (h a b ?_ u hu)
    rcases a with a | a <;> rcases b with b | b
    · rfl
    · exact (hab : False).elim
    · exact (hab : False).elim
    · rfl
  · rw [hX a b hab, zero_smul]; exact U.zero_mem
end GlobalTheory.HoweR.LiftMod
