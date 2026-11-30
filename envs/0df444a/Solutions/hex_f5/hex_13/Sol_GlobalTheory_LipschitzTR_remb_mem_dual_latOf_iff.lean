-- Prove2me | solution 1 for GlobalTheory.LipschitzTR.remb_mem_dual_latOf_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-24T18:46:53.109822+00:00
-- url     : https://prove2.me/submissions/7e4c9f6c-da25-4f23-b162-a1071898dbb8

import Mathlib
import Definitions.hex_05.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RembApply
import Definitions.hex_75.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FinrankMulDiscrRpowLeSumSqOfMemTraceDual
import Definitions.hex_07.hex_46.Def_Formalism_LatticeTheta_Statement
import Definitions.hex_73.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualLatticeImageEqLatticeImageTraceDual
import Theorems.hex_ca.hex_77.Thm_GlobalTheory_LipschitzTR_inner_remb_eq_trace
import Theorems.hex_f7.hex_e9.Thm_GlobalTheory_LipschitzTR_mem_latOf
import Theorems.hex_61.hex_2f.Thm_GlobalTheory_LipschitzTR_remb_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LipschitzTR.remb_apply



set_option autoImplicit false
open NumberField nonZeroDivisors MeasureTheory GlobalTheory.LipschitzTR GlobalTheory.IndefiniteRowSideFullHecke.TraceDualDifferent
open scoped FourierTransform RealInnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.LipschitzTR
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
namespace GlobalTheory.LipschitzTR
theorem _root_.solution (N : FractionalIdeal (𝓞 F)⁰ F) (hN : N ≠ 0) (ν : F) :
    remb F ν ∈ Formalism.H.dual (latOf N) ↔ ν ∈ FractionalIdeal.dual ℤ ℚ N := by
  rw [Formalism.H.dual, LinearMap.BilinForm.mem_dualSubmodule, FractionalIdeal.mem_dual hN]
  constructor
  · intro h a ha
    obtain ⟨z, hz⟩ := Submodule.mem_one.mp (h (remb F a) ((mem_latOf N _).mpr ⟨a, ha, rfl⟩))
    refine ⟨z, ?_⟩
    rw [Algebra.traceForm_apply]
    have : ((z : ℚ) : ℝ) = ((Algebra.trace ℚ F (ν * a) : ℚ) : ℝ) := by
      have h2 : ((z : ℤ) : ℝ) = ⟪remb F ν, remb F a⟫ := by simpa using hz
      rw [inner_remb_eq_trace] at h2
      exact_mod_cast h2
    exact_mod_cast this
  · intro h y hy
    obtain ⟨a, ha, rfl⟩ := (mem_latOf N y).mp hy
    obtain ⟨z, hz⟩ := h a ha
    rw [Algebra.traceForm_apply] at hz
    refine Submodule.mem_one.mpr ⟨z, ?_⟩
    rw [show (innerₗ (RSp F)) (remb F ν) (remb F a) = ⟪remb F ν, remb F a⟫ from rfl,
      inner_remb_eq_trace, ← hz]
    simp
end GlobalTheory.LipschitzTR
