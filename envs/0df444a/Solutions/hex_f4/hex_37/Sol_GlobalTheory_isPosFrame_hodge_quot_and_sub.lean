-- Prove2me | solution 1 for GlobalTheory.isPosFrame_hodge_quot_and_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:52:09.068162+00:00
-- url     : https://prove2.me/submissions/57bab4b8-ae99-478e-a780-8a65becea631

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_25.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeFrameGramPositive
import Theorems.hex_c6.hex_56.Thm_GlobalTheory_HermFrame_IsHermFrame_mContDiffAt
import Theorems.hex_3c.hex_26.Thm_GlobalTheory_HermFrame_opNorm_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HermFrame.opNorm_zero



set_option autoImplicit false
open Matrix Complex ComplexConjugate GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HodgeFrameGram
open scoped ComplexOrder ContDiff
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ (ι : Type) [Fintype ι] (p q : ℕ) (U : Set (ι → ℂ))
    (ψ : (ι → ℂ) → Matrix (Fin q ⊕ Fin p) (Fin q ⊕ Fin p) ℂ) (a b : ℝ),
    IsHodgeFrame U ψ → 0 < a → 0 < b →
      IsPosFrame U (fun x => (a : ℂ) • quotGram (ψ x)) ∧
        IsPosFrame U (fun x => (b : ℂ) • -subGram (ψ x)) := by
  intro ι _ p q U ψ a b h ha hb
  have hu : ∀ z ∈ U, IsUnit (subGram (ψ z)).det := fun z hz => by
    have h1 : IsUnit (subGram (ψ z)) := by simpa using (h.neg_sub z hz).isUnit.neg
    exact (Matrix.isUnit_iff_isUnit_det _).1 h1
  have ha' : (0 : ℂ) < (a : ℂ) := by exact_mod_cast ha
  have hb' : (0 : ℂ) < (b : ℂ) := by exact_mod_cast hb
  refine ⟨⟨h.isHermFrame.isOpen, fun i j z hz => ?_, fun z hz => (h.pos_quot z hz).smul ha'⟩,
    ⟨h.isHermFrame.isOpen, fun i j z hz => ?_, fun z hz => (h.neg_sub z hz).smul hb'⟩⟩
  · exact (MContDiffAt.smul (f := fun _ => (a : ℂ)) contDiffAt_const
      ((h.isHermFrame.mContDiffAt hz).quotGram (hu z hz)) i j).contDiffWithinAt
  · exact (MContDiffAt.smul (f := fun _ => (b : ℂ)) contDiffAt_const
      (h.isHermFrame.mContDiffAt hz).subGram.neg i j).contDiffWithinAt
end GlobalTheory
