-- Prove2me | solution 1 for IsAdmissiblePath.hasDerivWithinAt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:26:03.021533+00:00
-- url     : https://prove2.me/submissions/833a99b2-ba0c-4290-99ac-86f819c4eeb7

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Metric Filter Topology Complex
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
open IsAdmissiblePath
variable {b : ℝ} {U : ℝ → E →L[ℂ] E}
namespace IsAdmissiblePath
theorem _root_.solution (hU : IsAdmissiblePath b U) :
    ∀ t ∈ Icc 0 b, HasDerivWithinAt U (I • (U t * generator U b t)) (Icc 0 b) t := by
  intro t ht
  have hd : HasDerivWithinAt U (derivWithin U (Icc 0 b) t) (Icc 0 b) t :=
    ((hU.contDiff.differentiableOn one_ne_zero) t ht).hasDerivWithinAt
  convert hd using 1
  have hu := Unitary.mul_star_self_of_mem (hU.unitary t ht)
  simp only [generator]
  rw [mul_smul_comm, ← mul_assoc, hu, one_mul, smul_smul, show I * -I = 1 by
    rw [mul_neg, I_mul_I, neg_neg], one_smul]
end IsAdmissiblePath
