-- Prove2me | solution 1 for GlobalTheory.SmoothAutCheck.conj_fixed_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T04:21:19.557637+00:00
-- url     : https://prove2.me/submissions/d3bc2632-f5af-4832-9cf2-9fbe1e1c622e

import Mathlib
import Definitions.hex_bb.hex_5f.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedSmooth
import Definitions.hex_bf.hex_01.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_ConjAtFixedIff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.SmoothAutCheck
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
namespace GlobalTheory.SmoothAutCheck
theorem _root_.solution (hu : IsUnit H.det) (Z : Matrix (Fin n) (Fin n) ℂ) :
    -(H⁻¹ * Zᴴ * H) = Z ↔ Zᴴ * H + H * Z = 0 := by
  constructor
  · intro h
    have : H * Z = -(Zᴴ * H) := by
      conv_lhs => rw [← h]
      rw [mul_neg, ← mul_assoc, ← mul_assoc, mul_nonsing_inv _ hu, one_mul]
    rw [this, add_neg_cancel]
  · intro h
    have : Zᴴ * H = -(H * Z) := eq_neg_of_add_eq_zero_left h
    rw [mul_assoc, this, mul_neg, neg_neg, ← mul_assoc, nonsing_inv_mul _ hu, one_mul]
end GlobalTheory.SmoothAutCheck
