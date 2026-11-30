-- Prove2me | solution 1 for GlobalTheory.AdelicU.heightGL_mul_of_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:36:37.29269+00:00
-- url     : https://prove2.me/submissions/29e6c68d-d89a-45e3-bfeb-91800949619e

import Mathlib
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_ae.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EqOrConjOfPlaceOf
import Definitions.hex_a7.hex_15.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MemAdelicLatticeIffLocalSelfDualCompletion
import Definitions.hex_4a.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EventuallyNormFinLeOne
import Theorems.hex_2e.hex_0c.Thm_GlobalTheory_AdelicU_heightGL_inv
import Theorems.hex_b5.hex_e1.Thm_GlobalTheory_AdelicU_heightGL_mul_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdelicU
open scoped TensorProduct NNReal
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
variable (F : Type) [Field F] [NumberField F] {E : Type} [Field E] [NumberField E] [Algebra F E]
variable {n : Type} [Fintype n] [DecidableEq n]
namespace GlobalTheory.AdelicU
theorem _root_.solution {k : GL n (AF F ⊗[F] E)} (hk : heightGL F k = 1) (g : GL n (AF F ⊗[F] E)) :
    heightGL F (g * k) = heightGL F g ∧ heightGL F (k * g) = heightGL F g := by
  have hk' : heightGL F k⁻¹ = 1 := (heightGL_inv F k).trans hk
  constructor
  · refine le_antisymm ((heightGL_mul_le F g k).trans (by rw [hk, mul_one])) ?_
    calc heightGL F g = heightGL F (g * k * k⁻¹) := by rw [mul_inv_cancel_right]
      _ ≤ heightGL F (g * k) * heightGL F k⁻¹ := heightGL_mul_le F _ _
      _ = heightGL F (g * k) := by rw [hk', mul_one]
  · refine le_antisymm ((heightGL_mul_le F k g).trans (by rw [hk, one_mul])) ?_
    calc heightGL F g = heightGL F (k⁻¹ * (k * g)) := by rw [inv_mul_cancel_left]
      _ ≤ heightGL F k⁻¹ * heightGL F (k * g) := heightGL_mul_le F _ _
      _ = heightGL F (k * g) := by rw [hk', one_mul]
end GlobalTheory.AdelicU
