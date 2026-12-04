-- Prove2me | solution 1 for GlobalTheory.PositionRel.isKC_comm_PC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T11:28:44.128049+00:00
-- url     : https://prove2.me/submissions/a0759ade-e70c-485d-8894-7ab1c2520d13

import Mathlib
import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
import Definitions.hex_f5.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiltrationStepFromSectionKernel
import Theorems.hex_80.hex_30.Thm_GlobalTheory_PositionRel_sameBlock_of_not
import Theorems.hex_db.hex_4e.Thm_P2M_GlobalTheory_PositionRel_sameBlock_symm__e2acd6b4a8f2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult
open GlobalTheory GlobalTheory.PositionRel
variable {R S : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
namespace GlobalTheory.PositionRel
theorem _root_.solution {X Y : Mat R S} (hX : IsPC X) (hY : IsPC Y) : IsKC (X * Y - Y * X) := by
  intro u v huv
  have h1 : ∀ (A B : Mat R S), IsPC A → IsPC B → (A * B) u v = 0 := by
    intro A B hA hB
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun w _ => ?_
    by_cases huw : sameBlock u w
    · rw [hA u w huw, zero_mul]
    · rw [hB w v (sameBlock_of_not (fun h => huw (sameBlock_symm' h)) huv), mul_zero]
  rw [Matrix.sub_apply, h1 X Y hX hY, h1 Y X hY hX, sub_zero]
end GlobalTheory.PositionRel
