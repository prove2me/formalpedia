-- Prove2me | solution 1 for UpperTheory.Esk.Fin0Aux.iter
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:30:40.900121+00:00
-- url     : https://prove2.me/submissions/363fb6be-8dbd-40fe-a5be-2955a1c2c361

import Definitions.hex_b5.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ComplexMinusRealLineMeasureCoordinates
import Definitions.hex_1b.hex_5a.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_FiniteSystemProof
import Theorems.hex_53.hex_54.Thm_UpperTheory_Esk_Fin0Aux_step

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped NNReal
open UpperTheory UpperTheory.Esk UpperTheory.Esk.Fin0Aux
namespace UpperTheory.Esk.Fin0Aux
theorem _root_.solution (ν : Valuation ℂ ℝ≥0) (l : ℕ) (hl : l.Prime) (hνl : ν (l : ℂ) < 1) (x : ℂ) (hx : ν x < 1) :
    ∀ a : ℕ, ν ((1 + x) ^ (l ^ a) - 1) ≤ max (ν (l : ℂ)) (ν x) ^ a * ν x := by
  intro a
  induction a with
  | zero => simp
  | succ a ih =>
    have e : (1 + x) ^ (l ^ (a + 1)) - 1 = (1 + ((1 + x) ^ (l ^ a) - 1)) ^ l - 1 := by
      rw [add_sub_cancel, ← pow_mul, ← pow_succ]
    rw [e]
    have hθ : max (ν (l : ℂ)) (ν x) ≤ 1 := max_le hνl.le hx.le
    have hya : ν ((1 + x) ^ (l ^ a) - 1) ≤ ν x :=
      ih.trans (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le hθ))
    calc _ ≤ max (ν (l : ℂ)) (ν ((1 + x) ^ (l ^ a) - 1)) * ν ((1 + x) ^ (l ^ a) - 1) :=
          step ν l hl _ (hya.trans hx.le)
      _ ≤ max (ν (l : ℂ)) (ν x) * (max (ν (l : ℂ)) (ν x) ^ a * ν x) :=
          mul_le_mul (max_le_max le_rfl hya) ih zero_le zero_le
      _ = max (ν (l : ℂ)) (ν x) ^ (a + 1) * ν x := by ring
end UpperTheory.Esk.Fin0Aux
