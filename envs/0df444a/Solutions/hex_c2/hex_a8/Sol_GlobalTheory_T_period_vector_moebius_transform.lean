-- Prove2me | solution 1 for GlobalTheory.T.period_vector_moebius_transform
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T01:37:53.376401+00:00
-- url     : https://prove2.me/submissions/4ad9f40f-3090-4fb9-aac5-6efdf73ef097

import Mathlib
import Definitions.hex_68.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodVectorMoebiusTransform
import Mathlib
import Definitions.hex_eb.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapApply
import Definitions.hex_69.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodVectorMoebiusTransformStatement
import Theorems.hex_a8.hex_12.Thm_GlobalTheory_TorsionForm_per_vecMul_den_inv_eq_per_moeb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {g : ℕ} (γ : Sp g) (T : Matrix (Fin g) (Fin g) ℂ) (x : Fl g), IsUnit (den γ T) → per T x ᵥ* (den γ T)⁻¹ = per (moeb γ T) (x ᵥ* (γ⁻¹).mat) := by
  first | exact @GlobalTheory.TorsionForm.per_vecMul_den_inv_eq_per_moeb | exact GlobalTheory.TorsionForm.per_vecMul_den_inv_eq_per_moeb | (intros; apply GlobalTheory.TorsionForm.per_vecMul_den_inv_eq_per_moeb <;> assumption)
end _root_.GlobalTheory.T
