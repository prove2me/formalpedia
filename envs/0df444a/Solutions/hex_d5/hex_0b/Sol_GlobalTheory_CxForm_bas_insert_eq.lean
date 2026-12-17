-- Prove2me | solution 1 for GlobalTheory.CxForm.bas_insert_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T12:35:15.45506+00:00
-- url     : https://prove2.me/submissions/cf511d73-d9d6-46cd-9e4f-8cec4866cba8

import Mathlib
import Definitions.hex_ba.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsTorusActionRot
import Definitions.hex_f7.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_BasSingleMulSelf
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_d4.hex_b2.Thm_GlobalTheory_CxForm_bas_mul
import Theorems.hex_50.hex_2a.Thm_GlobalTheory_Forms_IsBalanced_smul_smul
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MeasureTheory
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ContDiff
open GlobalTheory GlobalTheory.CxForm
namespace GlobalTheory.CxForm
theorem _root_.solution {n : ℕ} {a : Fin (n + n)} {s : Finset (Fin (n + n))} (h : a ∉ s) :
    ∃ ε : ℤˣ, bas n (insert a s) = ε • (bas n {a} * bas n s) := by
  obtain ⟨ε, e⟩ := bas_mul (n := n) (S := {a}) (T := s) (Finset.disjoint_singleton_left.2 h)
  refine ⟨ε, ?_⟩
  rw [e, smul_smul, Int.units_mul_self, one_smul, Finset.insert_eq]
end GlobalTheory.CxForm
