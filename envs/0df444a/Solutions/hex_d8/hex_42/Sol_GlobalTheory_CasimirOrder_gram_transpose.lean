-- Prove2me | solution 1 for GlobalTheory.CasimirOrder.gram_transpose
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:30:49.65291+00:00
-- url     : https://prove2.me/submissions/88d3f651-be00-4282-9899-d6c01ad79280

import Mathlib
import Definitions.hex_70.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramPosSemidefOfIntForm
import Definitions.hex_a5.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjugateGramSymm
import Theorems.hex_28.hex_0f.Thm_GlobalTheory_CasimirOrder_form_apply
import Theorems.hex_23.hex_b8.Thm_GlobalTheory_CasimirOrder_form_symm
import Theorems.hex_50.hex_90.Thm_GlobalTheory_CasimirOrder_gram_eq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CasimirOrder.form_apply

set_option autoImplicit false
open GlobalTheory GlobalTheory.CasimirOrder
open Matrix
variable {O : Type} [Ring O]
variable {r : ℕ}
namespace GlobalTheory.CasimirOrder
theorem _root_.solution {x : Fin r → O} {s : O →+ O} {φ : O →+ ℤ} (hs : ∀ a b, s (a * b) = s b * s a)
    (hss : ∀ a, s (s a) = a) (hφs : ∀ a, φ (s a) = φ a) : (gram x s φ)ᵀ = gram x s φ := by
  ext i j
  simp only [transpose_apply, gram_eq, of_apply]
  exact form_symm hs hss hφs _ _
end GlobalTheory.CasimirOrder
