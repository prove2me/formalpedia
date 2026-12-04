-- Prove2me | Theorems.hex_05.hex_72.Thm_GlobalTheory_BKReal_sum_frob
-- name    : GlobalTheory.BKReal.sum_frob
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:55:51.209777+00:00
-- url     : https://prove2.me/theorems/0572ea2d-4079-5429-8ced-8e220eefe938
-- title:
--   BKReal: sum frob
-- statement:
--   The BKReal construction uses the sum frob property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/RealisesUnitPow.lean#L88-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/RealisesUnitPow.lean#L88-L96

import Mathlib
import Definitions.hex_f8.hex_36.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NormLeOneOfMemOL
import Definitions.hex_26.hex_b1.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_RealisesUnitPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.Prism
open scoped Formalism.Per
open GlobalTheory GlobalTheory.BKReal
variable {l : ℕ} [hl : Fact l.Prime]

theorem GlobalTheory.BKReal.sum_frob {T J : Type} [AddCommGroup T] [Module ℤ_[l] T] [Fintype J] (β : J → T) {d : Ainf l}
    (hd : d ≠ 0) (x m : J → Ainf l) (k r : ℕ)
    (h : ∀ i, d ^ r * (d ^ k * WittVector.frobenius (x i)) = d ^ r * m i) :
    inclW l d ^ k • TensorProduct.map (frobW l).toLinearMap LinearMap.id (∑ i, inclW l (x i) ⊗ₜ[ℤ_[l]] β i) =
      ∑ i, inclW l (m i) ⊗ₜ[ℤ_[l]] β i := by sorry
