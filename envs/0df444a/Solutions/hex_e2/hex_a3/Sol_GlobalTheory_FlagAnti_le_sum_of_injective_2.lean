-- Prove2me | solution 2 for GlobalTheory.FlagAnti.le_sum_of_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T19:46:08.343599+00:00
-- url     : https://prove2.me/submissions/0cd646f7-7a7b-4979-ad82-549f575a3e5d

import Mathlib
import Definitions.hex_b1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperFact
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Definitions.hex_71.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RenameSwapAtMonomial
import Theorems.hex_b5.hex_65.Thm_GlobalTheory_FlagAnti_sum_range_le_sum
import Theorems.hex_6b.hex_88.Thm_ReciprocityTheory_AnForm_R_WData_image


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.FlagPoly Formalism.DegreeFormula
open GlobalTheory GlobalTheory.FlagAnti
namespace GlobalTheory.FlagAnti
theorem _root_.solution {n : ℕ} {f : Fin n → ℕ} (hf : Function.Injective f) : n * (n - 1) / 2 ≤ ∑ i, f i := by
  have h := sum_range_le_sum n (Finset.univ.image f)
    (by rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin])
  rw [Finset.sum_image (fun x _ y _ h => hf h), Finset.sum_range_id] at h
  exact h
end GlobalTheory.FlagAnti
