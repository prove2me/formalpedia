-- Prove2me | solution 1 for Formalism.WachCohomologyFacts.LaurentOrder.level_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T18:29:46.026609+00:00
-- url     : https://prove2.me/submissions/c7f14141-6d29-4615-b13d-d8498ffdc346

import Definitions.hex_43.hex_34.Def_Formalism_FrobeniusContraction_StatementB
import Definitions.hex_cd.hex_05.Def_Formalism_FrobeniusContraction_FrobeniusContractionProofs_LowestComponent

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.WachCohomologyFacts.TopB
open Formalism Formalism.WachCohomologyFacts Formalism.WachCohomologyFacts.LaurentOrder
variable {k : Type} [Field k]
variable {ℓ : ℕ} (P : PsiData k ℓ)
namespace Formalism.WachCohomologyFacts.LaurentOrder
theorem _root_.solution (hℓ : 1 ≤ ℓ) (b : ℤ) :
    ∃ m c : ℤ, b = ℓ * m + c ∧ 2 - (ℓ : ℤ) ≤ c ∧ c ≤ 1 := by
  have hpos : (0 : ℤ) < ℓ := by exact_mod_cast hℓ
  have h1 := Int.mul_ediv_add_emod (b + ℓ - 2) ℓ
  have h2 := Int.emod_nonneg (b + ℓ - 2) hpos.ne'
  have h3 := Int.emod_lt_of_pos (b + ℓ - 2) hpos
  refine ⟨(b + ℓ - 2) / ℓ, b - ℓ * ((b + ℓ - 2) / ℓ), by ring, ?_, ?_⟩ <;> linarith
end Formalism.WachCohomologyFacts.LaurentOrder
