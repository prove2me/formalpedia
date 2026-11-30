-- Prove2me | Theorems.hex_46.hex_4e.Thm_P2M_Formalism_WachCohomologyFacts_LaurentOrder___lift_6bd90f6cebc9
-- name    : P2M_Formalism_WachCohomologyFacts_LaurentOrder___lift_6bd90f6cebc9
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T22:35:20.712718+00:00
-- url     : https://prove2.me/theorems/464ee5c8-9af6-4bbb-83a8-5de9257b69a0
-- title:
--   P2 M Formalism Wach Cohomology Facts Laurent Order   lift 6bd90f6cebc9: P2 M Formalism Wach Cohomology Facts Laurent Order   lift 6bd90f6cebc9
-- statement:
--   The P2 M Formalism Wach Cohomology Facts Laurent Order   lift 6bd90f6cebc9 construction uses the P2 M Formalism Wach Cohomology Facts Laurent Order   lift 6bd90f6cebc9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/LowestComponent.lean#L247-L271
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/LowestComponent.lean#L247-L271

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

theorem P2M_Formalism_WachCohomologyFacts_LaurentOrder___lift_6bd90f6cebc9 (hℓ : 1 ≤ ℓ) {b : ℤ} (hd : ¬ (ℓ : ℤ) ∣ b - 1) (α : k) :
    ∃ x : LaurentSeries k, Ord b x ∧ P.ψ x = 0 ∧ x.coeff b = α := by sorry

alias «Formalism».«WachCohomologyFacts».«LaurentOrder».«ψ_lift» := P2M_Formalism_WachCohomologyFacts_LaurentOrder___lift_6bd90f6cebc9
