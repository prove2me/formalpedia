-- Prove2me | solution 1 for GlobalTheory.FiltrationEquivalenceRelation.posC_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T00:52:14.741435+00:00
-- url     : https://prove2.me/submissions/8130ac41-42fb-476b-8fad-d9f5a79cfb3c

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_7f.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemOrthSucc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FiltrationEquivalenceRelation
open Formalism.BasicNotions.TH
open scoped InnerProductSpace
variable {p q : ℕ}
namespace GlobalTheory.FiltrationEquivalenceRelation
theorem _root_.solution {lam : Ix p q → ℚ} (hl : IsParam lam) {a b : Ix p q} :
    posC a b ↔ sameBlock a b ∧ lam b < lam a := by
  refine ⟨fun h => ⟨posC_sb h, hl.2.1 a b h⟩, fun h => ?_⟩
  rcases sb_tri h.1 with h1 | h1 | h1
  · subst h1; exact absurd h.2 (lt_irrefl _)
  · exact h1
  · exact absurd (hl.2.1 _ _ h1) (lt_asymm h.2)
end GlobalTheory.FiltrationEquivalenceRelation
