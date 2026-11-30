-- Prove2me | Theorems.hex_2e.hex_62.Thm_GlobalTheory_EmbConj_exists_lift
-- name    : GlobalTheory.EmbConj.exists_lift
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T08:37:41.122324+00:00
-- url     : https://prove2.me/theorems/2e62c16b-7631-458f-bf8f-52726709d2ca
-- title:
--   Emb Conj: exists lift
-- statement:
--   The Emb Conj construction uses the exists lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsIsomComp.lean#L48-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsIsomComp.lean#L48-L68

import Mathlib
import Definitions.hex_44.hex_db.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasisOfBot
import Definitions.hex_0a.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicRingHomEqCanonical
import Definitions.hex_b1.hex_19.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ValuationCoeEqNorm
import Definitions.hex_a6.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsIsomComp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
open GlobalTheory GlobalTheory.EmbConj
open GlobalTheory.PadicComplexHost
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.EmbConj.exists_lift {Λ : Type} [CommRing Λ] [Algebra ℤ_[p] Λ] [Module.Finite ℤ_[p] Λ]
    (t : Λ →+* 𝓞_ℂ_[p]) : ∃ φ : Λ →+* PadicAlgCl p,
      (∀ x, algebraMap (PadicAlgCl p) ℂ_[p] (φ x) = ((t x : 𝓞_ℂ_[p]) : ℂ_[p])) ∧
      φ.comp (algebraMap ℤ_[p] Λ) = algebraMap ℤ_[p] (PadicAlgCl p) := by sorry
