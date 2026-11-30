-- Prove2me | Theorems.hex_0c.hex_8c.Thm_GlobalTheory_FinTrace_finsum_doubleCoset_conj
-- name    : GlobalTheory.FinTrace.finsum_doubleCoset_conj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:15:33.890158+00:00
-- url     : https://prove2.me/theorems/0c8c71ab-7e90-515c-94c7-e8587fb9882b
-- title:
--   Fin Trace: finsum double Coset conj
-- statement:
--   The Fin Trace construction uses the finsum double Coset conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnfoldedEqOrbitalReps.lean#L126-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnfoldedEqOrbitalReps.lean#L126-L171

import Mathlib
import Definitions.hex_93.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MaxWeightGL1EqOne
import Definitions.hex_5b.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerEquivLocPart
import Definitions.hex_ca.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MassFormulaConjugationActionStatement
import Definitions.hex_5c.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbitSumLocalParts
import Definitions.hex_0e.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnfoldedEqOrbitalReps
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical
open GlobalTheory GlobalTheory.FinTrace

theorem GlobalTheory.FinTrace.finsum_doubleCoset_conj {G : Type} [Group G] (A B K : Subgroup G) (f : G → ℂ)
    (hf : ∀ k ∈ K, ∀ k' ∈ K, ∀ g, f (k * g * k') = f g) (a ρA ρB : G)
    (hAB : ∀ y, y ∈ A ↔ a⁻¹ * y * a ∈ B) (hA : ∀ y ∈ A, y * ρA = ρA * y) (hρ : a⁻¹ * ρA * a = ρB) :
    ∑ᶠ q : DoubleCoset.Quotient (A : Set G) (K : Set G),
        (1 / (Nat.card (GlobalTheory.LKLoc.locPart A K (Quotient.out q)) : ℂ)) * f ((Quotient.out q)⁻¹ * ρA * Quotient.out q) =
      ∑ᶠ q : DoubleCoset.Quotient (B : Set G) (K : Set G),
        (1 / (Nat.card (GlobalTheory.LKLoc.locPart B K (Quotient.out q)) : ℂ)) * f ((Quotient.out q)⁻¹ * ρB * Quotient.out q) := by sorry
