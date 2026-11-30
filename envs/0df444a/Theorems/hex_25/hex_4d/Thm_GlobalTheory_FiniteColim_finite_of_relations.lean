-- Prove2me | Theorems.hex_25.hex_4d.Thm_GlobalTheory_FiniteColim_finite_of_relations
-- name    : GlobalTheory.FiniteColim.finite_of_relations
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T18:48:07.201752+00:00
-- url     : https://prove2.me/theorems/254d14be-64e6-51ad-9de9-b34abba2609c
-- title:
--   Finite Colim: finite of relations
-- statement:
--   The Finite Colim construction uses the finite of relations property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventuallyFiniteBaseChangeFilteredColimit.lean#L41-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventuallyFiniteBaseChangeFilteredColimit.lean#L41-L64

import Mathlib
import Definitions.hex_cc.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZModTorsorIff
import Definitions.hex_fc.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyFiniteBaseChangeFilteredColimit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.FiniteColim
open MvPolynomial
variable {R S A : Type} [CommRing R] [CommRing S] [CommRing A] [Algebra R S] [Algebra R A]

theorem GlobalTheory.FiniteColim.finite_of_relations {n : ℕ} {L : Type} [Fintype L] (φ : MvPolynomial (Fin n) R →ₐ[R] A)
    (hφ : Function.Surjective φ) (rel : L → MvPolynomial (Fin n) R) (hrel : ∀ l, φ (rel l) = 0)
    (q : Fin n → Polynomial S) (hq : ∀ i, (q i).Monic) (G : Fin n → L → MvPolynomial (Fin n) S)
    (hG : ∀ i, Polynomial.aeval (X i : MvPolynomial (Fin n) S) (q i) =
      ∑ l, G i l * MvPolynomial.map (algebraMap R S) (rel l)) :
    Module.Finite S (S ⊗[R] A) := by sorry
