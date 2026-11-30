-- Prove2me | Theorems.hex_34.hex_58.Thm_GlobalTheory_indEtale_isDomain_isIntegrallyClosed
-- name    : GlobalTheory.indEtale_isDomain_isIntegrallyClosed
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:28:26.067602+00:00
-- url     : https://prove2.me/theorems/3458ea25-7ac7-4ad6-9c80-98a752188ab7
-- title:
--   Global Theory: ind Etale is Domain is Integrally Closed
-- statement:
--   The Global Theory construction uses the ind Etale is Domain is Integrally Closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IndEtaleIsDomainIsIntegrallyClosed.lean#L83-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IndEtaleIsDomainIsIntegrallyClosed.lean#L83-L99

import Mathlib
import Definitions.hex_6e.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalizationAtPrimeIsDomainIsIntegrallyClos
import Definitions.hex_6c.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndEtaleIsDomainIsIntegrallyClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory

theorem GlobalTheory.indEtale_isDomain_isIntegrallyClosed :
    ∀ (R S : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [CommRing S] [Algebra R S]
      [Nontrivial S], (∃ (ι : Type) (_ : Preorder ι) (_ : IsDirected ι (· ≤ ·)) (_ : Nonempty ι)
        (Si : ι → Subalgebra R S), Monotone Si ∧ (∀ s : S, ∃ i, s ∈ Si i) ∧
        ∀ i, ∃ (A : Type) (_ : CommRing A) (_ : Algebra R A) (_ : Algebra.Etale R A)
          (q : Ideal A) (_ : q.IsPrime), Nonempty (Localization.AtPrime q ≃ₐ[R] Si i)) →
      IsDomain S ∧ IsIntegrallyClosed S := by sorry
