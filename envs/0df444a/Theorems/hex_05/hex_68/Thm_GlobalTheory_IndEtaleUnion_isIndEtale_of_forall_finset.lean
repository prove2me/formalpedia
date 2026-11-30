-- Prove2me | Theorems.hex_05.hex_68.Thm_GlobalTheory_IndEtaleUnion_isIndEtale_of_forall_finset
-- name    : GlobalTheory.IndEtaleUnion.isIndEtale_of_forall_finset
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:01:47.335802+00:00
-- url     : https://prove2.me/theorems/0568d3e6-0db6-565b-b00d-7db7d24b4955
-- title:
--   Ind Etale Union: is Ind Etale of forall finset
-- statement:
--   The Ind Etale Union construction uses the is Ind Etale of forall finset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/IsIndEtaleOfForallFinset.lean#L52-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/IsIndEtaleOfForallFinset.lean#L52-L69

import Mathlib
import Definitions.hex_60.hex_57.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_ProjectiveSpaceOverSpec
import Definitions.hex_d0.hex_92.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsIndEtaleOfForallFinset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits
noncomputable section
open GlobalTheory GlobalTheory.IndEtaleUnion
variable (A S : Type) [CommRing A] [CommRing S] [Algebra A S]
variable {A S}

theorem GlobalTheory.IndEtaleUnion.isIndEtale_of_forall_finset (A S : Type) [CommRing A] [CommRing S] [Algebra A S]
    (h : ∀ s : Finset S, ∃ T : Subalgebra A S, Algebra.Etale A T ∧ (s : Set S) ⊆ T) :
    GlobalTheory.IndefiniteRowSideFullHecke.ProjectiveSpaceOverSpec.IsIndEtale (algebraMap A S) := by sorry
