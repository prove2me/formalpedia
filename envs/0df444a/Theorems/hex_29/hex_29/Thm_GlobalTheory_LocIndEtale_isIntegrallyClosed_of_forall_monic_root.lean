-- Prove2me | Theorems.hex_29.hex_29.Thm_GlobalTheory_LocIndEtale_isIntegrallyClosed_of_forall_monic_root
-- name    : GlobalTheory.LocIndEtale.isIntegrallyClosed_of_forall_monic_root
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:23:29.603812+00:00
-- url     : https://prove2.me/theorems/2929ff84-66a9-5df6-87bd-bee9546b0fad
-- title:
--   Loc Ind Etale: is Integrally Closed of forall monic root
-- statement:
--   The Loc Ind Etale construction uses the is Integrally Closed of forall monic root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocIndEtaleIsDomainIsIntegrallyClosed.lean#L11-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocIndEtaleIsDomainIsIntegrallyClosed.lean#L11-L38

import Mathlib
import Definitions.hex_6c.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndEtaleIsDomainIsIntegrallyClosed
import Definitions.hex_71.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocIndEtaleIsDomainIsIntegrallyClosed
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
open GlobalTheory.LocIndEtale
open Polynomial

theorem GlobalTheory.LocIndEtale.isIntegrallyClosed_of_forall_monic_root (T : Type) [CommRing T] [IsDomain T]
    (h : ∀ f : Polynomial T, f.Monic → 0 < f.natDegree → ∃ x : T, f.eval x = 0) :
    IsIntegrallyClosed T := by sorry
