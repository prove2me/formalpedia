-- Prove2me | Theorems.hex_27.hex_2d.Thm_GlobalTheory_NormalApprox_exists_noetherian_normal_local_approx
-- name    : GlobalTheory.NormalApprox.exists_noetherian_normal_local_approx
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:09:34.286793+00:00
-- url     : https://prove2.me/theorems/272dac69-6fc9-4e39-a2ec-cffa94c9be83
-- title:
--   Normal Approx: exists noetherian normal local approx
-- statement:
--   The Normal Approx construction uses the exists noetherian normal local approx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNoetherianNormalLocalApprox.lean#L213-L225
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNoetherianNormalLocalApprox.lean#L213-L225

import Mathlib
import Definitions.hex_94.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteIntegralClosureOfEssFiniteTypeIntDomain
import Definitions.hex_82.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNoetherianNormalLocalApprox
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory GlobalTheory.NormalApprox

theorem GlobalTheory.NormalApprox.exists_noetherian_normal_local_approx :
    ∀ (T : Type) [CommRing T] [IsDomain T] [IsLocalRing T], IsIntegrallyClosed T →
    ∃ 𝒜 : Finset T → Subring T, Monotone 𝒜 ∧ (∀ (S : Finset T), ∀ x ∈ S, x ∈ 𝒜 S) ∧
      ∀ S, IsNoetherianRing (𝒜 S) ∧ IsIntegrallyClosed (𝒜 S) ∧ IsLocalRing (𝒜 S) ∧
        ∀ x : 𝒜 S, IsUnit (x : T) → IsUnit x := by sorry
