-- Prove2me | Theorems.hex_3f.hex_19.Thm_GlobalTheory_GO_EighthRoots_exists_fields_ok_prime
-- name    : GlobalTheory.GO.EighthRoots.exists_fields_ok_prime
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:09:47.230086+00:00
-- url     : https://prove2.me/theorems/3f19f102-2921-5cf5-8a66-ee19bf6146a2
-- title:
--   Eighth Roots: exists fields ok prime
-- statement:
--   The Eighth Roots construction uses the exists fields ok prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsFieldsOkEleven.lean#L236-L241
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsFieldsOkEleven.lean#L236-L241

import Mathlib
import Definitions.hex_1e.hex_47.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPlTieOfCore
import Definitions.hex_b5.hex_32.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsFieldsOkEleven
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.L2.Col Formalism.BasicNotions
noncomputable section
open GlobalTheory GlobalTheory.GO GlobalTheory.GO.EighthRoots

theorem GlobalTheory.GO.EighthRoots.exists_fields_ok_prime :
    ∃ (X : Fields) (p : ℕ), X.Ok ∧ IsGalois ℚ X.E ∧ (∀ s t : X.E ≃ₐ[ℚ] X.E, s * t = t * s) ∧ p.Prime ∧ 5 ≤ p ∧
      Algebra.IsUnramifiedIn (𝓞 X.E) (Ideal.span {(p : ℤ)}) ∧ (Ideal.span {((p : ℕ) : 𝓞 X.Kq)}).IsPrime ∧
      ∀ Q : HeightOneSpectrum (𝓞 X.E), ((p : ℕ) : 𝓞 X.E) ∈ Q.asIdeal → Q ≠ conjPrime₂ Q := by sorry
