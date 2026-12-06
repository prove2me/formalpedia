-- Prove2me | Theorems.hex_20.hex_19.Thm_UpperTheory_V_X_Kato_basis
-- name    : UpperTheory.V.X.Kato.basis
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T19:12:38.180482+00:00
-- url     : https://prove2.me/theorems/20193d3d-8beb-5247-bba4-0a1672dc6c40
-- title:
--   Kato: basis
-- statement:
--   The Kato construction uses the basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LevelCohomology/KatoBasis.lean#L6-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LevelCohomology/KatoBasis.lean#L6-L33

import Mathlib
import Definitions.hex_ad.hex_d8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_QuotRepMk
import Definitions.hex_55.hex_21.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_KatoBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Published.Kato

theorem UpperTheory.V.X.Kato.basis :
    ∀ (l : ℕ) [Fact l.Prime] (E E' : IntermediateField ℚ_[l] (Qbar l)) [FiniteDimensional ℚ_[l] ↥E'], E ≤ E' → ∃ (d : ℕ) (ε : Fin d → Qbar l) (π : Fin d → (Qbar l →ₗ[↥E] ↥E)), (∀ x ∈ E', x = ∑ i, ε i * (π i x : Qbar l)) ∧ ∀ i, ContinuousOn (π i) (E' : Set (Qbar l)) := by sorry
