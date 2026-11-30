-- Prove2me | Theorems.hex_03.hex_e0.Thm_GlobalTheory_T_exists_section_not_in_set
-- name    : GlobalTheory.T.exists_section_not_in_set
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:20:27.372827+00:00
-- url     : https://prove2.me/theorems/03e0f8a7-013c-50b1-9a54-f211a12f09cc
-- title:
--   T: exists section not in set
-- statement:
--   The T construction uses the exists section not in set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsSectionNotInSetStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsSectionNotInSetStatement.lean#L7-L8

import Mathlib
import Definitions.hex_04.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsSectionNotInSet
import Mathlib
import Definitions.hex_af.hex_35.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsSectionNotInSetStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_section_not_in_set : ∀ (R : Type) [CommRing R] [IsDomain R] [IsDedekindDomain R] (M : Type) [AddCommGroup M] [Module R M], (∀ (a : R) (m : M), a ≠ 0 → a • m = 0 → m = 0) → ∀ t : M, t ≠ 0 → ∀ d₀ : R, d₀ ≠ 0 → (∀ (x d : R) (u : M), d ≠ 0 → d • u = x • t → d ∣ d₀ * x) → ∀ (V : Set M) (P : Ideal R), P.IsMaximal → P ≠ ⊥ → (∀ u ∈ V, ∀ c e : R, e ≠ 0 → (∀ π ∈ P, e ∣ c * π) → ∃ u' : M, e • u' = c • u) → ∃ (x : R) (u : M), d₀ • u = x • t ∧ u ∉ V := by sorry
