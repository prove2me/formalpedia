-- Prove2me | Theorems.hex_2b.hex_75.Thm_GlobalTheory_CompanionTheory_Ar_Sandwich_Sep_exists_sep_element
-- name    : GlobalTheory.CompanionTheory.Ar.Sandwich.Sep.exists_sep_element
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:14:55.335747+00:00
-- url     : https://prove2.me/theorems/2b756f54-e633-4773-a127-985560e1731c
-- title:
--   Sep: exists sep element
-- statement:
--   The Sep construction uses the exists sep element property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsEigenOpDiscr.lean#L94-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsEigenOpDiscr.lean#L94-L107

import Mathlib
import Definitions.hex_1e.hex_d0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LieModel
import Definitions.hex_f1.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsEigenOpDiscr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sandwich GlobalTheory.CompanionTheory.Ar.Sandwich.Sep
open NumberField Matrix

theorem GlobalTheory.CompanionTheory.Ar.Sandwich.Sep.exists_sep_element (E : Type) [Field E] [NumberField E] :
    ∃ (n : ℕ) (a b : Fin n → 𝓞 E), ∑ i, a i * b i = ((discr E : ℤ) : 𝓞 E) ∧
      ∀ x : 𝓞 E, ∃ m : Matrix (Fin n) (Fin n) ℤ, (∀ i, x * a i = ∑ j, (m i j : 𝓞 E) * a j) ∧
        ∀ i, x * b i = ∑ j, (m j i : 𝓞 E) * b j := by sorry
