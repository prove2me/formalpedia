-- Prove2me | Theorems.hex_21.hex_82.Thm_GlobalTheory_exists_valuedField_centre_le_pow
-- name    : GlobalTheory.exists_valuedField_centre_le_pow
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:34:13.56147+00:00
-- url     : https://prove2.me/theorems/2182d759-f6c7-58e6-ba03-b9bf29ec1a62
-- title:
--   Global Theory: exists valued Field centre le pow
-- statement:
--   The Global Theory construction uses the exists valued Field centre le pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsValuedFieldValuationCentreLePow.lean#L30-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsValuedFieldValuationCentreLePow.lean#L30-L150

import Mathlib
import Definitions.hex_2a.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsCompleteAlgClosedFieldCentredAtPrimeStatement
import Definitions.hex_ff.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsValuedFieldValuationCentreLePow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory

theorem GlobalTheory.exists_valuedField_centre_le_pow : ∀ (R K : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsLocalRing R] [Field K] [Algebra R K] [FaithfulSMul R K] [Algebra.IsAlgebraic R K] (u : R), u ∈ IsLocalRing.maximalIdeal R → u ≠ 0 → ∀ R₁ : Subalgebra R K, Module.Finite R R₁ → ∀ S : ValuationSubring K, (∀ r, algebraMap R K r ∈ S) → ∀ e : ℕ, ∃ (C : Type) (_ : NontriviallyNormedField C) (_ : IsUltrametricDist C) (_ : CompleteSpace C) (_ : IsAlgClosed C) (gam : K →+* C), (∀ r, ‖gam (algebraMap R K r)‖ ≤ 1) ∧ ‖gam (algebraMap R K u)‖ < 1 ∧ ∀ f ∈ R₁, S.valuation f < 1 → ‖gam f‖ < 1 ∧ (S.valuation (algebraMap R K u) = 1 → ‖gam f‖ ≤ ‖gam (algebraMap R K u)‖ ^ e) := by sorry
