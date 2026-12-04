-- Prove2me | Theorems.hex_2b.hex_df.Thm_GlobalTheory_T_dvd_of_forall_invariantDifferential_dvd
-- name    : GlobalTheory.T.dvd_of_forall_invariantDifferential_dvd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:30:22.336109+00:00
-- url     : https://prove2.me/theorems/2bdfb4b0-5577-5976-ac59-50ae7e315a8a
-- title:
--   T: dvd of forall invariant Differential dvd
-- statement:
--   The T construction uses the dvd of forall invariant Differential dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DvdOfForallInvariantDifferentialDvdStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DvdOfForallInvariantDifferentialDvdStatement.lean#L7-L8

import Mathlib
import Definitions.hex_d6.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvdOfForallInvariantDifferentialDvd
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEqZeroOfConnecting
import Definitions.hex_c9.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvdOfForallInvariantDifferentialDvdStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.dvd_of_forall_invariantDifferential_dvd : ∀ (p : ℕ) (O : Type) [CommRing O] (G : PDivGroup p O) (n : ℕ) (a : O) (b : G.A n), (∀ (w : G.dual.omega) (φ : CartierDual O (G.A n)), dUnit O φ = w.1 n → a ∣ φ b) → (∃ z, b = a • z) ∧ ∀ w : G.dual.omega, ∃ φ : CartierDual O (G.A n), dUnit O φ = w.1 n := by sorry
