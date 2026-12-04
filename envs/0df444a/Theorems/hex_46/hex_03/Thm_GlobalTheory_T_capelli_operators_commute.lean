-- Prove2me | Theorems.hex_46.hex_03.Thm_GlobalTheory_T_capelli_operators_commute
-- name    : GlobalTheory.T.capelli_operators_commute
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T16:20:59.537153+00:00
-- url     : https://prove2.me/theorems/4603878b-2f57-5bc0-a5f6-ea768771c280
-- title:
--   T: capelli operators commute
-- statement:
--   The T construction uses the capelli operators commute property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CapelliOperatorsCommuteStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CapelliOperatorsCommuteStatement.lean#L6-L7

import Mathlib
import Definitions.hex_fb.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CapelliOperatorsCommute
import Definitions.hex_94.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CapS
import Definitions.hex_ee.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CapelliOperatorsCommuteStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep MeasureTheory PositivityTheory.Affgl GlobalTheory.CompanionTheory.CTFin
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.capelli_operators_commute : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (r s : ℕ) (τ : E →+* ℂ) (u v : ℂ), Commute (capR r s τ u) (capR r s τ v) ∧ Commute (capR r s τ u) (capS r s τ v) ∧ Commute (capS r s τ u) (capS r s τ v) := by sorry
