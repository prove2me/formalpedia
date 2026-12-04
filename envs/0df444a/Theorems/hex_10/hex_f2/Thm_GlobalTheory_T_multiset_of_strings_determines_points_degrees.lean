-- Prove2me | Theorems.hex_10.hex_f2.Thm_GlobalTheory_T_multiset_of_strings_determines_points_degrees
-- name    : GlobalTheory.T.multiset_of_strings_determines_points_degrees
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T21:45:30.301464+00:00
-- url     : https://prove2.me/theorems/10f2374e-5a0d-562a-ba32-4f979fe6a997
-- title:
--   T: multiset of strings determines points degrees
-- statement:
--   The T construction uses the multiset of strings determines points degrees property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MultisetOfStringsDeterminesPointsDegreesStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MultisetOfStringsDeterminesPointsDegreesStatement.lean#L6-L7

import Mathlib
import Definitions.hex_ed.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MultisetOfStringsDeterminesPointsDegrees
import Definitions.hex_e5.hex_0e.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_IntegralCoefficientBaseChange_ResidualRigidity_StringsTwo
import Definitions.hex_aa.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MultisetOfStringsDeterminesPointsDegreesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.DiscSpec
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.multiset_of_strings_determines_points_degrees : ∀ {X ι κ : Type} [Fintype ι] [Fintype κ] (p : ι → X) (d : ι → ℕ) (p' : κ → X) (d' : κ → ℕ), (∀ i, 1 ≤ d i) → (∀ j, 1 ≤ d' j) → GlobalTheory.Rigid.strings p d = GlobalTheory.Rigid.strings p' d' → ∃ s : ι ≃ κ, ∀ i, p i = p' (s i) ∧ d i = d' (s i) := by sorry
