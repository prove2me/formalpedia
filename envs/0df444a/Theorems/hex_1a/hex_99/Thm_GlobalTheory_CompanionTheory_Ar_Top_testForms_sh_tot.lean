-- Prove2me | Theorems.hex_1a.hex_99.Thm_GlobalTheory_CompanionTheory_Ar_Top_testForms_sh_tot
-- name    : GlobalTheory.CompanionTheory.Ar.Top.testForms_sh_tot
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:17:15.688664+00:00
-- url     : https://prove2.me/theorems/1a9987de-5638-4113-a2f1-8ae3ec46c171
-- title:
--   Top: test Forms sh tot
-- statement:
--   The Top construction uses the test Forms sh tot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/ExistsFlagDegreeOnePolys.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/ExistsFlagDegreeOnePolys.lean#L9-L10

import Mathlib
import Definitions.hex_3c.hex_a3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_CompactGapsGE
import Definitions.hex_6f.hex_fb.Def_Development_WeilBound_CoreStatements_FlagImmersions_ExistsDegreeOneClass
import Definitions.hex_6f.hex_47.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_ExistsFlagDegreeOnePolys
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Filter Topology GlobalTheory.CompanionTheory.Ar.Top
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top

theorem GlobalTheory.CompanionTheory.Ar.Top.testForms_sh_tot : ∀ (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N : ℕ) (j : ℕ) (τ : Ψ), 1 ≤ j → j < N → (∃ Q : RP Ψ N, Q.IsHomogeneous (dimFl Ψ N) ∧ degFl Q = 1) ∧ ∃ Q : RP Ψ N, Q.IsHomogeneous (dimFl Ψ N - 1) ∧ degFl (pkLow j τ 1 * Q) = 1 := by sorry
