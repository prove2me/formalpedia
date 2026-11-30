-- Prove2me | Theorems.hex_29.hex_06.Thm_GlobalTheory_CompanionTheory_OnlyStab_prof_second_diff
-- name    : GlobalTheory.CompanionTheory.OnlyStab.prof_second_diff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T22:06:17.597835+00:00
-- url     : https://prove2.me/theorems/2906c5b4-d814-5221-9c99-205a4a44c92b
-- title:
--   Only Stab: prof second diff
-- statement:
--   The Only Stab construction uses the prof second diff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OnlyStableSubspaces.lean#L23-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OnlyStableSubspaces.lean#L23-L31

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_2a.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OnlyStableSubspaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
open NumberField IsDedekindDomain
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OnlyStab
variable {K : Type} [Field K] {n : ℕ}

theorem GlobalTheory.CompanionTheory.OnlyStab.prof_second_diff (τ : ℝ) (a b k : ℕ) (hab : a + b = 2 * k) :
    prof n τ a + prof n τ b = 2 * prof n τ k - 2 * τ * ((k : ℝ) - a) ^ 2 := by sorry
