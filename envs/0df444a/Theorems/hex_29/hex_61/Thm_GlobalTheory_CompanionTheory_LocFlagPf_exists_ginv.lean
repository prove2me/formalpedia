-- Prove2me | Theorems.hex_29.hex_61.Thm_GlobalTheory_CompanionTheory_LocFlagPf_exists_ginv
-- name    : GlobalTheory.CompanionTheory.LocFlagPf.exists_ginv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T09:43:49.397373+00:00
-- url     : https://prove2.me/theorems/29612bd0-6821-5dc3-9f25-3a7a06822b6e
-- title:
--   Loc Flag Pf: exists ginv
-- statement:
--   The Loc Flag Pf construction uses the exists ginv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DetOneAddOfSq.lean#L13-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DetOneAddOfSq.lean#L13-L25

import Mathlib
import Definitions.hex_0a.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_NonEllFlag
import Definitions.hex_d0.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DetOneAddOfSq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocFlagPf

theorem GlobalTheory.CompanionTheory.LocFlagPf.exists_ginv {K : Type} [Field K] {k n : ℕ} (A : Matrix (Fin k) (Fin n) K) :
    ∃ B : Matrix (Fin n) (Fin k) K, A * B * A = A := by sorry
