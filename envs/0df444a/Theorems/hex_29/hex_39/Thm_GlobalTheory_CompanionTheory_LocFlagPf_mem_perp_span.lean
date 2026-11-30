-- Prove2me | Theorems.hex_29.hex_39.Thm_GlobalTheory_CompanionTheory_LocFlagPf_mem_perp_span
-- name    : GlobalTheory.CompanionTheory.LocFlagPf.mem_perp_span
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:03:08.196221+00:00
-- url     : https://prove2.me/theorems/2939d57a-f17e-52bc-ab79-bc1539977fb5
-- title:
--   Loc Flag Pf: mem perp span
-- statement:
--   The Loc Flag Pf construction uses the mem perp span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DetOneAddOfSq.lean#L45-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DetOneAddOfSq.lean#L45-L53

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

theorem GlobalTheory.CompanionTheory.LocFlagPf.mem_perp_span {K : Type} [Field K] (σ : K →+* K) {n : ℕ} (S : Set (Fin n → K)) (y : Fin n → K) :
    y ∈ perp σ (Submodule.span K S) ↔ ∀ x ∈ S, ∑ i, σ (x i) * y i = 0 := by sorry
