-- Prove2me | Theorems.hex_03.hex_94.Thm_GlobalTheory_CompanionTheory_SmoothRep_Flow_hd_adjoin
-- name    : GlobalTheory.CompanionTheory.SmoothRep.Flow.hd_adjoin
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T17:14:56.079608+00:00
-- url     : https://prove2.me/theorems/03940d6d-28f5-5021-aedc-8054f9f1880b
-- title:
--   Flow: hd adjoin
-- statement:
--   The Flow construction uses the hd adjoin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CenterCommutesOneParameterFlow.lean#L66-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CenterCommutesOneParameterFlow.lean#L66-L89

import Mathlib
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_cd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__NotIsFinitePartOfBot_411f8648bdf7f9f3
import Definitions.hex_48.hex_17.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsTestZero
import Definitions.hex_b8.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CenterCommutesOneParameterFlow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Topology Matrix GlobalTheory.AutomorphicL2Unitary GlobalTheory.DiscreteSum GlobalTheory.OpTrace GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.CompanionTheory.SmoothRep
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SmoothRep GlobalTheory.CompanionTheory.SmoothRep.Flow
variable {A : Type} [Ring A] [Algebra ℂ A]

theorem GlobalTheory.CompanionTheory.SmoothRep.Flow.hd_adjoin (R Q : ℝ → A) (hRQ : ∀ s, R s * Q s = 1) (hQR : ∀ s, Q s * R s = 1) (L : A) (G : Set A)
    (hG : ∀ B ∈ G, HD (fun s => R s * B * Q s) (fun s => R s * (L * B - B * L) * Q s)) :
    ∀ B ∈ Algebra.adjoin ℂ G, HD (fun s => R s * B * Q s) (fun s => R s * (L * B - B * L) * Q s) := by sorry
