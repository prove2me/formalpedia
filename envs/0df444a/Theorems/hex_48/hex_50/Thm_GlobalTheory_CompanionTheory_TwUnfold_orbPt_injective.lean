-- Prove2me | Theorems.hex_48.hex_50.Thm_GlobalTheory_CompanionTheory_TwUnfold_orbPt_injective
-- name    : GlobalTheory.CompanionTheory.TwUnfold.orbPt_injective
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T17:26:33.856539+00:00
-- url     : https://prove2.me/theorems/48509956-f2c4-4f02-a555-b7c8d1fb151b
-- title:
--   Tw Unfold: orb Pt injective
-- statement:
--   The Tw Unfold construction uses the orb Pt injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralKernelNeTop.lean#L56-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralKernelNeTop.lean#L56-L72

import Mathlib
import Definitions.hex_8f.hex_67.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_QuotIntegralZero
import Definitions.hex_e1.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralTsumEnormNeTop
import Definitions.hex_ce.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralKernelNeTop
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Function PositivityTheory.Rg.Tf.Loc
open scoped ENNReal Pointwise
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TwUnfold
variable {G R : Type*} [Group G] [Group R]
variable {ι : R →* G} {θR : Monoid.End R} {δ : R} {H : Subgroup G}

theorem GlobalTheory.CompanionTheory.TwUnfold.orbPt_injective (hH : ∀ g, g ∈ H ↔ ∃ t, ι t = g ∧ twConj θR t δ = δ) :
    Injective (orbPt ι θR δ (S := H.subgroupOf ι.range)) := by sorry
