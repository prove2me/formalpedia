-- Prove2me | Theorems.hex_1a.hex_be.Thm_GlobalTheory_CompanionTheory_EGlue_good_disc
-- name    : GlobalTheory.CompanionTheory.EGlue.good_disc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T00:52:49.987902+00:00
-- url     : https://prove2.me/theorems/1abeca20-0d5c-5159-a688-1a8bf6b7526d
-- title:
--   EGlue: good disc
-- statement:
--   The EGlue construction uses the good disc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankPosOfLeaves.lean#L40-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankPosOfLeaves.lean#L40-L48

import Mathlib
import Definitions.hex_01.hex_42.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_TreeParts
import Definitions.hex_e0.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankPosOfLeaves
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin PositivityTheory.Rg.Rs
open PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EGlue
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable {a b : ℕ}

theorem GlobalTheory.CompanionTheory.EGlue.good_disc : ∀ {N : ℕ} {t : Tr E N}, t.Good → t.Disc := by sorry
