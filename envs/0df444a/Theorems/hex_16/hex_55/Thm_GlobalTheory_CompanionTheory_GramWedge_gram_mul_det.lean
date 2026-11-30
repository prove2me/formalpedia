-- Prove2me | Theorems.hex_16.hex_55.Thm_GlobalTheory_CompanionTheory_GramWedge_gram_mul_det
-- name    : GlobalTheory.CompanionTheory.GramWedge.gram_mul_det
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-24T11:43:33.801804+00:00
-- url     : https://prove2.me/theorems/16550c7d-48bb-4946-97ce-bf9e88f2d62b
-- title:
--   Gram Wedge: gram mul det
-- statement:
--   The Gram Wedge construction uses the gram mul det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MultiplicativityInfinitePlaces.lean#L65-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MultiplicativityInfinitePlaces.lean#L65-L73

import Mathlib
import Definitions.hex_29.hex_49.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_WedgeSub
import Definitions.hex_42.hex_87.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MultiplicativityInfinitePlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix PositivityTheory.Rg.BcB.D1
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GramWedge

theorem GlobalTheory.CompanionTheory.GramWedge.gram_mul_det {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ ℂ) (s : Matrix κ κ ℂ) :
    ((A * s)ᴴ * (A * s)).det = ((‖s.det‖ ^ 2 : ℝ) : ℂ) * (Aᴴ * A).det := by sorry
