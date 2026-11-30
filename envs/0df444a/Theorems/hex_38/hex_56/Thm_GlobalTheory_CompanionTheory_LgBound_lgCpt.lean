-- Prove2me | Theorems.hex_38.hex_56.Thm_GlobalTheory_CompanionTheory_LgBound_lgCpt
-- name    : GlobalTheory.CompanionTheory.LgBound.lgCpt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T13:00:03.202112+00:00
-- url     : https://prove2.me/theorems/3856f45f-0b56-552e-83c7-31cf4c18cdf2
-- title:
--   Lg Bound: lg Cpt
-- statement:
--   The Lg Bound construction uses the lg Cpt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LengthFunctionCompact.lean#L15-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LengthFunctionCompact.lean#L15-L74

import Mathlib
import Definitions.hex_34.hex_0a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_GelfandFlags_IntSmooth
import Definitions.hex_58.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LengthFunctionCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LgBound
open PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem GlobalTheory.CompanionTheory.LgBound.lgCpt : PositivityTheory.RgBcC.VC.LgCpt := by sorry
