-- Prove2me | Theorems.hex_2b.hex_f7.Thm_P2M_GlobalTheory_CompanionTheory_GelC_Eu_congr__95f8fce5de15
-- name    : P2M_GlobalTheory_CompanionTheory_GelC_Eu_congr__95f8fce5de15
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:13:00.649129+00:00
-- url     : https://prove2.me/theorems/2bf75999-efaa-4ffd-98ff-1205224500b2
-- title:
--   P2 M Global Theory Companion Theory Gel C Eu congr  95f8fce5de15: P2 M Global Theory Companion Theory Gel C Eu congr  95f8fce5de15
-- statement:
--   The P2 M Global Theory Companion Theory Gel C Eu congr  95f8fce5de15 construction uses the P2 M Global Theory Companion Theory Gel C Eu congr  95f8fce5de15 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GelfandOperatorsCommute.lean#L350-L353
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GelfandOperatorsCommute.lean#L350-L353

import Mathlib
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_15.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableAtOfSmooth
import Definitions.hex_0d.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandOperatorsCommute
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
open scoped ContDiff ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GelC
open PositivityTheory.RgTw (Mat)
open PositivityTheory.RgBcC
open GlobalTheory.CompanionTheory.RCalc
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
variable {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup V'] [NormedSpace ℂ V']

theorem P2M_GlobalTheory_CompanionTheory_GelC_Eu_congr__95f8fce5de15 (s : Bool) (a b : Fin n) {f f' : Mat n → V} (h : Set.EqOn f f' (GLs n)) :
    Set.EqOn (Eu s a b f) (Eu s a b f') (GLs n) := by sorry

alias «GlobalTheory».«CompanionTheory».«GelC».«Eu_congr'» := P2M_GlobalTheory_CompanionTheory_GelC_Eu_congr__95f8fce5de15
