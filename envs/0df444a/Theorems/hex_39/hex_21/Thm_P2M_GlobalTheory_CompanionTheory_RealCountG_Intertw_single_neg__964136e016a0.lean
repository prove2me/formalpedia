-- Prove2me | Theorems.hex_39.hex_21.Thm_P2M_GlobalTheory_CompanionTheory_RealCountG_Intertw_single_neg__964136e016a0
-- name    : P2M_GlobalTheory_CompanionTheory_RealCountG_Intertw_single_neg__964136e016a0
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T18:05:37.577322+00:00
-- url     : https://prove2.me/theorems/39211ad8-e380-53fe-99f1-26af4e85ef4f
-- title:
--   P2 M Global Theory Companion Theory Real Count G Intertw single neg  964136e016a0: P2 M Global Theory Companion Theory Real Count G Intertw single neg  964136e016a0
-- statement:
--   The P2 M Global Theory Companion Theory Real Count G Intertw single neg  964136e016a0 construction uses the P2 M Global Theory Companion Theory Real Count G Intertw single neg  964136e016a0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InvariantIntertwinesDual.lean#L47-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InvariantIntertwinesDual.lean#L47-L51

import Mathlib
import Definitions.hex_ec.hex_3e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_HighestVectorsRegularLine
import Definitions.hex_9d.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WtRInjective
import Definitions.hex_7a.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InvariantIntertwinesDual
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
open scoped InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount GlobalTheory.CompanionTheory.RealCountG
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealCountG GlobalTheory.CompanionTheory.RealCountG.Intertw
variable {n : ℕ}

theorem P2M_GlobalTheory_CompanionTheory_RealCountG_Intertw_single_neg__964136e016a0 (a b : Fin n) (c : ℂ) :
    (Matrix.single a b (-c) : Matrix (Fin n) (Fin n) ℂ) = -Matrix.single a b c := by sorry

alias «GlobalTheory».«CompanionTheory».«RealCountG».«Intertw».«single_neg'» := P2M_GlobalTheory_CompanionTheory_RealCountG_Intertw_single_neg__964136e016a0
