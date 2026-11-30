-- Prove2me | Theorems.hex_28.hex_01.Thm_GlobalTheory_CompanionTheory_Jp_AltPf_iD_pM_mul
-- name    : GlobalTheory.CompanionTheory.Jp.AltPf.iD_pM_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T14:53:43.702241+00:00
-- url     : https://prove2.me/theorems/28014102-6772-5e5a-86e8-1a812cf16082
-- title:
--   Alt Pf: i D p M mul
-- statement:
--   The Alt Pf construction uses the i D p M mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AlternativeLocalComputationOfComponents.lean#L45-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AlternativeLocalComputationOfComponents.lean#L45-L49

import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_e8.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlternativeLocalComputationOfComponents
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Jp
open GlobalTheory.CompanionTheory.Jp.AltPf
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.Jp.AltPf.iD_pM_mul {k : Type} [Field k] (a d : GL (Fin n) k) (b : Matrix (Fin n) (Fin n) k)
    (g : GL (Ix n) k) : iD (pM a d b * g) = iD g := by sorry
