-- Prove2me | Theorems.hex_03.hex_a1.Thm_GlobalTheory_OrbDesc_StabIndex_isClosed_blockPar
-- name    : GlobalTheory.OrbDesc.StabIndex.isClosed_blockPar
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:35:40.047152+00:00
-- url     : https://prove2.me/theorems/03a112b0-a15d-4de5-9045-a2fb46aae444
-- title:
--   Stab Index: is Closed block Par
-- statement:
--   The Stab Index construction uses the is Closed block Par property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelIndexNeZeroCentralizerParabolicCosetStabilize.lean#L106-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelIndexNeZeroCentralizerParabolicCosetStabilize.lean#L106-L115

import Mathlib
import Definitions.hex_93.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MaxWeightGL1EqOne
import Definitions.hex_ce.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockParOpp
import Definitions.hex_d9.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocPartMul
import Definitions.hex_1a.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexNeZeroCentralizerParabolicCosetStabilize
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.OrbDesc GlobalTheory.OrbDesc.StabIndex
variable {K : Type} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι] {a b : ℕ}
variable {K : Type} [Field K] [TopologicalSpace K] [IsTopologicalRing K] {ι : Type} [Fintype ι] [DecidableEq ι]
  {a b : ℕ}

theorem GlobalTheory.OrbDesc.StabIndex.isClosed_blockPar (e : ι ≃ Fin a ⊕ Fin b) (h0 : IsClosed ({0} : Set K)) :
    IsClosed (blockPar (K := K) e : Set (GL ι K)) := by sorry
