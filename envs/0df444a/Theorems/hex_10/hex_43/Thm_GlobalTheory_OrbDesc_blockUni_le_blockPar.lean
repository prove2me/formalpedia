-- Prove2me | Theorems.hex_10.hex_43.Thm_GlobalTheory_OrbDesc_blockUni_le_blockPar
-- name    : GlobalTheory.OrbDesc.blockUni_le_blockPar
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:52:34.537142+00:00
-- url     : https://prove2.me/theorems/10432ef6-fb61-5f2d-9f52-9fb297aa6470
-- title:
--   Orb Desc: block Uni le block Par
-- statement:
--   The Orb Desc construction uses the block Uni le block Par property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwOrbUEqZeroOfCusp.lean#L80-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwOrbUEqZeroOfCusp.lean#L80-L87

import Mathlib
import Definitions.hex_93.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MaxWeightGL1EqOne
import Definitions.hex_ce.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockParOpp
import Definitions.hex_d9.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocPartMul
import Definitions.hex_dd.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralizerSeparableCommutative
import Definitions.hex_ed.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConjCentralizerLeBlockDiagonalLeviStatement
import Definitions.hex_d5.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubleCosetVolumeWeightedSumConjStatement
import Definitions.hex_04.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbitSumVanishesOfParabolicSums
import Definitions.hex_12.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DsumEqZeroOfFibreSumsStatement
import Definitions.hex_60.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexNeZeroCentralizerParabolicCosetStabilizeStatement
import Definitions.hex_c1.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumUnipotentConjEqZeroOfConstantTermZeroStatement
import Definitions.hex_ba.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjMemBlockUpperUnipotentRadicalStatement
import Definitions.hex_cb.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwOrbUEqZeroOfCusp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped Classical
open GlobalTheory GlobalTheory.OrbDesc

theorem GlobalTheory.OrbDesc.blockUni_le_blockPar {K : Type} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι] {a b : ℕ}
    (e : ι ≃ Fin a ⊕ Fin b) : GlobalTheory.OrbDesc.blockUni (K := K) e ≤ GlobalTheory.OrbDesc.blockPar e := by sorry
