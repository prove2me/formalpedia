-- Prove2me | Theorems.hex_2b.hex_e2.Thm_GlobalTheory_HSAmp_log_ellCount_near
-- name    : GlobalTheory.HSAmp.log_ellCount_near
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:43:17.944648+00:00
-- url     : https://prove2.me/theorems/2be20c86-1506-50f7-a55f-e2adc965d1b7
-- title:
--   HSAmp: log ell Count near
-- statement:
--   The HSAmp construction uses the log ell Count near property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogLatticePointsQuadraticBallEstimate.lean#L11-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogLatticePointsQuadraticBallEstimate.lean#L11-L68

import Mathlib
import Definitions.hex_46.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioOfWeight
import Definitions.hex_05.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VolumeEqLintegral
import Definitions.hex_75.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntNearOfClosureShort
import Definitions.hex_9c.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VolumeSumSqBallPosLtTop
import Definitions.hex_4f.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogLatticePointsQuadraticBallEstimate
import Theorems.hex_87.hex_dd.Thm_GlobalTheory_FlagFibre_IsBlockSL2Embedding_card
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_1d.hex_5e.Thm_GlobalTheory_SS_OrdProd_InSpan_closure

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology MeasureTheory GlobalTheory.HSAmp
open scoped ComplexOrder Matrix
open GlobalTheory GlobalTheory.HSAmp

theorem GlobalTheory.HSAmp.log_ellCount_near : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ), A.PosDef → ∀ (T : Set (ι → ℤ)) (ρ R : ℝ), 0 ≤ ρ → 0 < R → AddSubgroup.closure T = ⊤ → (∀ z ∈ T, ∑ i, ∑ j, A i j * (z i : ℝ) * (z j : ℝ) ≤ ρ ^ 2) → 2 * Fintype.card ι * ρ ≤ R → {z : ι → ℤ | ∑ i, ∑ j, A i j * (z i : ℝ) * (z j : ℝ) ≤ R ^ 2}.Finite ∧ |Real.log (ellCount A R) - (Fintype.card ι * Real.log R - Real.log A.det / 2 + Real.log (volume {x : ι → ℝ | ∑ i, x i ^ 2 ≤ 1}).toReal)| ≤ Fintype.card ι * Real.log 2 := by sorry
