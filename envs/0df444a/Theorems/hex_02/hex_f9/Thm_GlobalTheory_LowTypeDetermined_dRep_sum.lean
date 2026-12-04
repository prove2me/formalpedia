-- Prove2me | Theorems.hex_02.hex_f9.Thm_GlobalTheory_LowTypeDetermined_dRep_sum
-- name    : GlobalTheory.LowTypeDetermined.dRep_sum
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T11:57:21.240215+00:00
-- url     : https://prove2.me/theorems/02f9cd4e-24d3-50ef-bbea-311655e2975c
-- title:
--   Low Type Determined: d Rep sum
-- statement:
--   The Low Type Determined construction uses the d Rep sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MultiplicitySpaceEqZeroOfLowestKTypes.lean#L258-L267
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MultiplicitySpaceEqZeroOfLowestKTypes.lean#L258-L267

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_ff.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmoothVecLowKSub
import Definitions.hex_97.hex_25.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_SobolevContinuityLowGeneration
import Definitions.hex_62.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplicitySpaceEqZeroOfLowestKTypes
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
open scoped ContDiff Topology InnerProductSpace
open GlobalTheory GlobalTheory.LowTypeDetermined
open Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.GardingVec GlobalTheory.LowTypeRestriction
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {G : Matrix (Fin n) (Fin n) ℂ} {ρ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}

theorem GlobalTheory.LowTypeDetermined.dRep_sum (hG : IsUnit G) (hρ : IsURepOn (Formalism.QuantumDeterminants.UH G) ρ) (hd : Dense (smoothAll G ρ : Set H)) {k : ℕ}
    {B : Fin k → Matrix (Fin n) (Fin n) ℂ} (hB : ∀ i, B i ∈ lie G) {w : H} (hw : w ∈ smooth G ρ) (c : Fin k → ℝ) :
    dRep ρ (∑ i, c i • B i) w = ∑ i, (c i : ℂ) • dRep ρ (B i) w := by sorry
