-- Prove2me | Theorems.hex_2a.hex_fb.Thm_GlobalTheory_LastStepParam_partition
-- name    : GlobalTheory.LastStepParam.partition
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T03:37:31.891063+00:00
-- url     : https://prove2.me/theorems/2afb361b-fe5f-59a5-b3a0-880b0d8bf3bf
-- title:
--   Last Step Param: partition
-- statement:
--   The Last Step Param construction uses the partition property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LastStepParametersPartitionExtendedByZeros.lean#L81-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LastStepParametersPartitionExtendedByZeros.lean#L81-L150

import Mathlib
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_62.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TotalDegreeSubstFLe
import Definitions.hex_63.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HcParameterEAddHalfShiftLeBSucc
import Definitions.hex_42.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LastStepParametersPartitionExtendedByZeros
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum GlobalTheory.Chain GlobalTheory.CompactHowe Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LastStepParam

theorem GlobalTheory.LastStepParam.partition {n t : ℕ} (e s p : ℤ) (ht : (t : ℤ) = 2 * s + 1) (hn : (n : ℤ) = 2 * p)
    (z : Fin n → ℤ) (lam : Fin n → ℝ) (hl : StrictAnti lam) (hlz : ∀ a, lam a = -(z a : ℝ) + 1 / 2)
    (hb : ∀ a, -e + s + 2 ≤ z a) (lam' : Fin (n + t) → ℝ) (h' : StrictAnti lam')
    (hr : ∀ x : ℝ, x ∈ Set.range lam' ↔
      (∃ a, x = -(z a : ℝ)) ∨ ∃ c : ℕ, c < t ∧ x = ((e + s - c : ℤ) : ℝ)) :
    ∃ (hn : n ≤ n + t) (ν : Fin (n + t) → ℕ), Antitone ν ∧ (∀ b : Fin (n + t), n ≤ (b : ℕ) → ν b = 0) ∧
      (∀ a, Formalism.QuantumDeterminants.lowK (allPos n) lam a = ((e - p - s : ℤ) : ℝ) - ν (Fin.castLE hn (Fin.rev a))) ∧
      ∀ b, Formalism.QuantumDeterminants.lowK (allPos (n + t)) lam' b = -((-e + p : ℤ) : ℝ) - ν (Fin.rev b) := by sorry
