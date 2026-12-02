-- Prove2me | Theorems.hex_46.hex_a9.Thm_VonNeumann_vonNeumannEntropy_def
-- name    : VonNeumann.vonNeumannEntropy_def
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:53:12.204155+00:00
-- url     : https://prove2.me/theorems/46a96261-2d82-59b8-a704-ee08cc036463
-- title:
--   Von Neumann: von Neumann Entropy def
-- statement:
--   The Von Neumann construction uses the von Neumann Entropy def property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/VonNeumann/Basic.lean#L125-L130
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/VonNeumann/Basic.lean#L125-L130

import Definitions.hex_b0.hex_b1.Def_Quantum_QuantumMechanics_QuantumState
import Definitions.hex_91.hex_12.Def_Quantum_QuantumEntropy_CFCTransport
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Definitions.hex_94.hex_46.Def_Quantum_QuantumEntropy_VonNeumann_Basic
set_option autoImplicit true
open VonNeumann
open QuantumState
universe u
variable {ℋ : Type u} [Qudit ℋ]
attribute [local instance 2000]
  instCStarAlgebraContinuousLinearMapComplexIdOfCompleteSpace

theorem VonNeumann.vonNeumannEntropy_def (ρ : L ℋ) :
    vonNeumannEntropy ρ = -(Tr ((ρ.toContinuousLinearMap *
      CFC.log ρ.toContinuousLinearMap : B ℋ) : L ℋ)).re := by sorry
