-- Prove2me | Theorems.hex_3b.hex_18.Thm_GlobalTheory_GLm_MirStep_inversion
-- name    : GlobalTheory.GLm.MirStep.inversion
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T20:48:51.581887+00:00
-- url     : https://prove2.me/theorems/3b185161-0c84-5232-9ebe-64cb615a7e3d
-- title:
--   Mir Step: inversion
-- statement:
--   The Mir Step construction uses the inversion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MirabolicFunctionEqInducedDerivativeAddTail.lean#L236-L250
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MirabolicFunctionEqInducedDerivativeAddTail.lean#L236-L250

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_5e.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MirabolicFunctionEqInducedDerivativeAddTail
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm Matrix
open scoped Classical
open GlobalTheory GlobalTheory.GLm GlobalTheory.GLm.MirStep
variable {g : ℕ} [Fact g.Prime] {m : ℕ}

theorem GlobalTheory.GLm.MirStep.inversion {ψ : AddChar (ZMod g) ℂ} (hψ : ψ ≠ 1) (F : Gn g (m + 1) → ℂ) (h : Gn g m) (v) :
    ∑ r, fc ψ F h r * ψ (r ⬝ᵥ v) = F (E h v) := by sorry
