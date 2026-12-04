-- Prove2me | Theorems.hex_35.hex_bd.Thm_GlobalTheory_CompanionTheory_ModelS_FMul_gm_mul
-- name    : GlobalTheory.CompanionTheory.ModelS.FMul.gm_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T13:22:14.641518+00:00
-- url     : https://prove2.me/theorems/35bd6d10-5364-58b2-922b-e9905d9bf5d0
-- title:
--   FMul: gm mul
-- statement:
--   The FMul construction uses the gm mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InducedFunctionParabolicEquivariant.lean#L49-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InducedFunctionParabolicEquivariant.lean#L49-L58

import Mathlib
import Definitions.hex_12.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrderedCechToCatCochainsOneApplyValueAtSubset
import Definitions.hex_28.hex_08.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InducedFunctionParabolicEquivariant
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset MeasureTheory
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open PositivityTheory.RgTw (Mat)
open GlobalTheory.CompanionTheory.GLK (e1 e2 f1)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ModelS GlobalTheory.CompanionTheory.ModelS.FMul
open GlobalTheory.CompanionTheory.ModelS
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.ModelS.FMul.gm_mul (j : Fin n) (p g : Mat n) (hz : ∀ a b : Fin n, a ≤ j → j < b → p a b = 0) :
    gm j (p * g) = lm j p * star (lm j p) * gm j g := by sorry
