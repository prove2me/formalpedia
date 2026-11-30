-- Prove2me | Theorems.hex_19.hex_48.Thm_GlobalTheory_Dec_LowFix_not_cdom
-- name    : GlobalTheory.Dec.LowFix.not_cdom
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T22:46:28.731257+00:00
-- url     : https://prove2.me/theorems/19489a65-47e4-5416-aae2-a2802b6deb84
-- title:
--   Low Fix: not cdom
-- statement:
--   The Low Fix construction uses the not cdom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LowestWeightVectorFixedByLowerUnitriangular.lean#L73-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LowestWeightVectorFixedByLowerUnitriangular.lean#L73-L99

import Mathlib
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_a5.hex_34.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LowestWeightVectorFixedByLowerUnitriangular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.Dec GlobalTheory.Dec.LowFix
variable {n : ℕ} {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

theorem GlobalTheory.Dec.LowFix.not_cdom {ε : Fin n → Bool} {a b : Fin n} (hab : b < a) (abelian₂ : Fin n → ℝ) :
    ¬ CDom ε (abelian₂ - root a b) abelian₂ := by sorry
