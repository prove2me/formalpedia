-- Prove2me | Theorems.hex_41.hex_2d.Thm_GlobalTheory_Dec_KCIdent_eq_zero_on_KC_of_eq_zero_on_Kset
-- name    : GlobalTheory.Dec.KCIdent.eq_zero_on_KC_of_eq_zero_on_Kset
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:43:25.443908+00:00
-- url     : https://prove2.me/theorems/412d96ce-fea2-57a8-9088-2bba72a61f40
-- title:
--   KCIdent: eq zero on KC of eq zero on Kset
-- statement:
--   The KCIdent construction uses the eq zero on KC of eq zero on Kset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/EqZeroOnKCOfEqZeroOnKset.lean#L29-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/EqZeroOnKCOfEqZeroOnKset.lean#L29-L122

import Mathlib
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_6a.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EqZeroOnKCOfEqZeroOnKset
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
open GlobalTheory GlobalTheory.Dec GlobalTheory.Dec.KCIdent

theorem GlobalTheory.Dec.KCIdent.eq_zero_on_KC_of_eq_zero_on_Kset : ∀ (n : ℕ) (ε : Fin n → Bool) (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] (F : Matrix (Fin n) (Fin n) ℂ → E), DifferentiableOn ℂ (fun y : Fin n → Fin n → ℂ => F (Matrix.of y)) {y | Matrix.of y ∈ GlobalTheory.Dec.KC ε} → (∀ k ∈ Formalism.REAL.Kset ε, F k = 0) → ∀ y ∈ GlobalTheory.Dec.KC ε, F y = 0 := by sorry
