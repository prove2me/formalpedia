-- Prove2me | Theorems.hex_20.hex_59.Thm_GlobalTheory_DefLift_colHighest_intertwiner_proportional
-- name    : GlobalTheory.DefLift.colHighest_intertwiner_proportional
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T01:37:46.094339+00:00
-- url     : https://prove2.me/theorems/20593f04-a33e-5b37-8a19-cc6400161f79
-- title:
--   Def Lift: col Highest intertwiner proportional
-- statement:
--   The Def Lift construction uses the col Highest intertwiner proportional property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ColumnHighestRowIntertwinersProportional.lean#L86-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ColumnHighestRowIntertwinersProportional.lean#L86-L139

import Mathlib
import Definitions.hex_96.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColLieApply
import Definitions.hex_a7.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSumUnitarySubstitutionsEqRowLie
import Definitions.hex_7b.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JointHighestProportional
import Definitions.hex_0f.hex_62.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsJointIntEigenvectorOfStable
import Definitions.hex_0a.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColumnHighestRowIntertwinersProportional
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open GlobalTheory GlobalTheory.DefLift
variable {ι : Type} {m n : ℕ}

theorem GlobalTheory.DefLift.colHighest_intertwiner_proportional :
    ∀ (ι : Type) [Fintype ι] (m n : ℕ), n ≤ m → ∀ (X : Type) [AddCommGroup X] [Module ℂ X]
      [FiniteDimensional ℂ X] (π : ι → Matrix.unitaryGroup (Fin m) ℂ → Module.End ℂ X), IrrFam π →
      ∀ (Φ Ψ : X →ₗ[ℂ] Pol ι m n) (μ μ' : ι → Fin n → ℤ), Φ ≠ 0 →
      (∀ τ u x, Φ (π τ u x) = rowSub n τ u (Φ x) ∧ Ψ (π τ u x) = rowSub n τ u (Ψ x)) →
      (∀ τ k l, k < l → colLie m τ k l ∘ₗ Φ = 0 ∧ colLie m τ k l ∘ₗ Ψ = 0) →
      (∀ τ k, colLie m τ k k ∘ₗ Φ = (μ τ k : ℂ) • Φ ∧ colLie m τ k k ∘ₗ Ψ = (μ' τ k : ℂ) • Ψ) →
      ∃ r : ℂ, Ψ = r • Φ := by sorry
