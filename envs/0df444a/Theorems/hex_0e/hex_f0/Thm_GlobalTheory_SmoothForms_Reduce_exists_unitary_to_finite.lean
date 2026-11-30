-- Prove2me | Theorems.hex_0e.hex_f0.Thm_GlobalTheory_SmoothForms_Reduce_exists_unitary_to_finite
-- name    : GlobalTheory.SmoothForms.Reduce.exists_unitary_to_finite
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:59:57.380179+00:00
-- url     : https://prove2.me/theorems/0ef0370d-7a89-5bef-9495-38284208271a
-- title:
--   Reduce: exists unitary to finite
-- statement:
--   The Reduce construction uses the exists unitary to finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/UnitaryReductionPolynomialHeightBound.lean#L142-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/UnitaryReductionPolynomialHeightBound.lean#L142-L191

import Mathlib
import Definitions.hex_6d.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_DenomBound
import Definitions.hex_f2.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CompletedLatticeEqAdelicCompletionAndGram
import Definitions.hex_2d.hex_17.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FinitePartPreservesFormDetNormOne
import Definitions.hex_65.hex_77.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_RationalPointsAdelicUnitaryEqUnitary
import Definitions.hex_b3.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicElementLatticeFullAndCompletion
import Definitions.hex_ef.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryLatticeSelfDualTraceForm
import Definitions.hex_2c.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_UnitaryReductionPolynomialHeightBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.SmoothForms Matrix NumberField
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [local instance 100] LieRing.ofAssociativeRing
open GlobalTheory GlobalTheory.SmoothForms GlobalTheory.SmoothForms.Reduce

theorem GlobalTheory.SmoothForms.Reduce.exists_unitary_to_finite : ∀ (E : Type) [Field E] [NumberField E] [NumberField.IsCMField E] (n : ℕ) (G : Matrix (Fin n) (Fin n) E) (S : Set E) (ι : Type) (P : ι → Matrix (Fin n) (Fin n) E) (δ : ι → Fin n → E) (b : ι → ℝ), S.Finite → (0 : E) ∉ S → (∀ t i, δ t i ∈ S) → (∀ t, (P t)ᵀ * G * (P t).map star = Matrix.diagonal (δ t)) → (∀ t i j, NumberField.house (P t i j) ≤ b t) → ∃ (T : Set (GL (Fin n) E)) (C : ℝ), T.Finite ∧ 0 ≤ C ∧ ∀ t, ∃ (γ : GL (Fin n) E), ∃ Q ∈ T, ((γ⁻¹ * Q : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) = P t ∧ (γ : Matrix (Fin n) (Fin n) E)ᵀ * G * (γ : Matrix (Fin n) (Fin n) E).map star = G ∧ ∀ i j, NumberField.house ((γ : Matrix (Fin n) (Fin n) E) i j) ≤ C * b t ∧ NumberField.house (((γ⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) i j) ≤ C * b t := by sorry
