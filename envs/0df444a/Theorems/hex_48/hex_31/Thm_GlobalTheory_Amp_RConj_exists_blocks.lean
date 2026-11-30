-- Prove2me | Theorems.hex_48.hex_31.Thm_GlobalTheory_Amp_RConj_exists_blocks
-- name    : GlobalTheory.Amp.RConj.exists_blocks
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:18:02.96137+00:00
-- url     : https://prove2.me/theorems/4831c1e9-c96b-56da-b9b1-4ff8ed0e8f4a
-- title:
--   RConj: exists blocks
-- statement:
--   The RConj construction uses the exists blocks property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MapConjLebesgueCommonStabilizerNormalForm.lean#L671-L844
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MapConjLebesgueCommonStabilizerNormalForm.lean#L671-L844

import Mathlib
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_6a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicLeviEmbeddingHomomorphismProperties
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
import Definitions.hex_c6.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ContinuousUpperOff
import Definitions.hex_0a.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MapConjLebesgueCommonStabilizerNormalForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.RConj
open GlobalTheory.Amp.Rad GlobalTheory.Amp.USplit
variable {k r : ℕ}

theorem GlobalTheory.Amp.RConj.exists_blocks {j : ℕ} (hj : j ≤ r) {β : Fin r → ℕ} {c : ℂ} {z z' : Fin (2 * r + k + 1) → ℂ} {g : Mat k r}
    (h : IsNormal0 k r hj β c z z' g) :
    ∃ (σ : Equiv.Perm (Fin r)) (t : Fin r → ℂ) (M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ),
      (∀ a, (σ a).val < j ↔ a.val < j) ∧ (∀ a, β (σ a) = β a) ∧ (∀ a : Fin r, a.val < j → t a ≠ 0) ∧
      (∀ a a' : Fin r, a.val < j → a'.val < j → β a = β a' → ‖t a‖ = ‖t a'‖ ∧ (a < a' → σ a' < σ a)) ∧ M ∈ UH (Hb k) ∧
      HasBlocks g (c • Fj r j) (Matrix.of fun a b => if a.val < j ∧ b = σ a then (star (t a))⁻¹ else 0)
        (Matrix.of fun a b => if a.val < j ∧ b = σ a then t a else 0) M := by sorry
