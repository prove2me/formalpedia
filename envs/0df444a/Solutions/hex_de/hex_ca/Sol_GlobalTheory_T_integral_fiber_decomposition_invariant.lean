-- Prove2me | solution 1 for GlobalTheory.T.integral_fiber_decomposition_invariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:29:25.116767+00:00
-- url     : https://prove2.me/submissions/92fffdff-0211-46fd-b89c-95c9eaf0f2b1

import Mathlib
import Definitions.hex_4f.hex_db.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralFiberDecompositionInvariant
import Mathlib
import Definitions.hex_87.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousConjNilSymm
import Definitions.hex_a2.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCountableNilrad
import Definitions.hex_12.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralFiberDecompositionInvariantStatement
import Theorems.hex_cf.hex_22.Thm_GlobalTheory_CompanionTheory_LocVan_NormaliserAbs_exists_normaliser


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory PositivityTheory.Rg.BcB PositivityTheory.Rg.Tf.Loc GlobalTheory.CompanionTheory.LocVan
open scoped ENNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {H X : Type} [MeasurableSpace H] [MeasurableSpace X] (ν : Measure H) [SFinite ν]
  (act : H → X → X), Measurable (fun p : H × X => act p.1 p.2) →
  ∀ (r : H → H → H), (∀ h₀, MeasurePreserving (r h₀) ν ν) →
  (∀ h₀ h x, act (r h₀ h) x = act h (act h₀ x)) →
  ∀ (D Z : ℕ → Set X), (∀ i, MeasurableSet (D i)) → (∀ i, MeasurableSet (Z i)) →
  (∀ i h x, act h x ∈ Z i ↔ x ∈ Z i) → (∀ x, ∃ i, x ∈ Z i) →
  (∀ i x, ν {h | act h x ∈ D i} ≠ ⊤) → (∀ i x, x ∈ Z i → ν {h | act h x ∈ D i} ≠ 0) →
  ∀ S : Set (X → X), (∀ s ∈ S, ∀ i x, s x ∈ D i ↔ x ∈ D i) → (∀ s ∈ S, ∀ i x, s x ∈ Z i ↔ x ∈ Z i) →
  (∀ s ∈ S, ∀ h, ∃ s' ∈ S, ∀ x, act h (s x) = s' (act h x)) →
  ∃ ρ : X → ℝ≥0∞, Measurable ρ ∧ (∀ x, ∫⁻ h, ρ (act h x) ∂ν = 1) ∧ ∀ s ∈ S, ∀ x, ρ (s x) = ρ x := by
  first | exact @GlobalTheory.CompanionTheory.LocVan.NormaliserAbs.exists_normaliser | exact GlobalTheory.CompanionTheory.LocVan.NormaliserAbs.exists_normaliser | (intros; apply GlobalTheory.CompanionTheory.LocVan.NormaliserAbs.exists_normaliser <;> assumption)
end _root_.GlobalTheory.T
