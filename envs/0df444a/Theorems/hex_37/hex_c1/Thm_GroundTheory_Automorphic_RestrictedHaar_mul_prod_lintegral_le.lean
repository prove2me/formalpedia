-- Prove2me | Theorems.hex_37.hex_c1.Thm_GroundTheory_Automorphic_RestrictedHaar_mul_prod_lintegral_le
-- name    : GroundTheory.Automorphic.RestrictedHaar.mul_prod_lintegral_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:09:31.046797+00:00
-- url     : https://prove2.me/theorems/37c1dc05-b05f-4de0-9425-d66a8806868b
-- title:
--   Restricted Haar: mul prod lintegral le
-- statement:
--   The Restricted Haar construction uses the mul prod lintegral le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/RestrictedHaarProduct.lean#L404-L414
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/RestrictedHaarProduct.lean#L404-L414

import Mathlib
import Definitions.hex_b7.hex_54.Def_GroundTheory_AutomorphicForms_RestrictedHaarProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Set Topology
open scoped ENNReal RestrictedProduct
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.RestrictedHaar
set_option linter.unusedSectionVars false
variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)] (C : ∀ i, Subgroup (G i))
variable [∀ i, TopologicalSpace (G i)]
variable [∀ i, IsTopologicalGroup (G i)] [∀ i, T2Space (G i)] [∀ i, SecondCountableTopology (G i)]
  [∀ i, LocallyCompactSpace (G i)] [∀ i, MeasurableSpace (G i)] [∀ i, BorelSpace (G i)]
  [MeasurableSpace (Πʳ i, [G i, (C i : Set (G i))])] [BorelSpace (Πʳ i, [G i, (C i : Set (G i))])]

theorem GroundTheory.Automorphic.RestrictedHaar.mul_prod_lintegral_le (hCo : ∀ i, IsOpen (C i : Set (G i)))
    (hCc : ∀ i, IsCompact (C i : Set (G i))) (μ : Measure (Πʳ i, [G i, (C i : Set (G i))]))
    [μ.IsHaarMeasure] (ν : ∀ i, Measure (G i)) [∀ i, (ν i).IsHaarMeasure] (hν : ∀ i, ν i (C i) = 1)
    (F : ∀ i, G i → ℂ) (hF : ∀ i, Measurable (F i)) {T : Finset ι}
    (hT : ∀ i ∉ T, ∀ c ∈ C i, F i c = 1)
    (Φ : Πʳ i, [G i, (C i : Set (G i))] → ℂ) (hΦ : ∀ x, Φ x = ∏ᶠ i, F i (x i)) :
    μ {x : Πʳ i, [G i, (C i : Set (G i))] | ∀ i, x i ∈ C i} * ∏ i ∈ T, ∫⁻ y, ‖F i y‖ₑ ∂ν i ≤
      ∫⁻ x, ‖Φ x‖ₑ ∂μ := by sorry
