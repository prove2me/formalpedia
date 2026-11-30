-- Prove2me | Theorems.hex_21.hex_04.Thm_GroundTheory_Automorphic_Sobolev_IsEllipticAt_exists_regularity_radius
-- name    : GroundTheory.Automorphic.Sobolev.IsEllipticAt.exists_regularity_radius
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T08:30:39.947008+00:00
-- url     : https://prove2.me/theorems/21049686-3f92-47f4-b29d-badc0ae10630
-- title:
--   Is Elliptic At: exists regularity radius
-- statement:
--   The Is Elliptic At construction uses the exists regularity radius property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/EllipticLocalRegularity.lean#L64-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/EllipticLocalRegularity.lean#L64-L99

import Mathlib
import Definitions.hex_7a.hex_e0.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticLocal
import Definitions.hex_03.hex_11.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticLocalRegularity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open TemperedDistribution MeasureTheory FourierTransform LineDeriv
open scoped SchwartzMap ENNReal ContDiff
noncomputable section
set_option linter.unusedSectionVars false
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem GroundTheory.Automorphic.Sobolev.IsEllipticAt.exists_regularity_radius {T : 𝓢'(E, ℂ) →L[ℂ] 𝓢'(E, ℂ)} {m : ℕ} {x₀ : E}
    (hT : IsEllipticAt T m x₀) (hm : 1 ≤ m) :
    ∃ δ > 0, ∀ (s : ℝ) (u : 𝓢'(E, ℂ)), MemSobolev s 2 u →
      (∃ ρ < δ, Distribution.IsVanishingOn u (Metric.closedBall x₀ ρ)ᶜ) →
      MemSobolev (s - m + 1) 2 (T u) → MemSobolev (s + 1) 2 u := by sorry
