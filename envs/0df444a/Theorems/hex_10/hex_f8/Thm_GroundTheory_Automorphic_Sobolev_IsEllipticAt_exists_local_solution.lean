-- Prove2me | Theorems.hex_10.hex_f8.Thm_GroundTheory_Automorphic_Sobolev_IsEllipticAt_exists_local_solution
-- name    : GroundTheory.Automorphic.Sobolev.IsEllipticAt.exists_local_solution
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T08:30:59.256242+00:00
-- url     : https://prove2.me/theorems/10f83c9c-93d8-4ad5-abb1-568755c7a221
-- title:
--   Is Elliptic At: exists local solution
-- statement:
--   The Is Elliptic At construction uses the exists local solution property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/EllipticLocalRegularity.lean#L341-L392
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/EllipticLocalRegularity.lean#L341-L392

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

theorem GroundTheory.Automorphic.Sobolev.IsEllipticAt.exists_local_solution [Nontrivial E] {T : 𝓢'(E, ℂ) →L[ℂ] 𝓢'(E, ℂ)} {m : ℕ}
    {x₀ : E} (hT : IsEllipticAt T m x₀) (hm : 1 ≤ m) {t : ℝ}
    (ht : t < -(Module.finrank ℝ E : ℝ) / 2) :
    ∃ r > 0, ∃ E₀ : 𝓢'(E, ℂ), MemSobolev (t + m) 2 E₀ ∧
      Distribution.IsVanishingOn (T E₀ - TemperedDistribution.delta x₀) (Metric.ball x₀ r) := by sorry
