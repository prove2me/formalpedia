-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermMetricEq_eventually_regularAt_e39758b120d7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:06:31.659113+00:00
-- url     : https://prove2.me/submissions/bf41486a-8ae1-4c2c-a16d-40528c868d1f

import Mathlib
import Definitions.hex_af.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_CoordinateIdeals
import Definitions.hex_26.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_IsMultiHomogChartMonomial
import Definitions.hex_a9.hex_74.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_EventuallyInFrameDomain

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
  {y : (Σ k, ι k) → Ω} {z : (Σ k, ι k) → ℂ}
open GroundTheory.Heights₂.Heights.LowerBoundFree.HermMetricEq
variable {E : Type} [AddCommGroup E] [Module Ω E] {N : ℕ}
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.HermMetricEq
theorem _root_.solution {m : ℕ} {γ : (Fin m → ℂ) → (Σ k, ι k) → ℂ} {w : Fin m → ℂ}
    (hγ : ContinuousAt γ w) {a : Ω} (ha : IndefiniteRowSideFullHecke.LowerBoundFree.RegularAt y a (γ w)) :
    ∀ᶠ w' in 𝓝 w, IndefiniteRowSideFullHecke.LowerBoundFree.RegularAt y a (γ w') := by
  obtain ⟨v, d, g, h, hg, hh, hy, hyg, hz, -⟩ := ha
  have hc : ContinuousAt (fun w' => eval (γ w') (map (Int.castRingHom ℂ) h)) w :=
    (MvPolynomial.continuous_eval (map (Int.castRingHom ℂ) h)).continuousAt.comp hγ
  filter_upwards [hc.eventually_ne hz] with w' hw'
  exact ⟨_, d, g, h, hg, hh, hy, hyg, hw', (div_mul_cancel₀ _ hw').symm⟩
end GroundTheory.Heights₂.Heights.LowerBoundFree.HermMetricEq
