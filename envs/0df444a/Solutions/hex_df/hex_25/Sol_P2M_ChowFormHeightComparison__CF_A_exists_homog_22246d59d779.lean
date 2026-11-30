-- Prove2me | solution 1 for P2M_ChowFormHeightComparison__CF_A_exists_homog_22246d59d779
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T09:58:40.725017+00:00
-- url     : https://prove2.me/submissions/d8288bb0-2944-4f21-83c6-9567cdbbf3b7

import Definitions.hex_45.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PFundCycleBaseChange
import Definitions.hex_80.hex_5d.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_MemMinimalPrimesIff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPolynomial
open GroundTheory.Heights₂.Heights (IsProjPrime IsHomogIdeal localMult linForm)
open ChowFormHeightComparison₂ ChowFormHeightComparison₂.CF ChowFormHeightComparison₂.CF.A
variable {R A : Type} [CommRing R] [CommRing A] {m : ℕ} (c : R →+* A) (t : Fin m → A)
variable {c t}
variable {k : Fin m}
namespace ChowFormHeightComparison₂.CF.A
theorem _root_.solution (hk : t k = 1) (g : MvPolynomial (Fin m) R) {N : ℕ} (hN : g.totalDegree ≤ N) :
    ∃ G : MvPolynomial (Fin m) R, G.IsHomogeneous N ∧ eval₂Hom c t G = eval₂Hom c t g ∧
      ∀ W : Ideal (MvPolynomial (Fin m) R), IsHomogIdeal W → g ∈ W → G ∈ W := by
  refine ⟨∑ d ∈ Finset.range (g.totalDegree + 1), homogeneousComponent d g * X k ^ (N - d),
    IsHomogeneous.sum _ _ _ fun d hd => ?_, ?_, fun W hW hg =>
      W.sum_mem fun d _ => W.mul_mem_right _ (hW g hg d)⟩
  · have h := (homogeneousComponent_isHomogeneous d g).mul ((isHomogeneous_X R k).pow (N - d))
    have hd' := Finset.mem_range.1 hd
    rwa [one_mul, show d + (N - d) = N by omega] at h
  · conv_rhs => rw [← g.sum_homogeneousComponent]
    simp only [map_sum, map_mul, map_pow, eval₂Hom_X', hk, one_pow, mul_one]
end ChowFormHeightComparison₂.CF.A
