-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.FormFamilies.aeval_homogAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T01:14:52.975432+00:00
-- url     : https://prove2.me/submissions/ff541220-3dd9-4303-841e-5c8e279368c5

import Mathlib
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_fb.hex_33.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SmallPointsCoordRatioBoundStatement
import Definitions.hex_74.hex_2a.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MatchStatement
import Definitions.hex_de.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordRelationsHomogeneous
import Theorems.hex_1e.hex_07.Thm_GlobalTheory_CompanionTheory_Ar_FormFamilies_aeval_mul_homog

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FormFamilies
open MvPolynomial
variable {σ : Type*}
namespace GlobalTheory.CompanionTheory.Ar.FormFamilies
theorem _root_.solution {R : Type*} [Field R] (x : σ → R) (i : σ) (hi : x i ≠ 0)
    (G : MvPolynomial σ ℤ) :
    aeval x (homogAt i G) = x i ^ G.totalDegree * aeval (fun j => x j / x i) G := by
  have h0 : aeval (fun j => x j / x i) G = ∑ m ∈ Finset.range (G.totalDegree + 1),
      aeval (fun j => x j / x i) (homogeneousComponent m G) := by
    rw [← map_sum, sum_homogeneousComponent]
  rw [h0, homogAt, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hle : m ≤ G.totalDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have h2 := aeval_mul_homog (homogeneousComponent_isHomogeneous m G) (x i)
    (fun j => x j / x i)
  have hx : (fun j => x i * (x j / x i)) = x := by
    funext j
    field_simp
  rw [hx] at h2
  rw [map_mul, map_pow, aeval_X, h2, ← _root_.mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
end GlobalTheory.CompanionTheory.Ar.FormFamilies
