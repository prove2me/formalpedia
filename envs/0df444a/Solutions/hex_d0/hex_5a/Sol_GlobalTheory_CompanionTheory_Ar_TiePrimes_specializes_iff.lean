-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.TiePrimes.specializes_iff
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:27:08.622607+00:00
-- url     : https://prove2.me/submissions/9fc43bcd-2a9a-4d86-874a-04880c813993

import Mathlib
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_d7.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Metric
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_eb.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeChartExistsUniquePointStatement
import Definitions.hex_9e.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalizationStatement
import Definitions.hex_98.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkSpecializes
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_b2.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_CoordinateIdeals_MemMCoordIdealOfAevalEqZero
import Definitions.hex_e5.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SpecializesOfUnits
import Theorems.hex_05.hex_23.Thm_GlobalTheory_CompanionTheory_Ar_RegAtMono_regAt_mono
import Theorems.hex_74.hex_cf.Thm_GlobalTheory_CompanionTheory_Ar_TiePrimes_Wp_homog
import Theorems.hex_ea.hex_a4.Thm_GlobalTheory_CompanionTheory_Ar_TiePrimes_adjoin_eq
import Theorems.hex_d0.hex_8b.Thm_GlobalTheory_CompanionTheory_Ar_TiePrimes_exists_form_dh
import Theorems.hex_c9.hex_80.Thm_GlobalTheory_CompanionTheory_Ar_TiePrimes_ideal_le_of_forms
import Theorems.hex_5f.hex_9c.Thm_GlobalTheory_CompanionTheory_Ar_TiePrimes_inChart_iff
import Theorems.hex_37.hex_f7.Thm_GlobalTheory_CompanionTheory_Ar_TiePrimes_mem_Wp_iff
import Theorems.hex_d3.hex_b8.Thm_GlobalTheory_CompanionTheory_Ar_TiePrimes_specializes_of_units
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.TiePrimes
open MvPolynomial
section Chart
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {Ω : Type} [Field Ω]
omit [∀ k, Fintype (J k)]
end Chart
end GlobalTheory.CompanionTheory.Ar.TiePrimes
end
end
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.TiePrimes
open MvPolynomial
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {Ω : Type} [Field Ω]
variable {Sc : Scheme.{0}} {ξ : Spec (CommRingCat.of Ω) ⟶ Sc} {y : (Σ k, J k) → Ω}
variable (tie : CoordTie ℤ ξ (seg y))
theorem solution (p q : Cpt ξ) : p.1 ⤳ q.1 ↔ Wp tie p ≤ Wp tie q := by
  constructor
  · intro h
    obtain ⟨c, hq⟩ := tie.cover q
    have mono := ((RegAtMono.regAt_mono Sc Ω ξ q p h).1)
    have hp : InChart ξ (seg y) c p := ⟨hq.1, fun c' => mono (hq.2 c')⟩
    refine ideal_le_of_forms (Wp_homog tie p) fun g d hg hgp => ?_
    rw [mem_Wp_iff tie hq hg]
    exact fun hu => (mem_Wp_iff tie hp hg).1 hgp ⟨hu.1, mono hu.2.1, mono hu.2.2⟩
  · intro h
    obtain ⟨c, hq⟩ := tie.cover q
    have hp : InChart ξ (seg y) c p :=
      (inChart_iff tie p c).2 fun k hX => (inChart_iff tie q c).1 hq k (h hX)
    have hc := ne_of_seg hq.1
    obtain ⟨U, hU, hmem⟩ := tie.affine c hq.1
    refine specializes_of_units tie.gen hU ((hmem _).2 ⟨p.2, hp⟩) ((hmem _).2 ⟨q.2, hq⟩) fun a ha hu => ?_
    have haA : a ∈ Algebra.adjoin ℤ (Set.range fun j => seg y j / seg y c) :=
      (tie.ring c hq.1 a).2 fun r hr => ha r ((hmem _).2 ⟨r.2, hr⟩)
    rw [adjoin_eq hc] at haA
    obtain ⟨f, rfl⟩ := haA
    obtain ⟨D, F, hF, e⟩ := exists_form_dh hc f
    change unitAt ξ p (dh y c f)
    change unitAt ξ q (dh y c f) at hu
    rw [← e] at hu ⊢
    by_contra hn
    exact (mem_Wp_iff tie hq hF).1 (h ((mem_Wp_iff tie hp hF).2 hn)) hu
