-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.ExpLift.box_of_eventually
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T09:51:48.073842+00:00
-- url     : https://prove2.me/submissions/788ce209-3744-498f-bc8d-f4273fff78e5

import Mathlib
import Definitions.hex_89.hex_3d.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExponentialFamilyPeriods
import Definitions.hex_20.hex_72.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeGram
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_2c.hex_60.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLinearLiftOfAdditiveFamily

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.ExpLift
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
namespace GlobalTheory.CompanionTheory.Ar.Flat.ExpLift
theorem _root_.solution {A : Type*} [TopologicalSpace A] {b₀ : A} {p : A × E → Prop}
    (h : ∀ᶠ bz in 𝓝 (b₀, (0 : E)), p bz) :
    ∃ W : Set A, IsOpen W ∧ b₀ ∈ W ∧ ∃ r : ℝ, 0 < r ∧ ∀ b ∈ W, ∀ z ∈ ball (0 : E) r, p (b, z) := by
  obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.mp h
  obtain ⟨r, hr, hrv⟩ := Metric.mem_nhds_iff.mp hv
  exact ⟨interior u, isOpen_interior, mem_interior_iff_mem_nhds.mpr hu, r, hr,
    fun b hb z hz => huv ⟨interior_subset hb, hrv hz⟩⟩
end GlobalTheory.CompanionTheory.Ar.Flat.ExpLift
