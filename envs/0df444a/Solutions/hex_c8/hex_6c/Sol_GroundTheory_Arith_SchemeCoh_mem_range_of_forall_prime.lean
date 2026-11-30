-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.mem_range_of_forall_prime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T13:37:06.389836+00:00
-- url     : https://prove2.me/submissions/82f52c9e-5b9d-4abc-8f47-22aeacd345ed

import Mathlib
import Definitions.hex_a8.hex_d5.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_WeilDivisor
import Definitions.hex_0e.hex_4a.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_WeilDivisorLocal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open CategoryTheory AlgebraicGeometry IsDedekindDomain TopologicalSpace Topology
universe u
variable {X : Scheme.{u}}
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution (R : Type*) [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (f : K) (h : ∀ π : R, Prime π → ∃ b t : R, ¬ π ∣ t ∧ f * algebraMap R K t = algebraMap R K b) :
    f ∈ (algebraMap R K).range := by
  obtain ⟨a, c, hac, rfl⟩ := IsFractionRing.exists_reduced_fraction R f
  by_cases hc : IsUnit (c : R)
  · refine ⟨a * ↑hc.unit⁻¹, ?_⟩
    rw [eq_comm, IsLocalization.mk'_eq_iff_eq_mul, ← map_mul, mul_assoc, Units.inv_mul_eq_one.mpr
      hc.unit_spec.symm, mul_one]
  · obtain ⟨π, hπirr, hπc⟩ :=
      WfDvdMonoid.exists_irreducible_factor hc (nonZeroDivisors.ne_zero c.2)
    have hπ : Prime π := UniqueFactorizationMonoid.irreducible_iff_prime.mp hπirr
    obtain ⟨b, t, hπt, hft⟩ := h π hπ
    have key : a * t = b * c := by
      apply IsFractionRing.injective R K
      rw [map_mul, map_mul, ← hft, mul_comm (IsLocalization.mk' K a c), mul_assoc,
        IsLocalization.mk'_spec, mul_comm]
    have hπa : π ∣ a := by
      have : π ∣ a * t := key ▸ dvd_mul_of_dvd_right hπc b
      exact (hπ.dvd_or_dvd this).resolve_right hπt
    exact absurd (hac hπa hπc) hπ.not_isUnit
end GroundTheory.Arith.SchemeCoh
