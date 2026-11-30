-- Prove2me | solution 1 for GlobalTheory.BaseRing.isIntegrallyClosed_closure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T23:05:35.835327+00:00
-- url     : https://prove2.me/submissions/c4d6f78e-c556-4c90-9d62-607c5302aeb8

import Mathlib
import Definitions.hex_f7.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDomainAndIsIntegrallyClosedAtPrimeOfSmoothOfCo
import Definitions.hex_79.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsEquivalenceFiniteEtaleBaseChangeResidueField
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_92.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AuxiliaryInertOddPrime
import Definitions.hex_7a.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CmModelCoefficientInclusionsEtaleOpenImmersion
import Theorems.hex_81.hex_1b.Thm_GlobalTheory_BaseRing_isIntegrallyClosed_of_div
import Theorems.hex_7c.hex_6f.Thm_GlobalTheory_BaseRing_exists_int_of_isIntegral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models
noncomputable section
open GlobalTheory GlobalTheory.BaseRing
namespace GlobalTheory.BaseRing
theorem _root_.solution (d : ℕ) (hd : d.Prime) (h4 : d % 4 = 3) (r : ℂ) (hr : r ^ 2 = -(d : ℂ)) :
    IsIntegrallyClosed (Subring.closure {(1 + r) / 2}) := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, d + 1 = 4 * m := ⟨(d + 1) / 4, by omega⟩
  have hmC : (d : ℂ) + 1 = 4 * m := by exact_mod_cast hm
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd.pos
  have hre : r.re = 0 := by
    have h1 := congrArg Complex.re hr
    have h2 := congrArg Complex.im hr
    simp [pow_two] at h1 h2
    by_contra h0
    have : r.im = 0 := by
      have : r.re * r.im = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left h0
    rw [this] at h1
    nlinarith [mul_self_nonneg r.re]
  have hc : starRingEnd ℂ r = -r := by apply Complex.ext <;> simp [hre]
  set w : ℂ := (1 + r) / 2 with hw
  have hw2 : w ^ 2 = w - m := by rw [hw]; linear_combination (1 / 4 : ℂ) * hr - (1 / 4 : ℂ) * hmC
  have hwR : w ∈ Subring.closure {w} := Subring.subset_closure rfl
  have hform : ∀ z ∈ Subring.closure {w}, ∃ a b : ℤ, z = a + b * w := by
    intro z hz
    induction hz using Subring.closure_induction with
    | mem g hg => exact ⟨0, 1, by simpa using hg⟩
    | zero => exact ⟨0, 0, by simp⟩
    | one => exact ⟨1, 0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, b, rfl⟩ := hx
      obtain ⟨a', b', rfl⟩ := hy
      exact ⟨a + a', b + b', by push_cast; ring⟩
    | neg x _ hx =>
      obtain ⟨a, b, rfl⟩ := hx
      exact ⟨-a, -b, by push_cast; ring⟩
    | mul x y _ _ hx hy =>
      obtain ⟨a, b, rfl⟩ := hx
      obtain ⟨a', b', rfl⟩ := hy
      exact ⟨a * a' - b * b' * m, a * b' + a' * b + b * b', by push_cast; linear_combination (b * b' : ℂ) * hw2⟩
  have hwint : IsIntegral ℤ w := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.X + Polynomial.C (m : ℤ), by monicity!, ?_⟩
    simp [hw2]
  have hRint : Algebra.IsIntegral ℤ (Subring.closure {w}) := by
    refine ⟨fun x => ?_⟩
    obtain ⟨a, b, hab⟩ := hform x x.2
    have : IsIntegral ℤ (x : ℂ) := by
      rw [hab]
      exact (isIntegral_algebraMap (x := a)).add ((isIntegral_algebraMap (x := b)).mul hwint)
    exact (isIntegral_algHom_iff (Subring.closure {w}).subtype.toIntAlgHom Subtype.val_injective).mp
      (show IsIntegral ℤ ((Subring.closure {w}).subtype.toIntAlgHom x) from this)
  apply isIntegrallyClosed_of_div
  intro x y hy hint
  have hz : IsIntegral ℤ ((x : ℂ) / y) := isIntegral_trans _ hint
  obtain ⟨a, b, hab⟩ := hform x x.2
  obtain ⟨a', b', hab'⟩ := hform y y.2
  have hcw : starRingEnd ℂ w = 1 - w := by
    rw [hw, map_div₀, map_add, hc, map_one, map_ofNat]; ring
  have hN : (y : ℂ) * starRingEnd ℂ y = ((a' ^ 2 + a' * b' + b' ^ 2 * m : ℤ) : ℂ) := by
    rw [hab', map_add, map_mul, hcw, map_intCast, map_intCast]
    push_cast
    linear_combination (-(b' : ℂ) ^ 2) * hw2
  have hcy : starRingEnd ℂ y ≠ 0 := by simpa using hy
  set N : ℤ := a' ^ 2 + a' * b' + b' ^ 2 * m with hNdef
  have hN0 : (N : ℂ) ≠ 0 := hN ▸ mul_ne_zero hy hcy
  obtain ⟨u, v, huv⟩ : ∃ u v : ℚ, (x : ℂ) / y = u + v * w := by
    refine ⟨((a * (a' + b') + b * b' * m : ℤ) : ℚ) / N, ((a' * b - a * b' : ℤ) : ℚ) / N, ?_⟩
    have : (x : ℂ) / y = x * starRingEnd ℂ y / N := by
      rw [← hN]; field_simp
    rw [this, hab, hab', map_add, map_mul, hcw, map_intCast, map_intCast]
    push_cast
    field_simp
    linear_combination (-(b * b' : ℂ)) * hw2
  rw [huv] at hz ⊢
  have hz' : IsIntegral ℤ ((u : ℂ) + v * (1 - w)) := by
    have := hz.map (starRingEnd ℂ).toIntAlgHom
    simpa [hcw] using this
  obtain ⟨t, ht⟩ := exists_int_of_isIntegral (2 * u + v) (by
    have e : ((2 * u + v : ℚ) : ℂ) = (u + v * w) + (u + v * (1 - w)) := by push_cast; ring
    rw [e]; exact hz.add hz')
  obtain ⟨n, hn⟩ := exists_int_of_isIntegral (u ^ 2 + u * v + v ^ 2 * m) (by
    have e : ((u ^ 2 + u * v + v ^ 2 * m : ℚ) : ℂ) = (u + v * w) * (u + v * (1 - w)) := by
      push_cast; linear_combination (v : ℂ) ^ 2 * hw2
    rw [e]; exact hz.mul hz')
  have hmQ : (d : ℚ) + 1 = 4 * m := by exact_mod_cast hm
  have h5 : (d : ℚ) * v ^ 2 = 4 * n - t ^ 2 := by
    rw [hn, ht]; linear_combination v ^ 2 * hmQ
  obtain ⟨j, hj⟩ : ∃ j : ℤ, (j : ℚ) = d * v := by
    have : IsIntegral ℤ ((d : ℚ) * v) := by
      apply IsIntegral.of_pow (n := 2) (by norm_num)
      have e : ((d : ℚ) * v) ^ 2 = algebraMap ℤ ℚ (d * (4 * n - t ^ 2)) := by
        simp only [algebraMap_int_eq, eq_intCast]
        push_cast
        linear_combination (d : ℚ) * h5
      rw [e]
      exact isIntegral_algebraMap
    exact IsIntegrallyClosed.algebraMap_eq_of_integral this
  have hj2 : j ^ 2 = d * (4 * n - t ^ 2) := by
    have : (j : ℚ) ^ 2 = d * (4 * n - t ^ 2) := by rw [hj]; linear_combination (d : ℚ) * h5
    exact_mod_cast this
  obtain ⟨s, hs⟩ : (d : ℤ) ∣ j := (Nat.prime_iff_prime_int.mp hd).dvd_of_dvd_pow ⟨_, hj2⟩
  have hdQ : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne_zero
  have hv : v = s := by
    apply mul_left_cancel₀ hdQ
    rw [← hj, hs]; push_cast; ring
  have h6 : (d : ℤ) * s ^ 2 = 4 * n - t ^ 2 := by
    rw [hv] at h5; exact_mod_cast h5
  have hmZ : (d : ℤ) + 1 = 4 * m := by exact_mod_cast hm
  obtain ⟨k, hk⟩ : (2 : ℤ) ∣ t - s := by
    apply Int.prime_two.dvd_of_dvd_pow (n := 2)
    exact ⟨2 * n - 2 * m * s ^ 2 + s ^ 2 - t * s, by linear_combination h6 - s ^ 2 * hmZ⟩
  have hu : u = k := by
    have : (t : ℚ) - s = 2 * k := by exact_mod_cast hk
    rw [hv] at ht
    linarith
  rw [hu, hv]
  push_cast
  exact Subring.add_mem _ (intCast_mem _ _) (Subring.mul_mem _ (intCast_mem _ _) hwR)
end GlobalTheory.BaseRing
