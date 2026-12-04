-- Prove2me | solution 1 for GlobalTheory.ExpChoice.regAt_unit_mul_zpow_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T08:27:37.716125+00:00
-- url     : https://prove2.me/submissions/daa9c36c-d5b0-4d2d-bc0e-30e0ec042e88

import Mathlib
import Definitions.hex_9f.hex_6e.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SpecialFibreUnits
import Definitions.hex_fd.hex_27.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsEqnIffGeneratesAtInv
import Definitions.hex_1d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MemRangeOfForallHeightEqOneOfIsReflexive
import Definitions.hex_2b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BijectiveAlgebraMapIntegralClosureOfBirational
import Definitions.hex_15.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowerSectionSpecialFibre
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.IndefiniteRowSideFullHecke.SpecialFibreUnits GlobalTheory.Cartier
open GlobalTheory GlobalTheory.ExpChoice
variable {X : Scheme.{0}} [IsIntegral X]
variable {z : X} [IsDiscreteValuationRing (X.presheaf.stalk z)]
namespace GlobalTheory.ExpChoice
theorem _root_.solution {ϖ : X.presheaf.stalk z} (hϖ : Irreducible ϖ) {u : X.functionField}
    (hu : UnitAt z u) (k : ℤ) :
    RegAt z (u * algebraMap _ X.functionField ϖ ^ k) ↔ 0 ≤ k := by
  have hinj := IsFractionRing.injective (X.presheaf.stalk z) X.functionField
  have hp : algebraMap _ X.functionField ϖ ≠ 0 := (map_ne_zero_iff _ hinj).2 hϖ.ne_zero
  constructor
  · rintro ⟨a, ha⟩
    by_contra hk
    push_neg at hk
    obtain ⟨b, -, hbu⟩ := hu.inv
    obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) = -k - 1 := ⟨(-k - 1).toNat, Int.toNat_of_nonneg (by omega)⟩
    have e : algebraMap _ X.functionField (ϖ * (b * a * ϖ ^ j)) = 1 := by
      rw [map_mul, map_mul, map_mul, map_pow, hbu, ha, ← zpow_natCast, hj]
      have hu0 := hu.ne_zero
      calc algebraMap _ X.functionField ϖ * (u⁻¹ * (u * algebraMap _ X.functionField ϖ ^ k) *
            algebraMap _ X.functionField ϖ ^ (-k - 1))
          = algebraMap _ X.functionField ϖ ^ (1 + k + (-k - 1)) := by
            rw [zpow_add₀ hp, zpow_add₀ hp, zpow_one]
            field_simp
        _ = 1 := by rw [show 1 + k + (-k - 1) = 0 by ring, zpow_zero]
    rw [← map_one (algebraMap (X.presheaf.stalk z) X.functionField)] at e
    exact hϖ.not_isUnit (IsUnit.of_mul_eq_one _ (hinj e))
  · intro hk
    refine hu.regAt.mul ⟨ϖ ^ k.toNat, ?_⟩
    rw [map_pow, ← zpow_natCast, Int.toNat_of_nonneg hk]
end GlobalTheory.ExpChoice
