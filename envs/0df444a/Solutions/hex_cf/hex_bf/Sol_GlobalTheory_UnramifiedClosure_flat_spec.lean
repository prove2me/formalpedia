-- Prove2me | solution 1 for GlobalTheory.UnramifiedClosure.flat_spec
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:26:49.5035+00:00
-- url     : https://prove2.me/submissions/dfbe89e5-5478-44ef-ac2e-16039b1c653b

import Mathlib
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_85.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FlatOfIsSchemeTheoreticallyDominantOfFractionRing
import Definitions.hex_df.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyExtendsUnramified
import Theorems.hex_d4.hex_eb.Thm_GlobalTheory_UnramifiedClosure_injective_of_map_maximalIdeal
import Theorems.hex_ca.hex_83.Thm_GlobalTheory_ringHom_flat_of_injective_of_isUnit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj Pointwise
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.HTLat GlobalTheory.Published GlobalTheory.Published.AbVarRed IsLocalRing
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.UnramifiedClosure
variable (R K W K' : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
  [Algebra R K] [IsFractionRing R K] [CommRing W] [IsDomain W] [IsDiscreteValuationRing W]
  [Field K'] [Algebra W K'] [IsFractionRing W K'] [Algebra R W] [Algebra K K'] [Algebra R K']
  [IsScalarTower R W K'] [IsScalarTower R K K']
theorem solution (h : (maximalIdeal R).map (algebraMap R W) = maximalIdeal W) :
    Flat (spMap (algebraMap R W)) := by
  have hinj := injective_of_map_maximalIdeal h
  rw [HasRingHomProperty.Spec_iff (P := @Flat)]
  refine GlobalTheory.ringHom_flat_of_injective_of_isUnit (algebraMap R W) (algebraMap W (FractionRing W))
    (IsFractionRing.injective W (FractionRing W)) fun t ht => IsUnit.mk0 _ ?_
  rw [ne_eq, IsFractionRing.to_map_eq_zero_iff]
  exact fun h0 => ht (hinj (by rw [h0, map_zero]))
