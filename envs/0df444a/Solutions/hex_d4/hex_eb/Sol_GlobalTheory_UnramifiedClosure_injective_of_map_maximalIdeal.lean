-- Prove2me | solution 1 for GlobalTheory.UnramifiedClosure.injective_of_map_maximalIdeal
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:14:23.079937+00:00
-- url     : https://prove2.me/submissions/c43404c9-c409-4ca0-8da7-e779676baead

import Mathlib
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_85.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FlatOfIsSchemeTheoreticallyDominantOfFractionRing
import Definitions.hex_df.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyExtendsUnramified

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
theorem solution {R W : Type} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Algebra R W]
    (h : (maximalIdeal R).map (algebraMap R W) = maximalIdeal W) :
    Function.Injective (algebraMap R W) := by
  rw [RingHom.injective_iff_ker_eq_bot]
  by_contra hne
  have hp : (RingHom.ker (algebraMap R W)).IsPrime := RingHom.ker_isPrime _
  have hm : RingHom.ker (algebraMap R W) = maximalIdeal R := IsLocalRing.eq_maximalIdeal (hp.isMaximal hne)
  apply IsDiscreteValuationRing.not_a_field W
  rw [← h, ← hm]
  exact (Ideal.map_eq_bot_iff_le_ker _).2 le_rfl
