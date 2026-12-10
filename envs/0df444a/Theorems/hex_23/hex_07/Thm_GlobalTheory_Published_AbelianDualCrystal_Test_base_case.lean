-- Prove2me | Theorems.hex_23.hex_07.Thm_GlobalTheory_Published_AbelianDualCrystal_Test_base_case
-- name    : GlobalTheory.Published.AbelianDualCrystal.Test.base_case
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T09:32:31.481677+00:00
-- url     : https://prove2.me/theorems/2307a679-02ce-59b1-b855-6dac696a8d42
-- title:
--   Test: base case
-- statement:
--   The Test construction uses the base case property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/H2EqZeroOfIsInitial.lean#L139-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/H2EqZeroOfIsInitial.lean#L139-L148

import Mathlib
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_3a.hex_4b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__H2EqZeroOfIsInitial_a099402f48b71dc4
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id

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
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj DividedPowers
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.AbDual
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.AbelianDualCrystal GlobalTheory.Published.AbelianDualCrystal.Test
variable {R R₀ : Type} [CommRing R] [CommRing R₀] {I : Ideal R} {κ : DividedPowers I} {π : R →+* R₀}

theorem GlobalTheory.Published.AbelianDualCrystal.Test.base_case (hκ : IsNilDP κ) (hπ : Function.Surjective π) (hI : RingHom.ker π = I)
    (m : IsMor (dp0 R) (spMap (RingHom.id R)) κ (spMap π) (RingHom.id R) (spMap π)) :
    Function.Bijective m.pull1 ∧ Function.Bijective m.pull2 := by sorry
