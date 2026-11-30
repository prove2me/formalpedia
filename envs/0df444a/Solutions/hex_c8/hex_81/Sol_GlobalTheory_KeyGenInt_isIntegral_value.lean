-- Prove2me | solution 1 for GlobalTheory.KeyGenInt.isIntegral_value
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T02:17:24.706071+00:00
-- url     : https://prove2.me/submissions/963ef907-2bc7-4523-b167-cd3bac35dbdc

import Mathlib
import Definitions.hex_8d.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_KeyRootOfKeyFormula
import Definitions.hex_6d.hex_9d.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_KeyFormulaPowOfKeyFormula
import Definitions.hex_41.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_DualNumberRingHomExt
import Definitions.hex_ee.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyPBRing
import Definitions.hex_e0.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsIntegralOfForallMemDiscreteValuationSubring
import Definitions.hex_ce.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ValueMemValuationSubring
import Theorems.hex_d2.hex_88.Thm_GlobalTheory_KeyGenInt_value_mem_valuationSubring
import Theorems.hex_8f.hex_16.Thm_GlobalTheory_isIntegral_of_forall_mem_discreteValuationSubring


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
open GlobalTheory GlobalTheory.KeyGenInt
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.KeyCl
namespace GlobalTheory.KeyGenInt
theorem _root_.solution : ∀ κ : Rule, UnitSp κ → ∀ (S K : Type) [CommRing S] [IsDomain S] [IsNoetherianRing S] [Field K]
    [CharZero K] [Algebra S K] [IsFractionRing S K] (y : KeyIn S) (x : KeyIn K), KeyPB x y (algebraMap S K) →
    IsIntegral S (κ K x : K) ∧ IsIntegral S ((κ K x : K)⁻¹) := by
  intro κ hU S K _ _ _ _ _ _ _ y x h
  exact ⟨GlobalTheory.isIntegral_of_forall_mem_discreteValuationSubring S K _ fun V hV hS => (value_mem_valuationSubring κ hU S K y x h V hV hS).1,
    GlobalTheory.isIntegral_of_forall_mem_discreteValuationSubring S K _ fun V hV hS => (value_mem_valuationSubring κ hU S K y x h V hV hS).2⟩
end GlobalTheory.KeyGenInt
