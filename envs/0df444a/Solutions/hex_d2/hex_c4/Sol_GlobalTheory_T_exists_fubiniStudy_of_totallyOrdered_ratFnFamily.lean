-- Prove2me | solution 1 for GlobalTheory.T.exists_fubiniStudy_of_totallyOrdered_ratFnFamily
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T22:48:53.400686+00:00
-- url     : https://prove2.me/submissions/fbd9d611-31a9-4a3e-9d9d-b72832a57e0b

import Mathlib
import Definitions.hex_51.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFubiniStudyOfTotallyOrderedRatFnFamily
import Definitions.hex_2f.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SmallFam
import Definitions.hex_10.hex_a2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SmallSecTensTriv_0eb743cfefdcebfb
import Definitions.hex_dd.hex_e0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsAlgClosedBaseChange_f3cff642965d7767
import Definitions.hex_9e.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFubiniStudyOfTotallyOrderedRatFnFamilyStatement
import Theorems.hex_a2.hex_15.Thm_GlobalTheory_HSNef_exists_isFS
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.VolBr GlobalTheory.HSNef
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [CommRing k] (X : Scheme.{0}) [IsIntegral X] (p : X ⟶ Sp k), ∀ (J : Type) [Fintype J] [Nonempty J] (f : J → X.functionField) (w : J → ℝ), Total f → ∃ M : HermLB p, IsFS M f w := by
  first | exact @GlobalTheory.HSNef.exists_isFS | exact GlobalTheory.HSNef.exists_isFS | (intros; apply GlobalTheory.HSNef.exists_isFS <;> assumption)
end _root_.GlobalTheory.T
