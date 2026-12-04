-- Prove2me | Theorems.hex_27.hex_f5.Thm_GlobalTheory_T_hermLineBundleGeometricDegree_nonneg_of_semiPos
-- name    : GlobalTheory.T.hermLineBundleGeometricDegree_nonneg_of_semiPos
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T19:13:58.423494+00:00
-- url     : https://prove2.me/theorems/27f5bf8b-670d-5abd-98c8-164ec799d058
-- title:
--   T: herm Line Bundle Geometric Degree nonneg of semi Pos
-- statement:
--   The T construction uses the herm Line Bundle Geometric Degree nonneg of semi Pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermLineBundleGeometricDegreeNonnegOfSemiPosStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermLineBundleGeometricDegreeNonnegOfSemiPosStatement.lean#L10-L11

import Mathlib
import Definitions.hex_33.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermLineBundleGeometricDegreeNonnegOfSemiPos
import Definitions.hex_2f.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SmallFam
import Definitions.hex_10.hex_a2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SmallSecTensTriv_0eb743cfefdcebfb
import Definitions.hex_dd.hex_e0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsAlgClosedBaseChange_f3cff642965d7767
import Definitions.hex_e7.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermLineBundleGeometricDegreeNonnegOfSemiPosStatement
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

theorem GlobalTheory.T.hermLineBundleGeometricDegree_nonneg_of_semiPos : ∀ (k : Type) [CommRing k] (X : Scheme.{0}) [IsIntegral X] (p : X ⟶ Sp k) (D : ℕ), IsArithVar p D → ∀ L : HermLB p, L.SemiPos D → 0 ≤ gdeg L D := by sorry
