-- Prove2me | solution 1 for GlobalTheory.BoundaryDivisor.stalkMap_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T09:23:09.264753+00:00
-- url     : https://prove2.me/submissions/90b3f6bf-5159-4ea8-9112-2f69481365e1

import Mathlib
import Definitions.hex_0d.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValRSpMapFromSpecStalk
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_eb.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsReducedCartierDivisorOfSncClosed
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9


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
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH GlobalTheory.Cartier GlobalTheory.FlagBundle
open TopologicalSpace Opposite
open GlobalTheory GlobalTheory.BoundaryDivisor
variable {X : Scheme.{0}}
variable {Y : Scheme.{0}} [IsIntegral Y] (j : Y ⟶ X) [IsOpenImmersion j]
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open TopologicalSpace Opposite
variable {X : Scheme.{0}}
variable {Y : Scheme.{0}} [IsIntegral Y] (j : Y ⟶ X) [IsOpenImmersion j]
omit [IsIntegral Y]
namespace GlobalTheory.BoundaryDivisor
namespace _root_.GlobalTheory.BoundaryDivisor
theorem _root_.solution (y : Y) : Function.Bijective (j.stalkMap y).hom :=
  ConcreteCategory.bijective_of_isIso _
end _root_.GlobalTheory.BoundaryDivisor
end GlobalTheory.BoundaryDivisor
