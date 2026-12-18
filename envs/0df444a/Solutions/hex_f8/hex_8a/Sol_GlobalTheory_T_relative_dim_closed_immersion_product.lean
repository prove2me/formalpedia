-- Prove2me | solution 1 for GlobalTheory.T.relative_dim_closed_immersion_product
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T21:14:28.036568+00:00
-- url     : https://prove2.me/submissions/7c0349ab-bfe2-4700-97be-d8f2f0d1610d

import Mathlib
import Definitions.hex_e4.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelativeDimClosedImmersionProduct
import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_33.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelativeDimClosedImmersionProductStatement
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_88.hex_93.Thm_GlobalTheory_Vert_Model_relDim_add_le_of_isClosedImmersion


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer Formalism.MainNotions.WeightThresholdDefs
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (B B₁ B₂ Z : GlobalTheory.Vert.Model O) (f₁ : GlobalTheory.Vert.Model.Hom B₁ B) (f₂ : GlobalTheory.Vert.Model.Hom B₂ B) (h₁ : GlobalTheory.Vert.Model.Hom Z B₁) (h₂ : GlobalTheory.Vert.Model.Hom Z B₂) (w : h₁.f ≫ f₁.f = h₂.f ≫ f₂.f), IsClosedImmersion (pullback.lift h₁.f h₂.f w) → Z.relDim + B.relDim ≤ B₁.relDim + B₂.relDim := by
  first | exact @GlobalTheory.Vert.Model.relDim_add_le_of_isClosedImmersion | exact GlobalTheory.Vert.Model.relDim_add_le_of_isClosedImmersion | (intros; apply GlobalTheory.Vert.Model.relDim_add_le_of_isClosedImmersion <;> assumption)
end _root_.GlobalTheory.T
