-- Prove2me | solution 1 for GlobalTheory.ArcInputCompare.goodBase_V
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T16:51:29.463341+00:00
-- url     : https://prove2.me/submissions/74e34875-369b-464c-a3f2-2dbca9974f5b

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_a9.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_TateUniformizationInput
import Definitions.hex_e8.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PsiGenOnInteriorOfPsiUnitOn
import Definitions.hex_1c.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGtExtOfTorsion
import Definitions.hex_cf.hex_57.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_WeilQkPairingExistsUniqueTorus
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_67.hex_96.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_MemOfPowEqInt
import Definitions.hex_d6.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_InjectiveOfIsAlgebraic
import Theorems.hex_dd.hex_fc.Thm_GlobalTheory_ArcInputCompare_exists_gam
import Theorems.hex_12.hex_86.Thm_GlobalTheory_ArcInTest_exists_values
import Theorems.hex_64.hex_c8.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TateUniformizationInput_isFracImage_V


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj NumberField
open scoped TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ArcInputCompare
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.TorusExt
attribute [local instance] gtGroup
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {D : Datum H} {l : Level H} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
  {O' : Type} [CommRing O'] [IsDomain O'] {b : O →+* O'}
namespace GlobalTheory.ArcInputCompare
theorem _root_.solution (W : ValuationSubring ℂ) [CharZero O'] (b : c.V W →+* O') : GoodBase (c.V W).subtype b := by
  obtain ⟨r, z, hr, hz⟩ := ArcInTest.exists_values c W
  exact ⟨TateUniformizationInput.isFracImage_V W, ⟨r, hr⟩, ⟨z, hz⟩, exists_gam Subtype.val_injective (TateUniformizationInput.isFracImage_V W) b⟩
end GlobalTheory.ArcInputCompare
