-- Prove2me | solution 1 for GlobalTheory.ArcInputCompare.exists_gam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:16:02.165885+00:00
-- url     : https://prove2.me/submissions/05eb6add-bd9d-4da3-8fe4-2f4a4ea05358

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_a9.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_TateUniformizationInput
import Definitions.hex_e8.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PsiGenOnInteriorOfPsiUnitOn
import Definitions.hex_1c.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGtExtOfTorsion
import Definitions.hex_cf.hex_57.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_WeilQkPairingExistsUniqueTorus
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_67.hex_96.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_MemOfPowEqInt
import Definitions.hex_d6.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_InjectiveOfIsAlgebraic
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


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
theorem _root_.solution (hβ : Function.Injective β) (hf : TateUniformizationInput.IsFracImage β) [CharZero O'] (b : O →+* O') :
    ∃ gam : c.F →+* FractionRing O', ∀ x, gam (β x) = algebraMap O' (FractionRing O') (b x) := by
  let _ := β.toAlgebra
  have := hβ.isDomain β
  have := c.fin
  have : FaithfulSMul O c.F := (faithfulSMul_iff_algebraMap_injective _ _).2 hβ
  have : IsFractionRing O c.F := IsFractionRing.of_field O c.F fun x => by
    obtain ⟨a, s, hs, e⟩ := hf x
    exact ⟨a, s, eq_div_of_mul_eq hs e⟩
  have hb : Function.Injective b := injective_of_isAlgebraic (fun x => by
    have h : IsAlgebraic ℤ (β x) :=
      (IsFractionRing.isAlgebraic_iff ℤ ℚ c.F).2 (Algebra.IsAlgebraic.isAlgebraic _)
    exact (isAlgebraic_algHom_iff β.toIntAlgHom hβ).1 h) b
  exact ⟨IsFractionRing.lift (g := (algebraMap O' (FractionRing O')).comp b)
    ((IsFractionRing.injective O' _).comp hb), fun x => IsFractionRing.lift_algebraMap _ x⟩
end GlobalTheory.ArcInputCompare
