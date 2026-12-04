-- Prove2me | solution 1 for GlobalTheory.UT.MixedConv.cross_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:39:22.383233+00:00
-- url     : https://prove2.me/submissions/bc940c8a-9ef1-41d6-bd65-672c3db37508

import Mathlib
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_3d.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidSt
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e7.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThetaVV
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_80.hex_37.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_GenCalc
import Definitions.hex_09.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_SectionArithmetic
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_a2.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsExtensionPullOver
import Definitions.hex_bd.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ProdSumReindex
import Definitions.hex_41.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SvalEqZeroOfSumMulCoord
import Definitions.hex_a2.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_StalkMapInjectiveOfFlat
import Definitions.hex_82.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SumFCalculus
import Definitions.hex_2e.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFrameRatio
import Definitions.hex_db.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AdicSumSectionsOfFiniteSumsOnThickeningsStatement
import Definitions.hex_64.hex_34.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SvalEqZeroOfIndepCombStatement
import Definitions.hex_de.hex_28.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CrossRelationGivesConvolutionRelation
import Theorems.hex_b6.hex_98.Thm_P2M_GlobalTheory_FieldBaseChange_sec_ext__7d36e2669680
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_60.hex_67.Thm_ReciprocityTheory_ChartRestriction_G_DVR_SectionScalarValuation_sval_pullSec
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_13.hex_87.Thm_ReciprocityTheory_ChartRestriction_G_H1_SectionArithmetic_sval_mulSec
import Theorems.hex_ad.hex_c8.Thm_ReciprocityTheory_ChartRestriction_G_H1_SectionArithmetic_sval_pullSec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT
noncomputable section
open GlobalTheory GlobalTheory.UT GlobalTheory.UT.MixedConv
open GlobalTheory.FieldBaseChange
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegData R I}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))}
  {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G] {U : UnifPre I D A G} (E : EndU U)
  {F : Type} [Field F] [Algebra (FractionRing R) F]
namespace GlobalTheory.UT.MixedConv
theorem _root_.solution {a : A.A ⟶ A.A} {j j' : ℕ} {t₁ t₂ : SecA A F j} {t₁' t₂' : SecA A F j'} (h : Cross a t₁ t₂ t₁' t₂')
    {Z : Scheme.{0}} (r : Z ⟶ (TFK (R := R) F ⊗ A.A).left) (z : Z) {J} (hJ : Good A.L z J) :
    sA t₁ (r ≫ (TFK (R := R) F ◁ a).left) z J * sA t₂' r z J =
      sA t₂ (r ≫ (TFK (R := R) F ◁ a).left) z J * sA t₁' r z J := by
  let P : SecA A F j → SecA A F j' → _ := fun t t' => H1.SectionArithmetic.mulSec (L := A.L) (H1.SectionArithmetic.pullSec (L := A.L)
    (φ := fun _ : Fin 1 => (snd (TFK (R := R) F) A.A).left) (ε := fun _ => (j : ℤ)) t (TFK (R := R) F ◁ a).left)
    (φ' := fun _ : Fin 1 => (snd (TFK (R := R) F) A.A).left) (ε' := fun _ => (j' : ℤ)) t'
  have hP : ∀ t t' {Z : Scheme.{0}} (r : Z ⟶ (TFK (R := R) F ⊗ A.A).left) (z : Z) {J}, Good A.L z J →
      sval (P t t') r z J = sA t (r ≫ (TFK (R := R) F ◁ a).left) z J * sA t' r z J := fun t t' Z r z J hJ =>
    (H1.SectionArithmetic.sval_mulSec _ _ _ z hJ).trans (congrArg₂ (· * ·) (H1.SectionArithmetic.sval_pullSec _ _ _ z hJ) rfl)
  have e : P t₁ t₂' = P t₂ t₁' := sec_ext' A.isLB fun y J hJ => by
    rw [hP _ _ _ y hJ, hP _ _ _ y hJ, Category.id_comp]; exact h y J hJ
  rw [← hP _ _ r z hJ, ← hP _ _ r z hJ, e]
end GlobalTheory.UT.MixedConv
