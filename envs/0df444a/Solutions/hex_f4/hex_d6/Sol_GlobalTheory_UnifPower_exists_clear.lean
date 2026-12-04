-- Prove2me | solution 1 for GlobalTheory.UnifPower.exists_clear
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:03:26.346673+00:00
-- url     : https://prove2.me/submissions/6b495071-691d-4acd-94ef-cb097cc69f8d

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_46.hex_50.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdFam
import Definitions.hex_1a.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TWMain
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_46.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_QuadraticAlgebraValuation
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_da.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsRepresentativesModNsmul
import Definitions.hex_ed.hex_91.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsBoxPullGen
import Definitions.hex_d6.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_RankAndGOfIsPowDeg
import Definitions.hex_15.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_UniformisationPowerWithoutExpansionStatement
import Definitions.hex_22.hex_14.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SecScalBoxSecGPre
import Definitions.hex_11.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IsBoxSecKOfPull
import Definitions.hex_92.hex_77.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ImportsBis
import Definitions.hex_6d.hex_87.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_CrossEq
import Definitions.hex_24.hex_97.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_BoxFamLinearIndependent
import Definitions.hex_9e.hex_85.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralFamilyOfStrictMin
import Definitions.hex_64.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_HasBasisOfBasis
import Definitions.hex_50.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsTwistBasisOffPrime
import Definitions.hex_d5.hex_77.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FinrankOfExpBij
import Theorems.hex_77.hex_c6.Thm_GlobalTheory_TwistLoc_exists_clear_denominator
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_70.hex_93.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_cst_comp
import Theorems.hex_7c.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sval_of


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.UnifPower
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
namespace GlobalTheory.UnifPower
theorem _root_.solution {R Rm : Type} [CommRing R] [CommRing Rm] [Algebra R Rm] (M : Submonoid R) [IsLocalization M Rm]
    {X Y Y' : Scheme.{0}} {π : Y ⟶ Spec (CommRingCat.of R)} {π' : Y' ⟶ Spec (CommRingCat.of Rm)} {h : Y' ⟶ Y}
    (H : IsPullback h π' π (Spec.map (CommRingCat.ofHom (algebraMap R Rm))))
    [CompactSpace Y] [QuasiSeparatedSpace Y] {L : LB X} (hL : L.IsLB) {K : Type} [Fintype K]
    (φ : K → (Y ⟶ X)) (ε : K → ℤ) (φ' : K → (Y' ⟶ X)) (hφ : ∀ a, φ' a = h ≫ φ a)
    (s' : LB.Sec (LB.LinComb L φ' ε)) :
    ∃ t ∈ M, ∃ s : LB.Sec (LB.LinComb L φ ε), ∀ (y : Y') (J : (Y' ⟶ X) → L.ι), Good L y J →
      sval s (𝟙 _ ≫ h) y J = cst (𝟙 _ ≫ π') y (algebraMap R Rm t) * sval s' (𝟙 _) y J := by
  obtain rfl : φ' = fun a => h ≫ φ a := funext hφ
  obtain ⟨t, ht, s, hs⟩ := TwistLoc.exists_clear_denominator M H hL φ ε s'
  refine ⟨t, ht, s, fun y J hJ => ?_⟩
  rw [sval_of s (𝟙 _ ≫ h) y J (fun a => J (𝟙 _ ≫ h ≫ φ a)) (fun a => by rw [Category.assoc])]
  refine (hs _ (𝟙 _) y _ (hJ.mem (fun a => h ≫ φ a) (𝟙 _))).trans (congrArg₂ (· * ·) ?_ rfl)
  rw [H.w, ← Category.assoc]
  exact cst_comp _ (algebraMap R Rm) y t
end GlobalTheory.UnifPower
