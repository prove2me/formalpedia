-- Prove2me | solution 1 for GlobalTheory.UnifPower.exists_vge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:23:05.106351+00:00
-- url     : https://prove2.me/submissions/d66c12dd-db04-4d1b-b90d-0c851142ad30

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
import Theorems.hex_f4.hex_d6.Thm_GlobalTheory_UnifPower_exists_clear
import Theorems.hex_69.hex_e4.Thm_GlobalTheory_ExpInt_secScal_sval
import Theorems.hex_50.hex_83.Thm_GlobalTheory_FamInt_exists_pull
import Theorems.hex_32.hex_2f.Thm_GlobalTheory_TwistLoc_gc_mul
import Theorems.hex_be.hex_50.Thm_P2M_ReciprocityTheory_ChartRestriction_G_DVR_GC_fam__eq_3a137bedd551
import Theorems.hex_ef.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_DVR_SectionScalarValuation_secScal_sval
import Theorems.hex_a5.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_DVR_SectionScalarValuation_sval_lin
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_79.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sec_ext_val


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
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] (D : DegData V (maximalIdeal V))
namespace GlobalTheory.UnifPower
theorem _root_.solution (v : AddValuation (FractionRing V) (WithTop ℚ)) {k : ℕ} {α : D.toPre.X}
    (s : LB.Sec (LB.LinComb D.toPre.P.L (DegPre.famφ D.toPre (FractionRing V) α) (DegPre.famε k))) :
    ∃ r : ℚ, VGe D (FractionRing V) v k α s r := by
  have hL := D.toPre.P.isLB
  have := D.toPre.P.isAb.proper
  have : CompactSpace D.toPre.P.A.left := QuasiCompact.compactSpace_of_compactSpace D.toPre.P.A.hom
  have : QuasiSeparatedSpace D.toPre.P.A.left :=
    (quasiSeparated_iff_quasiSeparatedSpace D.toPre.P.A.hom).mp inferInstance
  have hid : jFK (R := V) (FractionRing V) ≫ jK V = jK V :=
    (congrArg (· ≫ jK V) (Spec.map_id _ : jFK (R := V) (FractionRing V) = 𝟙 _)).trans (Category.id_comp _)
  have H₀ : IsPullback (DegPre.prB D.toPre (FractionRing V)).left
      (fst (TF (R := V) (FractionRing V)) D.toPre.P.A).left D.toPre.P.A.hom (jFK (R := V) (FractionRing V) ≫ jK V) :=
    (IsPullback.of_hasPullback (TF (R := V) (FractionRing V)).hom D.toPre.P.A.hom).flip
  rw [hid] at H₀
  obtain ⟨t, ht, σ, hσ⟩ := exists_clear (nonZeroDivisors V) H₀ hL (D.toPre.famφB α) (DegPre.famε k) _
    (GC.famφ_eq D.toPre (FractionRing V) α) s
  obtain ⟨σF, hσF⟩ := FamInt.exists_pull (D := D) (F := FractionRing V) σ
  have ht0 : algebraMap V (FractionRing V) t ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors ht
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1
    (fun h => inv_ne_zero ht0 ((AddValuation.top_iff v).1 h) : v (algebraMap V (FractionRing V) t)⁻¹ ≠ ⊤)
  refine ⟨r, 1, fun _ => (algebraMap V (FractionRing V) t)⁻¹, fun _ => σ, fun _ => σF, fun _ => hσF,
    fun _ => hr.le, fun j => ?_⟩
  refine (sec_ext_val hL (s' := FamInt.secLin (fun _ : Fin 1 => gF D.toPre (FractionRing V)
    (algebraMap V (FractionRing V) t)⁻¹) (fun _ => σF)) (fun y J hJ => ?_) j).trans rfl
  rw [SectionScalarValuation.sval_lin (s := FamInt.secLin _ _) (fun _ : Fin 1 => gF D.toPre (FractionRing V)
    (algebraMap V (FractionRing V) t)⁻¹) (fun _ : Fin 1 => σF) (fun _ => rfl) _ y hJ, Fin.sum_univ_one,
    ← SectionScalarValuation.secScal_sval hσF _ y hJ, hσ y J hJ, ← _root_.mul_assoc]
  have e2 : gs (𝟙 _) y ⊤ (gF D.toPre (FractionRing V) (algebraMap V (FractionRing V) t)⁻¹) =
      cst (𝟙 _ ≫ (fst (TF (R := V) (FractionRing V)) D.toPre.P.A).left) y (algebraMap V (FractionRing V) t)⁻¹ :=
    gs_pull _ (fst (TF (R := V) (FractionRing V)) D.toPre.P.A).left y ⊤ trivial _
  rw [e2]
  refine (_root_.one_mul _).symm.trans (congrArg₂ (· * ·) ?_ rfl)
  refine Eq.trans ?_ (TwistLoc.gc_mul _ y _ _)
  rw [inv_mul_cancel₀ ht0, TwistLoc.gc, map_one, gs_eq _ _ ⊤ trivial, map_one, map_one]
end GlobalTheory.UnifPower
