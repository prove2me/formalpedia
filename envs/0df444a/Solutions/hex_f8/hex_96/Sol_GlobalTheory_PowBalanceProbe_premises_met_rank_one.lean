-- Prove2me | solution 1 for GlobalTheory.PowBalanceProbe.premises_met_rank_one
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:06:08.024834+00:00
-- url     : https://prove2.me/submissions/fe3fdb45-b7d5-421a-b03c-1064a45b6a3a

import Mathlib
import Definitions.hex_70.hex_a0.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_DiagonalPowerBalanced
import Definitions.hex_b5.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BoxTauBalOfLinear
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_90.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_LocGenOfTrivial
import Definitions.hex_4e.hex_33.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LocZeroTranslDiffComp
import Definitions.hex_a9.hex_48.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TauBalOfSubsingleton
import Definitions.hex_d5.hex_07.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_RosatiAdjOfPoints
import Definitions.hex_1a.hex_2b.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_ExistsPowWithAction
import Definitions.hex_5c.hex_27.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_InhTate
import Definitions.hex_2a.hex_e5.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_PremisesMetRankOne
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Theorems.hex_78.hex_13.Thm_GlobalTheory_PowActProbe_exists_pow
import Theorems.hex_ec.hex_9f.Thm_GlobalTheory_globalFns_holds
import Theorems.hex_50.hex_dd.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gen_unique__84c95b4ccdb0
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
import Theorems.hex_68.hex_76.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_prod_ros
import Theorems.hex_5b.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_surj_comp
import Theorems.hex_52.hex_a7.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_surj_snd
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false

section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
namespace GlobalTheory
namespace IntAct
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] [IsCommMonObj A] {L : LB A.left}
theorem isGen_oneGen {X Y : Scheme.{0}} (M : LB X) : (LB.oneGen M (Y := Y)).IsGen :=
  fun _ _ => (map_one _).trans ((congrArg₂ (· * ·) (Fintype.prod_empty _) (map_one _)).trans (_root_.mul_one _)).symm
end IntAct
end GlobalTheory
end
end
section
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CechPic GlobalTheory.TripleProd GlobalTheory.IndefiniteRowSideFullHecke.DiagonalPowerBalanced
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.PowBalanceProbe
variable {R : Type} [CommRing R] [IsDomain R]
theorem tauBal_id (D : DegPre R) : D.TauBal (𝟙 _) (𝟙 _) id id := by
  intro u hu hn y y'
  have sj : Function.Surjective ((snd D.P.A D.P.A).left ≫ D.P.A.hom).appTop.hom :=
    surj_comp (surj_snd GlobalTheory.globalFns_holds D.P.isAb _) (GlobalTheory.globalFns_holds _ _ D.P.isAb).2
  have he : zero2 D.P.A ≫ (snd D.P.A D.P.A).left ≫ D.P.A.hom = 𝟙 _ := by
    rw [Over.w]; exact Over.w (lift η[D.P.A] η[D.P.A])
  have hF : FormEq (Y := (D.P.A ⊗ D.P.A).left) (K := PEmpty) PEmpty.elim PEmpty.elim
      (rosatiφ D.P.A (𝟙 _) (𝟙 _)) rosatiε := fun U _ k => by
    have := prod_ros (𝟙 D.P.A) (𝟙 D.P.A) (fst D.P.A D.P.A) (snd D.P.A D.P.A) k
    rw [lift_fst_snd, Category.comp_id, Category.comp_id] at this
    simp only [Over.id_left, Category.id_comp] at this
    rw [this, Fintype.prod_empty]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv, ofMul_one]
    abel
  refine corr_of_val D.P.isLB fun z J hJ => ?_
  have key := gen_unique' D.P.isLB hF _ (zero2 D.P.A) he sj hu (GlobalTheory.IntAct.isGen_oneGen D.P.L)
    (fun s I hI => by
      have v := val_corr hI hn (𝟙 _)
      rw [val_pull hI, Category.id_comp, val_one] at v
      rw [v, val_one]) _ (D.pt2 y y') z J hJ
  rw [val_mul hJ, val_pull hJ, Category.id_comp, key, val_one, _root_.mul_one]
  rfl
end GlobalTheory.PowBalanceProbe
end
end
section
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CechPic GlobalTheory.TripleProd GlobalTheory.IndefiniteRowSideFullHecke.DiagonalPowerBalanced
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.PowBalanceProbe
variable {R : Type} [CommRing R] [IsDomain R]
theorem premises_met (I : Ideal R) (D : DegData R I) (n : ℕ) :
    ∃ (D' : DegData R I) (p : IsPowDeg D'.toPre D.toPre n),
      DiagOnB p (𝟙 _) (𝟙 _) ∧ DiagOnX p id id ∧ CLinear D.toPre (𝟙 _) id ∧
        D.toPre.TauBal (𝟙 _) (𝟙 _) id id := by
  obtain ⟨D', ⟨p⟩⟩ := GlobalTheory.PowActProbe.exists_pow R I D n
  exact ⟨D', p, fun _ => by simp, fun _ _ => rfl, fun _ => (Category.comp_id _).symm, tauBal_id _⟩
end GlobalTheory.PowBalanceProbe
end
end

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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CechPic GlobalTheory.TripleProd GlobalTheory.IndefiniteRowSideFullHecke.DiagonalPowerBalanced
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PowBalanceProbe
variable {R : Type} [CommRing R] [IsDomain R]
theorem solution (n : ℕ) :
    ∃ (D' : DegData InhTate.R InhTate.I) (p : IsPowDeg D'.toPre InhTate.tateData.toPre n),
      DiagOnB p (𝟙 _) (𝟙 _) ∧ DiagOnX p id id ∧ CLinear InhTate.tateData.toPre (𝟙 _) id ∧
        InhTate.tateData.toPre.TauBal (𝟙 _) (𝟙 _) id id := by
  exact premises_met _ _ n
