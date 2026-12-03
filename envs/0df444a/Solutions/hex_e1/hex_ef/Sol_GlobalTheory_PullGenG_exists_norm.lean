-- Prove2me | solution 1 for GlobalTheory.PullGenG.exists_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T08:00:27.229159+00:00
-- url     : https://prove2.me/submissions/23e976e8-1d47-4e2d-b428-a8480afe50a1

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_46.hex_50.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdFam
import Definitions.hex_1a.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TWMain
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_46.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_QuadraticAlgebraValuation
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_2c.hex_5e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_CartesianLiftThreeCompProjection
import Definitions.hex_c6.hex_4e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBCorr
import Definitions.hex_6a.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsGenRosati
import Definitions.hex_2b.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsUniqueNormPrim
import Definitions.hex_14.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_HasGenPull
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_46.hex_f2.Thm_ReciprocityTheory_ChartRestriction_G_DVR_exists_normalized_to
import Theorems.hex_f5.hex_c5.Thm_ReciprocityTheory_ChartRestriction_G_DVR_powGen_isGen_of_isGen
import Theorems.hex_1e.hex_bd.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen_of_isGen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.PullGenG
namespace GlobalTheory.PullGenG
theorem _root_.solution {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    {G : Over (Spec (CommRingCat.of V))} [GrpObj G] [IsCommMonObj G] (Lr : RigLB G) (f : G ⟶ G) [IsMonHom f]
    (k N : ℕ) (hN1 : 1 ≤ N)
    (h : HasGen Lr.L (fsum (K := Fin 2) ![𝟙 G.left, f.left] ![((k * N : ℕ) : ℤ), -(k : ℤ)])) :
    ∃ u : LB.Gen (LB.LinComb Lr.L (K := Fin 2) ![gK, endK f ≫ gK] ![((k * N : ℕ) : ℤ), -(k : ℤ)]), u.IsGen ∧
      LB.Gen.Corr Lr.L _ _ _ _ (LB.pullGen Lr.L _ _ u unitK)
        (LB.pullGen Lr.L _ _ (GeneratorPullback.powGen Lr.L _ _ Lr.rig (k * (N - 1))) (jK V)) := by
  have hc : endK f ≫ gK = gK ≫ f.left := by
    unfold endK gK
    exact pullback.lift_fst _ _ _
  have hu : unitK ≫ gK = jK V ≫ eSec G := by
    unfold unitK gK
    exact pullback.lift_fst _ _ _
  have hs : unitK ≫ pullback.snd G.hom (jK V) = 𝟙 _ := by
    unfold unitK
    exact pullback.lift_snd _ _ _
  have he : eSec G ≫ f.left = eSec G := by
    show (η[G] ≫ f).left = η[G].left
    rw [IsMonHom.one_hom]
  obtain ⟨t, ht⟩ := HasGen.gen Lr.isLB (h.pull gK) ![gK, endK f ≫ gK] ![((k * N : ℕ) : ℤ), -(k : ℤ)] (by
    rw [hc]
    simp only [fsum, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Finsupp.mapDomain_add, Finsupp.mapDomain_single, Category.comp_id])
  refine exists_normalized_to Lr.isLB _ _ t ht (pullback.snd G.hom (jK V)) unitK hs _ _ _
    (pullGen_isGen_of_isGen _ _ _ (powGen_isGen_of_isGen _ Lr.rigGen _) _) ?_
  have hv : unitK ≫ endK f ≫ gK = jK V ≫ eSec G := by
    rw [hc, ← Category.assoc, hu, Category.assoc, he]
  simp only [fsum, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hu, hv]
  rw [Fintype.sum_unique, ← Finsupp.single_add]
  congr 1
  push_cast [Nat.cast_sub hN1]
  ring
end GlobalTheory.PullGenG
