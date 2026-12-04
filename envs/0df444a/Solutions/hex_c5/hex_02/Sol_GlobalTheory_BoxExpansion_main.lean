-- Prove2me | solution 1 for GlobalTheory.BoxExpansion.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T10:12:19.682374+00:00
-- url     : https://prove2.me/submissions/01c6fa46-9ed0-4fec-ae3d-bd3afc2bd259

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_dc.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdBox
import Definitions.hex_46.hex_50.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdFam
import Definitions.hex_66.hex_cb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_SectionScalarValuation
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_a2.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsExtensionPullOver
import Definitions.hex_bd.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ProdSumReindex
import Theorems.hex_ea.hex_fe.Thm_GlobalTheory_BoxExpansion_exists_secLin
import Theorems.hex_fc.hex_cf.Thm_GlobalTheory_BoxExpansion_constVal_eq
import Theorems.hex_df.hex_af.Thm_GlobalTheory_BoxExpansion_box_val
import Theorems.hex_b6.hex_1b.Thm_GlobalTheory_BoxExpansion_boxG_val
import Theorems.hex_5d.hex_c5.Thm_GlobalTheory_BoxExpansion_exists_ratio
import Theorems.hex_7f.hex_c3.Thm_GlobalTheory_BoxExpansion_secLin_box
import Theorems.hex_d9.hex_ba.Thm_GlobalTheory_BoxExpansion_isoRel_box
import Theorems.hex_14.hex_bf.Thm_GlobalTheory_BoxExpansion_unit_const
import Theorems.hex_be.hex_50.Thm_P2M_ReciprocityTheory_ChartRestriction_G_DVR_GC_fam__eq_3a137bedd551
import Theorems.hex_14.hex_78.Thm_P2M_ReciprocityTheory_ChartRestriction_G_DVR_expandsAt_box__380c3be95857
import Theorems.hex_2e.hex_60.Thm_ReciprocityTheory_ChartRestriction_G_DVR_isBoxFamB_boxFamB
import Theorems.hex_dd.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_DVR_isBoxSecG_boxSecG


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
open GlobalTheory GlobalTheory.BoxExpansion
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.FieldBaseChange
set_option maxHeartbeats 1000000
namespace GlobalTheory.BoxExpansion
theorem _root_.solution : GlobalFnsSt → ∀ (R : Type) [CommRing R] [IsDomain R] (I : Ideal R) (j : ℕ) (D D' : DegData R I) (A A' : PolAV (Spec (CommRingCat.of (FractionRing R)))) (G G' : Over (Spec (CommRingCat.of R))) [GrpObj G] [IsCommMonObj G] [GrpObj G'] [IsCommMonObj G'] (pD : IsPowDeg D'.toPre D.toPre j) (pA : IsPowPolAV A' A j) (pG : IsPowGrp G' G j) (U' : Unif I D' A' G') (U : Unif I D A G) (P : UnifPowOf3 pD pA pG U' U) (w : LB.Iso (A.L.pull U.gen.hom.left) (U.LG.L.pull (pullback.fst G.hom (jK R)))), w.IsGen → ∀ (w' : LB.Iso (A'.L.pull U'.gen.hom.left) (U'.LG.L.pull (pullback.fst G'.hom (jK R)))), w'.IsGen → ∀ (F : Type) [Field F] [Algebra (FractionRing R) F] (k : ℕ), ∃ c : F, c ≠ 0 ∧ ∀ (t : Fin j → LB.Sec (LB.LinComb A.L (K := Fin 1) (fun _ => (snd (TFK (R := R) F) A.A).left) (fun _ => (k : ℤ)))) (s : Fin j → Fam D.toPre F k) (t' : LB.Sec (LB.LinComb A'.L (K := Fin 1) (fun _ => (snd (TFK (R := R) F) A'.A).left) (fun _ => (k : ℤ)))) (S : Fam D'.toPre F k), (∀ i, U.ExpandsF F k w (t i) (s i)) → (∀ (Z : Scheme.{0}) (r : Z ⟶ ((TFK (R := R) F) ⊗ A'.A).left) (z : Z) (J J'), Geo.Tor.Good A.L z J → Geo.Tor.Good A'.L z J' → (bw pA.w (r ≫ (snd (TFK (R := R) F) A'.A).left) z (fun i => J ((r ≫ (snd (TFK (R := R) F) A'.A).left) ≫ (pA.pr i).left)) (J' (r ≫ (snd (TFK (R := R) F) A'.A).left)) ^ k).val * Geo.Tor.sval t' r z J' = ∏ i, Geo.Tor.sval (t i) (r ≫ ((TFK (R := R) F) ◁ pA.pr i).left) z J) → IsBoxFam pD F k S s → U'.ExpandsF F k w' t' (c • S) := by
  intro hG R _ _ I j D D' A A' G G' _ _ _ _ pD pA pG U' U P w hw w' hw' F _ _ k
  classical
  have e₁ : ∀ i, U'.gen.hom.left ≫ (pA.pr i).left = prK pG i ≫ U.gen.hom.left := fun i =>
    congrArg (fun q => q.left) (P.gen_pr i)
  have e₂ : ∀ i, pullback.fst G'.hom (jK R) ≫ (pG.pr i).left = prK pG i ≫ pullback.fst G.hom (jK R) := fun i =>
    (prK_fst pG i).symm
  obtain ⟨u, hu⟩ := exists_ratio A.isLB A'.isLB U.LG.isLB U'.LG.isLB e₁ e₂ pA.w_gen P.wL_gen hw hw'
  obtain ⟨c₀, hc₀, huc⟩ := unit_const hG A' U'.gen u
  refine ⟨algebraMap (FractionRing R) F c₀ ^ k, pow_ne_zero _ ((map_ne_zero _).2 hc₀), fun t s t' S hE ht hS => ?_⟩
  choose σF hR n c σ f hA hs hf using hE
  let e := (Fintype.equivFin (∀ i, Fin (n i))).symm
  let σ' := fun l => boxSecG pG P.wL P.wL_gen U.LG.isLB U'.LG.isLB k (fun i => σ i (e l i))
  obtain ⟨s', hs'⟩ := exists_secLin U'.LG.isLB (fst (TFK (R := R) F) ((Over.pullback (jK R)).obj G')).left
    (UnifPre.gFK (G := G') F) (fun _ : Fin 1 => UnifPre.gFK (G := G') F) (fun _ => (Category.comp_id _).symm) σ'
    (fun l => algebraMap (FractionRing R) F c₀ ^ k * ∏ i, c i (e l i))
  refine ⟨s', ?_, _, _, σ', fun l => boxFamB pD k (fun i => f i (e l i)), fun l ee => ?_, hs', fun α' => ?_⟩
  · refine isoRel_box e (algebraMap (FractionRing R) F c₀ ^ k) c A.isLB A'.isLB U.LG.isLB U'.LG.isLB e₁ e₂ pA.w P.wL w w'
      u hu (τ := fun i => (TFK (R := R) F ◁ (Over.pullback (jK R)).map (pG.pr i)).left)
      (κ := fun i => (TFK (R := R) F ◁ pA.pr i).left) (fun i => ?_) (fun i => ?_) ?_ (fun i => ?_) (fun y => ?_) t t'
      (fun y J J' hJ hJ' => ht _ _ y J J' hJ hJ') σF s' σ σ'
      (fun l y J J' hJ hJ' => boxG_val (isBoxSecG_boxSecG pG P.wL P.wL_gen U.LG.isLB U'.LG.isLB k _) _ y hJ hJ') hR hs hs'
    · exact congrArg (fun q => q.left) (whiskerLeft_snd (TFK (R := R) F) ((Over.pullback (jK R)).map (pG.pr i)))
    · refine congrArg (fun q => q.left) (?_ : U'.genF F ≫ TFK (R := R) F ◁ pA.pr i =
        TFK (R := R) F ◁ (Over.pullback (jK R)).map (pG.pr i) ≫ U.genF F)
      ext1
      · simp
      · simp [P.gen_pr]
    · exact congrArg (fun q => q.left) (lift_snd (fst (TFK (R := R) F) ((Over.pullback (jK R)).obj G'))
        (snd _ _ ≫ U'.gen.hom))
    · exact congrArg (fun q => q.left) (whiskerLeft_fst (TFK (R := R) F) ((Over.pullback (jK R)).map (pG.pr i)))
    · have e₃ : (snd (TFK (R := R) F) ((Over.pullback (jK R)).obj G')).left ≫ ((Over.pullback (jK R)).obj G').hom =
          (fst (TFK (R := R) F) ((Over.pullback (jK R)).obj G')).left ≫ jFK (R := R) F :=
        (Over.w _).trans (Over.w (fst (TFK (R := R) F) ((Over.pullback (jK R)).obj G'))).symm
      have a := ((gs_unit (snd (TFK (R := R) F) ((Over.pullback (jK R)).obj G')).left y ⊤ trivial u).symm.trans
        (congrArg (gs _ y ⊤) huc)).trans ((gs_scal _ _ y c₀).trans ((congrArg (fun q => constVal q y c₀) e₃).trans
          ((constVal_specMap _ _ y c₀).trans (constVal_eq _ _ _))))
      exact (Units.val_pow_eq_pow_val _ _).trans ((congrArg (· ^ k) a).trans
        ((map_pow _ _ _).symm.trans (constVal_eq _ _ _).symm))
  · exact expandsAt_box' P k ee _ _ (fun i => hA i (e l i) ee) _ _
      (isBoxSecG_boxSecG pG P.wL P.wL_gen U.LG.isLB U'.LG.isLB k _) (isBoxFamB_boxFamB pD k _)
  · obtain ⟨hφ, hb⟩ := hS α'
    refine secLin_box e (algebraMap (FractionRing R) F c₀ ^ k) c D.toPre.P.isLB D'.toPre.P.isLB pD.w
      (p := prB pD F) (q := fun i => (pD.pw.pr i).left) (GC.famφ_eq D'.toPre F α') (fun i => ?_) (fun i => ?_)
      (S.s α') _ (fun i => (s i).s (pD.xe α' i)) (fun i a => f i a (pD.xe α' i)) _ (fun _ => rfl)
      (fun y J J' hJ hJ' => box_val pD.w hφ _ _ _ hb (𝟙 _) y hJ hJ') (fun l y J J' hJ hJ' => ?_)
      (fun i => hf i (pD.xe α' i))
    · exact congrArg (fun q => q.left) (whiskerLeft_snd (TF (R := R) F) (pD.pw.pr i)).symm
    · exact congrArg (fun q => q.left) (whiskerLeft_fst (TF (R := R) F) (pD.pw.pr i))
    · obtain ⟨hψ, H⟩ := isBoxFamB_boxFamB pD k (fun i => f i (e l i)) α'
      exact box_val pD.w hψ _ _ _ H _ y hJ hJ'
end GlobalTheory.BoxExpansion
