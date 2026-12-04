-- Prove2me | solution 1 for GlobalTheory.ExpandsBoxPre.secScal_boxSecG_pre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T11:51:13.869429+00:00
-- url     : https://prove2.me/submissions/13465370-3fba-4587-bbe1-5261b18b9221

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_46.hex_50.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdFam
import Definitions.hex_1a.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TWMain
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_46.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_QuadraticAlgebraValuation
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_dc.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdBox
import Definitions.hex_db.hex_70.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SecScalBoxSecGProd
import Definitions.hex_20.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SecScalOfPointwise
import Definitions.hex_15.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_PreboxExpansionWeight
import Definitions.hex_22.hex_14.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SecScalBoxSecGPre
import Theorems.hex_98.hex_9d.Thm_GlobalTheory_boxScal_prK_snd
import Theorems.hex_05.hex_bc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_gs_prod
import Theorems.hex_dd.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_DVR_isBoxSecG_boxSecG
import Theorems.hex_c0.hex_42.Thm_ReciprocityTheory_ChartRestriction_G_DVR_linComb_isLB
import Theorems.hex_d0.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_DVR_sec_ext_cover


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
noncomputable section
open GlobalTheory GlobalTheory.ExpandsBoxPre
set_option maxHeartbeats 2000000
namespace GlobalTheory.ExpandsBoxPre
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] (I : Ideal R) (j : ℕ) (D D' : DegData R I) (A A' : PolAV (Spec (CommRingCat.of (FractionRing R)))) (G G' : Over (Spec (CommRingCat.of R))) [GrpObj G] [IsCommMonObj G] [GrpObj G'] [IsCommMonObj G'] (pG : IsPowGrp G' G j) (U' : UnifPre I D' A' G') (U : UnifPre I D A G) (wL : LB.Iso U'.LG.L (boxLB U.LG.L pG.pr)) (hw : wL.IsGen) (k : ℕ) (s : Fin j → U.SecK k) (σ : Fin j → H0 U.LG.L k) (r : Fin j → R), (∀ i, GeneratorPullback.SecScal U.LG.L (fun _ : Fin 1 => pullback.fst G.hom (jK R)) (fun _ => (k : ℤ)) (s i) (fun _ : Fin 1 => 𝟙 G.left) (fun _ => (k : ℤ)) (σ i) (pullback.fst G.hom (jK R)) (scal (pullback.snd G.hom (jK R) ≫ jK R) (r i))) → ∀ s' : U'.SecK k, IsBoxSecK pG wL k s' s → GeneratorPullback.SecScal U'.LG.L (fun _ : Fin 1 => pullback.fst G'.hom (jK R)) (fun _ => (k : ℤ)) s' (fun _ : Fin 1 => 𝟙 G'.left) (fun _ => (k : ℤ)) (boxSecG pG wL hw U.LG.isLB U'.LG.isLB k σ) (pullback.fst G'.hom (jK R)) (scal (pullback.snd G'.hom (jK R) ≫ jK R) (∏ i, r i)) := by
  intro R _ _ I j D D' A A' G G' _ _ _ _ pG U' U wL hw k s σ r hσ s' hs'
  intro j₁ j₂ hcoh
  have hj0 : j₁ 0 = j₂ 0 := hcoh (Sum.inl 0) (Sum.inr 0) (by simp)
  obtain ⟨jL, rfl⟩ : ∃ jL, j₁ = fun _ => jL := ⟨j₁ 0, funext fun x => by fin_cases x; rfl⟩
  obtain rfl : j₂ = fun _ => jL := funext fun x => by fin_cases x; exact hj0.symm
  set fst' := pullback.fst G'.hom (jK R) with hfst'
  set W := LB.wchart U'.LG.L (fun _ : Fin 1 => fst') (fun _ => jL) ⊓
    LB.wchart U'.LG.L (fun k => fst' ≫ (fun _ : Fin 1 => 𝟙 G'.left) k) (fun _ => jL) with hWdef
  have hcov : W ≤ ⨆ jN : Fin j → U.LG.L.ι, W ⊓ fst' ⁻¹ᵁ (boxLB U.LG.L pG.pr).U jN := by
    intro y hy
    have : fst'.base y ∈ (⨆ jN, (boxLB U.LG.L pG.pr).U jN : G'.left.Opens) := by
      rw [(linComb_isLB _ U.LG.isLB _ _).cover]; trivial
    obtain ⟨jN, hjN⟩ := TopologicalSpace.Opens.mem_iSup.1 this
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨jN, hy, hjN⟩
  apply sec_ext_cover W (fun jN => W ⊓ fst' ⁻¹ᵁ (boxLB U.LG.L pG.pr).U jN) (fun _ => inf_le_left) hcov
  intro jN
  apply ReciprocityTheory.ChartRestriction.G.Geo.Tor.fn_ext
  intro y hy
  have hyW : y ∈ W := hy.1
  have hyB : fst'.base y ∈ (boxLB U.LG.L pG.pr).U jN := hy.2
  have hyL : fst'.base y ∈ U'.LG.L.U jL := Set.mem_iInter.1 hyW.1 0
  have hyV : fst'.base y ∈ (LB.div (boxLB U.LG.L pG.pr) U'.LG.L).U (jN, jL) := ⟨hyB, hyL⟩
  set snd' := pullback.snd G'.hom (jK R) ≫ jK R with hsnd'

  set u := Geo.Tor.gs fst' y ((LB.div (boxLB U.LG.L pG.pr) U'.LG.L).U (jN, jL)) ((wL.s (jN, jL)) ^ k).val with hu
  set Lσ := Geo.Tor.gs fst' y (LB.wchart U'.LG.L (fun _ : Fin 1 => 𝟙 G'.left) (fun _ => jL))
    ((boxSecG pG wL hw U.LG.isLB U'.LG.isLB k σ).f (fun _ => jL)) with hLσ
  set S := Geo.Tor.gs (𝟙 _) y (LB.wchart U'.LG.L (fun _ : Fin 1 => fst') (fun _ => jL)) (s'.f (fun _ => jL)) with hS
  set C := Geo.Tor.gs (𝟙 _) y ⊤ (scal snd' (∏ i, r i)) with hC
  have hA : u * Lσ = ∏ i, Geo.Tor.gs (fst' ≫ (pG.pr i).left) y (LB.wchart U.LG.L (fun _ : Fin 1 => 𝟙 G.left) (fun _ => jN i))
      ((σ i).f (fun _ => jN i)) := by
    have E := congrArg (Geo.Tor.gs fst' y ((LB.div (boxLB U.LG.L pG.pr) U'.LG.L).U (jN, jL)))
      (isBoxSecG_boxSecG pG wL hw U.LG.isLB U'.LG.isLB k σ jN jL)
    refine (congrArg (u * ·) (Geo.Tor.gs_res _ _ (boxG_le_b pG jN jL) hyV _).symm).trans ?_
    refine (Geo.Tor.gs_mul _ _ _ hyV _ _).symm.trans (E.trans ?_)
    refine (gs_prod _ _ _ hyV _ _).trans (Finset.prod_congr rfl fun i _ => ?_)
    exact (Geo.Tor.gs_res _ _ _ hyV _).trans
      (Geo.Tor.gs_pull _ _ _ _ (Set.mem_iInter.2 fun _ => by simpa using Set.mem_iInter.1 hyB i) _)
  have hB : ∀ i, Geo.Tor.gs (fst' ≫ (pG.pr i).left) y (LB.wchart U.LG.L (fun _ : Fin 1 => 𝟙 G.left) (fun _ => jN i))
      ((σ i).f (fun _ => jN i)) = Geo.Tor.gs (𝟙 _) y ⊤ (scal snd' (r i)) *
        Geo.Tor.gs (prK pG i) y (LB.wchart U.LG.L (fun _ : Fin 1 => pullback.fst G.hom (jK R)) (fun _ => jN i))
          ((s i).f (fun _ => jN i)) := by
    intro i
    have hcoh_i : LB.Coh U.LG.L (Sum.elim (fun _ : Fin 1 => pullback.fst G.hom (jK R))
        (fun k => pullback.fst G.hom (jK R) ≫ (fun _ : Fin 1 => 𝟙 G.left) k))
        (Sum.elim (fun _ : Fin 1 => jN i) (fun _ : Fin 1 => jN i)) := by
      intro a b _; rcases a with a | a <;> rcases b with b | b <;> rfl
    have hmemK : (pullback.fst G.hom (jK R)).base ((prK pG i).base y) ∈ U.LG.L.U (jN i) := by
      rw [← Scheme.Hom.comp_apply, prK_fst, Scheme.Hom.comp_apply]
      exact Set.mem_iInter.1 hyB i
    have hyi : (prK pG i).base y ∈ LB.wchart U.LG.L (fun _ : Fin 1 => pullback.fst G.hom (jK R)) (fun _ => jN i) ⊓
        LB.wchart U.LG.L (fun k => pullback.fst G.hom (jK R) ≫ (fun _ : Fin 1 => 𝟙 G.left) k) (fun _ => jN i) :=
      ⟨Set.mem_iInter.2 fun _ => hmemK, Set.mem_iInter.2 fun _ => by simpa using hmemK⟩
    have E := congrArg (Geo.Tor.gs (prK pG i) y _) (hσ i (fun _ => jN i) (fun _ => jN i) hcoh_i)
    rw [← prK_fst]
    refine (Geo.Tor.gs_pull _ _ _ _ ?_ _).symm.trans ?_
    · exact Set.mem_iInter.2 fun _ => by simpa using hmemK
    refine (Geo.Tor.gs_res _ _ _ hyi _).symm.trans (E.trans ?_)
    refine (Geo.Tor.gs_mul _ _ _ hyi _ _).trans ?_
    congr 1
    · refine (Geo.Tor.gs_res _ _ _ hyi _).trans ?_
      show Geo.Tor.gs (prK pG i) y ⊤ (((pullback.snd G.hom (jK R) ≫ jK R).app ⊤).hom _) =
        Geo.Tor.gs (𝟙 _) y ⊤ ((snd'.app ⊤).hom _)
      refine (Geo.Tor.gs_pull (prK pG i) (pullback.snd G.hom (jK R) ≫ jK R) y ⊤ (by trivial) _).trans ?_
      refine Eq.trans ?_ (Geo.Tor.gs_pull (𝟙 _) snd' y ⊤ (by trivial) _).symm
      rw [← Category.assoc, boxScal_prK_snd, Category.id_comp]
    · exact Geo.Tor.gs_res _ _ _ hyi _
  have hCc : u * S = ∏ i, Geo.Tor.gs (prK pG i) y
      (LB.wchart U.LG.L (fun _ : Fin 1 => pullback.fst G.hom (jK R)) (fun _ => jN i)) ((s i).f (fun _ => jN i)) := by
    have hyV' : (𝟙 (pullback G'.hom (jK R)) : _ ⟶ _) y ∈ fst' ⁻¹ᵁ (LB.div (boxLB U.LG.L pG.pr) U'.LG.L).U (jN, jL) := hyV
    have E := congrArg (Geo.Tor.gs (𝟙 _) y (fst' ⁻¹ᵁ (LB.div (boxLB U.LG.L pG.pr) U'.LG.L).U (jN, jL))) (hs' jN jL)
    have hu' : Geo.Tor.gs (𝟙 _) y (fst' ⁻¹ᵁ (LB.div (boxLB U.LG.L pG.pr) U'.LG.L).U (jN, jL))
        ((pullU (Y := pullback G'.hom (jK R)) fst' _ (wL.s (jN, jL))) ^ k).val = u := by
      have e1 : ((pullU (Y := pullback G'.hom (jK R)) fst' _ (wL.s (jN, jL))) ^ k).val =
          (fst'.app _).hom ((wL.s (jN, jL)) ^ k).val := by
        rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, map_pow]; rfl
      rw [e1]
      exact (Geo.Tor.gs_pull _ _ _ _ hyV _).trans (by rw [Category.id_comp])
    refine (congrArg₂ (· * ·) hu'.symm (Geo.Tor.gs_res _ _ (boxSec_le_a pG jN jL) hyV' _).symm).trans ?_
    refine (Geo.Tor.gs_mul _ _ _ hyV' _ _).symm.trans (E.trans ?_)
    refine (gs_prod _ _ _ hyV' _ _).trans (Finset.prod_congr rfl fun i _ => ?_)
    refine (Geo.Tor.gs_res _ _ _ hyV' _).trans
      ((Geo.Tor.gs_pull (𝟙 _) (prK pG i) y
        (LB.wchart U.LG.L (fun _ : Fin 1 => pullback.fst G.hom (jK R)) (fun _ => jN i))
        (boxSec_le_b pG jN jL i hyV') _).trans ?_)
    rw [Category.id_comp]
  have hD : C = ∏ i, Geo.Tor.gs (𝟙 _) y ⊤ (scal snd' (r i)) := by
    rw [hC, show scal snd' (∏ i, r i) = ∏ i, scal snd' (r i) by simp [scal, map_prod],
      gs_prod _ _ _ (by trivial)]
  have hU : IsUnit u := by
    rw [hu, Geo.Tor.gs_unit _ _ _ hyV]; exact Units.isUnit _
  have hmain : Lσ = C * S := by
    apply hU.mul_left_cancel
    rw [hA, Finset.prod_congr rfl (fun i _ => hB i), Finset.prod_mul_distrib, ← hD, ← hCc]
    ring
  have hLg : Geo.Tor.gs (𝟙 _) y (W ⊓ fst' ⁻¹ᵁ (boxLB U.LG.L pG.pr).U jN) (rs (inf_le_left : W ⊓ fst' ⁻¹ᵁ (boxLB U.LG.L pG.pr).U jN ≤ W)
      (rs (inf_le_right.trans (fun _ hy => Set.mem_iInter.2 fun k => Set.mem_iInter.1 hy k) :
        W ≤ fst' ⁻¹ᵁ LB.wchart U'.LG.L (fun _ : Fin 1 => 𝟙 G'.left) (fun _ => jL))
        ((fst'.app (LB.wchart U'.LG.L (fun _ : Fin 1 => 𝟙 G'.left) (fun _ => jL))).hom
          ((boxSecG pG wL hw U.LG.isLB U'.LG.isLB k σ).f (fun _ => jL))))) = Lσ := by
    refine (Geo.Tor.gs_res _ _ _ hy _).trans ((Geo.Tor.gs_res _ _ _ hyW _).trans
      ((Geo.Tor.gs_pull _ _ _ _ ?_ _).trans ?_))
    · exact Set.mem_iInter.2 fun _ => by simpa using hyL
    · rw [Category.id_comp]
  have hRg : Geo.Tor.gs (𝟙 _) y (W ⊓ fst' ⁻¹ᵁ (boxLB U.LG.L pG.pr).U jN) (rs (inf_le_left : W ⊓ fst' ⁻¹ᵁ (boxLB U.LG.L pG.pr).U jN ≤ W)
      (resTop W (scal snd' (∏ i, r i)) * rs (inf_le_left : W ≤ LB.wchart U'.LG.L (fun _ : Fin 1 => fst') (fun _ => jL))
        (s'.f (fun _ => jL)))) = C * S := by
    refine (Geo.Tor.gs_res _ _ _ hy _).trans ((Geo.Tor.gs_mul _ _ _ hyW _ _).trans ?_)
    congr 1
    · exact Geo.Tor.gs_res _ _ _ hyW _
    · exact Geo.Tor.gs_res _ _ _ hyW _
  exact hLg.trans (hmain.trans hRg.symm)
end GlobalTheory.ExpandsBoxPre
