-- Prove2me | solution 1 for GlobalTheory.PullInt.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T05:39:05.898348+00:00
-- url     : https://prove2.me/submissions/37fcbd80-3d34-4d3f-a2c2-86a843801edd

import Mathlib
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_9f.hex_45.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdNeg
import Definitions.hex_e1.hex_79.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ValueAtUnitSection
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_3d.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidSt
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e7.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThetaVV
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_fd.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PullbackSectionEndomorphismExpansion
import Theorems.hex_97.hex_2e.Thm_GlobalTheory_PullInt_oneLeft
import Theorems.hex_25.hex_cd.Thm_GlobalTheory_PullInt_rig_val
import Theorems.hex_9b.hex_e3.Thm_GlobalTheory_PullInt_act_fGl
import Theorems.hex_7a.hex_29.Thm_GlobalTheory_PullInt_act_pGl
import Theorems.hex_e0.hex_e3.Thm_GlobalTheory_PullInt_exists_secG
import Theorems.hex_32.hex_ba.Thm_GlobalTheory_PullInt_exists_secB
import Theorems.hex_79.hex_0e.Thm_GlobalTheory_PullInt_alg
import Theorems.hex_2c.hex_1d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_expandsAt_of_val
import Theorems.hex_d6.hex_d2.Thm_ReciprocityTheory_ChartRestriction_G_DVR_expandsAt_val
import Theorems.hex_bf.hex_bd.Thm_ReciprocityTheory_ChartRestriction_G_DVR_gs_zero
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_13.hex_5a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_good
import Theorems.hex_7c.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sval_of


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
open GlobalTheory GlobalTheory.PullInt
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegData R I}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))}
  {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G] (U : UnifPre I D A G)
variable {U} (E : EndU U)
namespace GlobalTheory.PullInt
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] (I : Ideal R) (D : DegData R I) (A : PolAV (Spec (CommRingCat.of (FractionRing R)))) (G : Over (Spec (CommRingCat.of R))) [GrpObj G] [IsCommMonObj G] (U : UnifPre I D A G) (E : EndU U), Function.Injective E.h → ∀ (k' k : ℕ) (β : LB.Gen (LB.LinComb U.LG.L (K := Fin 3) ![𝟙 _, E.aG.left, (1 : G ⟶ G).left] ![(k' : ℤ), -(k : ℤ), (k : ℤ) - k'])), β.IsGen → ∀ κ : LB.Gen (kapLB D.toPre E.aB k' k), κ.IsGen → (∀ (e : ℕ) (Z : Scheme.{0}) (x o : Z ⟶ (thickObj R I e G).left) (z : Z) (JG) (J), Good U.LG.L z JG → Good D.toPre.P.L z J → o = x ≫ (1 : thickObj R I e G ⟶ thickObj R I e G).left → ∀ W : (Z ⟶ (thickObj R I e G).left) → (Z.presheaf.stalk z)ˣ, (∀ y, W y = gw (U.w e) y z (J (y ≫ (U.gt e).pG.left)) (fun _ => JG (y ≫ (fstG I e G).left))) → val κ (x ≫ (U.gt e).pG.left) z J = val β (x ≫ (fstG I e G).left) z JG * W x ^ (k' : ℤ) * W (x ≫ ((Over.pullback (thick R I e)).map E.aG).left) ^ (-(k : ℤ)) * W o ^ ((k : ℤ) - k')) → ∀ (σ : H0 U.LG.L k) (f : ∀ α : D.toPre.X, D.toPre.SecB k α), (∀ e, U.ExpandsAt e k σ f) → ∃ (σ' : H0 U.LG.L k') (f' : ∀ α : D.toPre.X, D.toPre.SecB k' α), (∀ e, U.ExpandsAt e k' σ' f') ∧ (∀ (Z : Scheme.{0}) (r : Z ⟶ G.left) (z : Z) (J), Good U.LG.L z J → sval σ' r z J = sval σ (r ≫ E.aG.left) z J * (val β r z J * val (L := U.LG.L) (φ := fun _ : PUnit => eSec G) (ε := fun _ => 1) U.LG.rig (r ≫ G.hom) z J ^ ((k' : ℤ) - k)).val) ∧ (∀ (χ : D.toPre.X) (Z : Scheme.{0}) (r : Z ⟶ D.toPre.P.A.left) (z : Z) (J), Good D.toPre.P.L z J → sval (f' (E.h χ)) r z J = sval (f χ) (r ≫ E.aB.left) z J * (val κ r z J * rigV D.toPre (r ≫ D.toPre.P.A.hom) z J ^ ((k' : ℤ) - k) * val (E.u χ) r z J).val) ∧ ∀ b, b ∉ Set.range E.h → ∀ j, (f' b).f j = 0 := by
  classical
  intro R _ _ I D A G _ _ U E hinj k' k β hβ κ hκ H σ f hf
  obtain ⟨σ', hσ'⟩ := exists_secG E k' k β hβ σ
  have key : ∀ b, ∃ s : D.toPre.SecB k' b, (∀ χ, b = E.h χ → ∀ (Z : Scheme.{0}) (r : Z ⟶ D.toPre.P.A.left) (z : Z) (J),
      Good D.toPre.P.L z J → sval s r z J = sval (f χ) (r ≫ E.aB.left) z J * (val κ r z J *
        rigV D.toPre (r ≫ D.toPre.P.A.hom) z J ^ ((k' : ℤ) - k) * val (E.u χ) r z J).val) ∧
      (b ∉ Set.range E.h → ∀ j, s.f j = 0) := by
    intro b
    by_cases hb : b ∈ Set.range E.h
    · obtain ⟨χ, rfl⟩ := hb
      obtain ⟨g, hg⟩ := exists_secB E k' k κ hκ χ (f χ)
      refine ⟨g, fun χ' e => ?_, fun h => (h ⟨χ, rfl⟩).elim⟩
      obtain rfl := hinj e
      exact hg
    · exact ⟨SecOps.secZero, fun χ e => (hb ⟨χ, e.symm⟩).elim, fun _ _ => rfl⟩
  choose f' hf₁ hf₂ using key
  refine ⟨σ', f', fun e => ?_, hσ', fun χ => hf₁ _ χ rfl, hf₂⟩
  obtain ⟨S, hS⟩ := expandsAt_val U e k σ f (hf e)
  refine expandsAt_of_val U e k' σ' f' (S.image E.h) fun y J hJ => ?_
  obtain ⟨b₁, b₂⟩ := hS _ ((Over.pullback (thick R I e)).map E.aG).left y J hJ
  simp only [act_pGl E e, act_fGl E e] at b₁
  refine ⟨fun α hα => ?_, fun jL hL => ?_⟩
  · by_cases hb : α ∈ Set.range E.h
    · obtain ⟨χ, rfl⟩ := hb
      rw [hf₁ _ χ rfl _ _ y J hJ, b₁ χ fun h => hα (Finset.mem_image_of_mem _ h), zero_mul]
    · exact (congrArg (gs _ y _) (hf₂ α hb _)).trans (gs_zero _ y _ (hJ.mem _ _))
  · obtain ⟨JG, hJG, eJ⟩ := exists_good U.LG.L U.LG.isLB y (fun _ : Unit => fGl I G e) (fun _ => jL)
      (fun _ _ _ => rfl) (fun _ => hL)
    obtain rfl : JG (fGl I G e) = jL := eJ ()
    have c₁ := b₂ _ (hJG (((Over.pullback (thick R I e)).map E.aG).left ≫ fGl I G e))
    have c₂ := H e _ (𝟙 _) _ y JG J hJG hJ rfl
      (fun x => wv U e x y (J (x ≫ pGl U e)) (JG (x ≫ fGl I G e))) (fun _ => rfl)
    have c₃ := rig_val U e (thickObj R I e G).hom hJG hJ _ oneLeft
    have c₄ := hσ' _ (fGl I G e) y JG hJG
    have sv_eq : ∀ (n : ℕ) (τ : H0 U.LG.L n) (q : (thickObj R I e G).left ⟶ G.left),
        sval τ q y JG = sv U n τ q y (JG q) := fun n τ q =>
      sval_of τ q y JG (fun _ => JG q) (fun _ => by rw [Category.comp_id])
    have w₁ : fGl I G e ≫ G.hom = (thickObj R I e G).hom ≫ thick R I e := Over.w (fstG I e G)
    have w₂ : pGl U e ≫ D.toPre.P.A.hom = (thickObj R I e G).hom ≫ thick R I e := Over.w (U.gt e).pG
    simp only [Category.id_comp] at c₂
    rw [sv_eq, sv_eq, w₁, ← act_fGl E e] at c₄
    rw [c₄, Finset.sum_image fun _ _ _ _ h => hinj h]
    refine (alg k' k _ _ _ _ _ _ _ _ c₂ c₃).trans ?_
    rw [c₁, Finset.mul_sum]
    refine Finset.sum_congr rfl fun χ _ => ?_
    have t := E.t_lin e χ _ (𝟙 _) y J hJ
    simp only [Category.id_comp] at t
    rw [hf₁ _ χ rfl _ _ y J hJ, w₂, act_pGl E e]
    refine (congrArg (fun u : ((thickObj R I e G).left.presheaf.stalk y)ˣ => _ * (_ * u.val)) t).trans ?_
    simp only [Units.val_mul]
    ring
end GlobalTheory.PullInt
