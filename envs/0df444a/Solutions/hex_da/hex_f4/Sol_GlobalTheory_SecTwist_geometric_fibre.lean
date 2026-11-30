-- Prove2me | solution 1 for GlobalTheory.SecTwist.geometric_fibre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:05:18.936214+00:00
-- url     : https://prove2.me/submissions/010955d5-eb3d-487d-bcb9-4bab90444c24

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_09.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_FinrankOfIsSecBasis
import Theorems.hex_f0.hex_d9.Thm_GlobalTheory_SecTwist_iso_of_gen_three
import Theorems.hex_69.hex_d0.Thm_GlobalTheory_SecTwist_translT_translPt
import Theorems.hex_e3.hex_9f.Thm_GlobalTheory_SecTwist_translPt_one
import Theorems.hex_0e.hex_a8.Thm_GlobalTheory_SecTwist_isIso_translT_left
import Theorems.hex_ca.hex_11.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_chartPull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_01.hex_d8.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_iso_linComb
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff
import Theorems.hex_7e.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_linComb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.SecTwist
variable {X X' Y Z : Scheme.{0}} {R R' : Type} [CommRing R] [CommRing R']
namespace GlobalTheory.SecTwist
theorem _root_.solution (hBC : PolBaseChangeSt)
    (hTW : ∀ (S : Scheme.{0}) [IsLocallyNoetherian S] (P : PolAV S) (K : Type) [Field K] [IsAlgClosed K]
      (t : Spec (CommRingCat.of K) ⟶ S) (q : ℕ), 1 ≤ q → ∀ c : Over.mk t ⟶ P.A, ∃ d : Over.mk t ⟶ P.A, d ^ q = c ∧
      ∃ w : LB.Gen (LB.LinComb P.L (K := Fin 3) ![(snd (Over.mk t) P.A).left, (translPt P.A c).left,
        (translPt P.A d).left] ![(q : ℤ) - 1, 1, -(q : ℤ)]), w.IsGen)
    {S : Scheme.{0}} (P : PolAV S) (q : ℕ) (hq : 1 ≤ q) {T : Over S} (c : T ⟶ P.A)
    (K : Type) [Field K] [IsAlgClosed K] (σ : Spec (CommRingCat.of K) ⟶ T.left) :
    ∃ (P' : PolAV (Spec (CommRingCat.of K))) (π : (baseOver _ ⊗ P'.A).left ⟶ (T ⊗ P.A).left), P'.g = P.g ∧
      IsPullback π (fst (baseOver _) P'.A).left (fst T P.A).left σ ∧
      LBIso (LPow P'.A P'.L q (baseOver _)) ((twistLB P.A P.L q c).pull π) := by
  obtain ⟨P', G, hG, hdim, hmul, w₀, hw₀⟩ := hBC S _ (σ ≫ T.hom) P
  let T' := baseOver (Spec (CommRingCat.of K))
  have hc : (σ ≫ c.left) ≫ P.A.hom = 𝟙 _ ≫ σ ≫ T.hom := by rw [Category.assoc, Over.w c, Category.id_comp]
  let c' : T' ⟶ P'.A := Over.homMk (hG.lift _ _ hc) (hG.lift_snd _ _ _)
  have hc' : c'.left ≫ G = σ ≫ c.left := hG.lift_fst _ _ _
  obtain ⟨d, -, w, hw⟩ := hTW _ P' K (𝟙 _) q hq c'
  have hf : (fst T' P'.A).left = (T' ⊗ P'.A).hom := (Category.comp_id _).symm.trans (Over.w (fst T' P'.A))
  let a : Over.mk ((T' ⊗ P'.A).hom ≫ σ ≫ T.hom) ⟶ T := Over.homMk ((fst T' P'.A).left ≫ σ) (by
    rw [hf]; exact Category.assoc _ _ _)
  let j := lift a (toBase hG.w (snd T' P'.A))
  have j₁ : j.left ≫ (fst T P.A).left = (fst T' P'.A).left ≫ σ :=
    congrArg (fun q => q.left) (lift_fst a (toBase hG.w (snd T' P'.A)))
  have j₂ : j.left ≫ (snd T P.A).left = (snd T' P'.A).left ≫ G :=
    congrArg (fun q => q.left) (lift_snd a (toBase hG.w (snd T' P'.A)))
  have j₃ : j.left ≫ (translPt P.A c).left = (translPt P'.A c').left ≫ G := by
    have e₁ : j ≫ translPt P.A c = (a ≫ c) * toBase hG.w (snd T' P'.A) := by
      show j ≫ ((fst T P.A ≫ c) * snd T P.A) = _
      rw [MonObj.comp_mul, lift_fst_assoc, lift_snd]
    have e₂ : toBase hG.w (fst T' P'.A ≫ c') = a ≫ c := Over.OverMorphism.ext
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hc').trans (Category.assoc _ _ _).symm))
    have e₃ := hmul _ (fst T' P'.A ≫ c') (snd T' P'.A)
    rw [e₂, ← e₁] at e₃
    exact (congrArg (fun q => q.left) e₃).symm
  have pj : IsPullback j.left (fst T' P'.A).left (fst T P.A).left σ := by
    refine IsPullback.of_right ?_ j₁ (IsPullback.of_hasPullback T.hom P.A.hom).flip
    have := (IsPullback.of_hasPullback T'.hom P'.A.hom).flip.paste_horiz hG
    refine (congrArg₂ (fun a b => IsPullback a (fst T' P'.A).left P.A.hom b) j₂ (Category.id_comp _).symm).mpr this
  let τ := (translT P'.A d⁻¹).left
  haveI : IsIso τ := isIso_translT_left P'.A d⁻¹
  have τ₁ : τ ≫ (fst T' P'.A).left = (fst T' P'.A).left :=
    congrArg (fun q => q.left) (lift_fst _ _ : translT P'.A d⁻¹ ≫ _ = _)
  have τ₂ : (snd T' P'.A).left = τ ≫ (translPt P'.A d).left := by
    have := translT_translPt P'.A d⁻¹ d
    rw [mul_inv_cancel, translPt_one] at this
    exact (congrArg (fun q => q.left) this).symm
  refine ⟨P', τ ≫ j.left, hdim, ?_, ?_⟩
  · have : IsPullback τ (fst T' P'.A).left (fst T' P'.A).left (𝟙 _) :=
      IsPullback.of_horiz_isIso ⟨τ₁.trans (Category.comp_id _).symm⟩
    have := this.paste_horiz pj
    rwa [Category.id_comp] at this
  · obtain ⟨w₁, hw₁⟩ := LBIso.symm ⟨w₀, hw₀⟩
    have H := (iso_of_gen_three P'.L _ _ _ _ _ _ w hw).trans (LB.isLB_linComb P'.isLB _ _) (LB.isLB_linComb P'.isLB _ _)
      (LB.isLB_linComb P.isLB _ _) (iso_linComb ((isGen_iff w₁).1 hw₁) _ _)
    have H' := H.chartPull (chartPullSame P'.L (fun _ : Fin 1 => (snd T' P'.A).left) _ _ τ fun _ => τ₂)
      (chartPullSame P.L (fun k => (τ ≫ j.left) ≫ ![(snd T P.A).left, (translPt P.A c).left] k) _ _ τ fun k => by
        rw [Category.assoc]
        fin_cases k
        exacts [congrArg (τ ≫ ·) j₂, congrArg (τ ≫ ·) j₃])
    exact H'.chartPull (chartPullId _) (chartPullOut P.L _ _ _ _ fun _ => rfl)
end GlobalTheory.SecTwist
