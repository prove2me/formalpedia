-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.WeilPull.commIsOf_back
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:06:00.406201+00:00
-- url     : https://prove2.me/submissions/3263cfae-4a61-4622-b056-ff7607a5505a

import Mathlib
import Definitions.hex_37.hex_50.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_AdelicGroupAlgebraActionInjective
import Definitions.hex_03.hex_1c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHTFormOver
import Definitions.hex_4a.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushInvertible
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_58.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_ThetaMove
import Definitions.hex_ca.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_WeilPairingPullbackIff
import Theorems.hex_ce.hex_16.Thm_GlobalTheory_CompanionTheory_Ar_WeilPull_cg_move
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
import Theorems.hex_08.hex_67.Thm_ReciprocityTheory_ChartRestriction_G_H1_psi_fst
import Theorems.hex_cd.hex_f4.Thm_ReciprocityTheory_ChartRestriction_G_H1_psi_snd
import Theorems.hex_32.hex_2a.Thm_ReciprocityTheory_ChartRestriction_G_H1_psi_tr
import Theorems.hex_02.hex_36.Thm_ReciprocityTheory_ChartRestriction_G_H1_psi_transl
import Theorems.hex_05.hex_7b.Thm_ReciprocityTheory_ChartRestriction_G_H1_transl_comm
import Theorems.hex_20.hex_0d.Thm_ReciprocityTheory_ChartRestriction_G_H1_transl_snd
import Theorems.hex_cd.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_H1_val_constGen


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.H1 ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.WeilPull
variable {S S' : Scheme.{0}} {G : Over S} [GrpObj G] {A : Over S'} [GrpObj A] [IsCommMonObj A]
  {f : S' ⟶ S} {φ : A.left ⟶ G.left} (hp : IsGrpPullback A G f φ)
  {T : Over S'} {T₀ : Over S} (τ : T.left ⟶ T₀.left) (hτ : τ ≫ T₀.hom = T.hom ≫ f)
  {L₀ : LB G.left} {L₁ : LB A.left}
namespace GlobalTheory.CompanionTheory.Ar.WeilPull
theorem _root_.solution (ρ : (T₀ ⊗ G).left ⟶ (T ⊗ A).left) (hρ : ρ ≫ (psiO hp τ hτ).left = 𝟙 _)
    (hL₀ : L₀.IsLB) (hL₁ : L₁.IsLB) (w : LB.Iso L₁ (L₀.pull φ)) (k : ℤ)
    (θx₀ θy₀ : ThetaGrp G L₀ k T₀) (θx θy : ThetaGrp A L₁ k T)
    (hx : τ ≫ θx₀.pt.left = θx.pt.left ≫ φ) (hy : τ ≫ θy₀.pt.left = θy.pt.left ≫ φ)
    (mx : PMaps w ![(snd T A).left, (translPt A θx.pt).left] ![(snd T₀ G).left, (translPt G θx₀.pt).left] ![k, -k]
      θx.φ θx₀.φ (psiO hp τ hτ).left)
    (my : PMaps w ![(snd T A).left, (translPt A θy.pt).left] ![(snd T₀ G).left, (translPt G θy₀.pt).left] ![k, -k]
      θy.φ θy₀.φ (psiO hp τ hτ).left)
    (c₀ : Γ(T₀.left, ⊤)ˣ) (c : Γ(T.left, ⊤)ˣ)
    (hc : ∀ (Z : Scheme.{0}) (r : Z ⟶ T.left) (z : Z), gm (r ≫ τ) z ⊤ c₀ = gm r z ⊤ c)
    (H : CommIsOf A L₁ k θx θy c) : CommIsOf G L₀ k θx₀ θy₀ c₀ := by
  refine corr_of_val hL₀ fun y J₀ hJ₀ => ?_
  choose J hJ using fun χ : (T₀ ⊗ G).left ⟶ A.left => exists_chart hL₁ (χ y)
  have hA : Good L₁ y J := hJ
  let W : ((T₀ ⊗ G).left ⟶ A.left) → ((T₀ ⊗ G).left.presheaf.stalk y)ˣ := fun ψ => gw w ψ y (J₀ (ψ ≫ φ)) (J ψ)
  have rel : ∀ (θ₀ : ThetaGrp G L₀ k T₀) (θ : ThetaGrp A L₁ k T), τ ≫ θ₀.pt.left = θ.pt.left ≫ φ →
      PMaps w ![(snd T A).left, (translPt A θ.pt).left] ![(snd T₀ G).left, (translPt G θ₀.pt).left] ![k, -k]
        θ.φ θ₀.φ (psiO hp τ hτ).left →
      ∀ r : (T₀ ⊗ G).left ⟶ (T ⊗ A).left, val θ₀.φ (r ≫ (psiO hp τ hτ).left) y J₀ =
        (W (r ≫ (snd T A).left) ^ k * W (r ≫ (translPt A θ.pt).left) ^ (-k)) * val θ.φ r y J := by
    intro θ₀ θ hθ m r
    have e₀ : (r ≫ (psiO hp τ hτ).left) ≫ (snd T₀ G).left = (r ≫ (snd T A).left) ≫ φ := by
      rw [Category.assoc, Category.assoc, psi_snd]
    have e₁ : (r ≫ (psiO hp τ hτ).left) ≫ (translPt G θ₀.pt).left = (r ≫ (translPt A θ.pt).left) ≫ φ := by
      rw [Category.assoc, Category.assoc, psi_tr hp τ hτ _ _ hθ]
    have e : ∀ i, (r ≫ (psiO hp τ hτ).left) ≫ ![(snd T₀ G).left, (translPt G θ₀.pt).left] i =
        (r ≫ ![(snd T A).left, (translPt A θ.pt).left] i) ≫ φ := fun i => by
      fin_cases i
      · exact e₀
      · exact e₁
    calc val θ₀.φ (r ≫ (psiO hp τ hτ).left) y J₀ = _ :=
          m _ r y _ (fun i => J (r ≫ ![(snd T A).left, (translPt A θ.pt).left] i)) (fun i => by
            show _ ∈ L₀.U (J₀ ((r ≫ (psiO hp τ hτ).left) ≫ _))
            rw [e i]; exact hJ₀ _) (fun i => hJ _)
      _ = _ := by
        congr 1
        simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [e₀, e₁]
  have t₁ : (ρ ≫ (translT A θx.pt).left) ≫ (psiO hp τ hτ).left = (translT G θx₀.pt).left := by
    rw [Category.assoc, psi_transl hp τ hτ _ _ hx, ← Category.assoc, hρ, Category.id_comp]
  have t₂ : (ρ ≫ (translT A θy.pt).left) ≫ (psiO hp τ hτ).left = (translT G θy₀.pt).left := by
    rw [Category.assoc, psi_transl hp τ hτ _ _ hy, ← Category.assoc, hρ, Category.id_comp]
  have a₁ := rel θx₀ θx hx mx ρ
  have a₂ := rel θy₀ θy hy my (ρ ≫ (translT A θx.pt).left)
  have a₃ := rel θy₀ θy hy my ρ
  have a₄ := rel θx₀ θx hx mx (ρ ≫ (translT A θy.pt).left)
  rw [hρ] at a₁ a₃
  rw [t₁, Category.assoc, Category.assoc, transl_snd] at a₂
  rw [t₂, Category.assoc, Category.assoc, transl_snd] at a₄
  have hE : val (Z := (T₀ ⊗ G).left) θx.φ ρ y J * val θy.φ (ρ ≫ (translT A θx.pt).left) y J =
      val (Z := (T₀ ⊗ G).left) θy.φ ρ y J * val θx.φ (ρ ≫ (translT A θy.pt).left) y J *
        val (Z := (T₀ ⊗ G).left) (constGen A L₁ c) ρ y J := by
    have h0 := val_corr hA H ρ
    exact ((val_mul hA _ _ _).trans (congrArg (val (Z := (T₀ ⊗ G).left) θx.φ ρ y J * ·) (val_pull hA _ _ _))).symm.trans
      (h0.trans ((val_mul hA _ _ _).trans (congrArg (· * _) ((val_mul hA _ _ _).trans
        (congrArg (val (Z := (T₀ ⊗ G).left) θy.φ ρ y J * ·) (val_pull hA _ _ _))))))
  have hcst : val (constGen G L₀ c₀) (𝟙 _) y J₀ = val (Z := (T₀ ⊗ G).left) (constGen A L₁ c) ρ y J := by
    rw [val_constGen, val_constGen, Category.id_comp, ← hc, Category.assoc, ← psi_fst hp τ hτ, ← Category.assoc, hρ,
      Category.id_comp]
  refine ((val_mul hJ₀ _ _ _).trans (congrArg (val θx₀.φ (𝟙 _) y J₀ * ·) (val_pull hJ₀ _ _ _))).trans
    (Eq.trans ?_ ((val_mul hJ₀ _ _ _).trans (congrArg (· * _) ((val_mul hJ₀ _ _ _).trans
      (congrArg (val θy₀.φ (𝟙 _) y J₀ * ·) (val_pull hJ₀ _ _ _))))).symm)
  rw [Category.id_comp, Category.id_comp, a₁, a₂, a₃, a₄, transl_comm θx.pt θy.pt, hcst]
  simp only [zpow_neg]
  exact cg_move _ _ _ _ _ _ _ _ _ hE
end GlobalTheory.CompanionTheory.Ar.WeilPull
