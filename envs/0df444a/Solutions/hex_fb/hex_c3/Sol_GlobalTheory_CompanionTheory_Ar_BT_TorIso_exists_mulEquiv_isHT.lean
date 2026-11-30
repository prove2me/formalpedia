-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.BT.TorIso.exists_mulEquiv_isHT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:43:57.455819+00:00
-- url     : https://prove2.me/submissions/3e0f4e95-206e-457b-96ff-808fc9d488c1

import Mathlib
import Definitions.hex_37.hex_50.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_AdelicGroupAlgebraActionInjective
import Definitions.hex_03.hex_1c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHTFormOver
import Definitions.hex_4a.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushInvertible
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_7a.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorusPointOverFractionField
import Definitions.hex_ad.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionAlongUniqueUpToIso
import Theorems.hex_34.hex_99.Thm_GlobalTheory_CompanionTheory_Ar_BT_TorIso_exists_hom
import Theorems.hex_a2.hex_ff.Thm_GlobalTheory_CompanionTheory_Ar_BT_TorIso_hom_mul
import Theorems.hex_8d.hex_ec.Thm_GlobalTheory_CompanionTheory_Ar_BT_TorIso_exists_pt
import Theorems.hex_3a.hex_d0.Thm_GlobalTheory_CompanionTheory_Ar_BT_TorIso_pt_injective
import Theorems.hex_a5.hex_0e.Thm_GlobalTheory_CompanionTheory_Ar_BT_TorIso_valAt_comp
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.BT.TorIso
variable {R : Type} [CommRing R] [IsDomain R] {T₁ T₂ : Type} [CommGroup T₁] [CommGroup T₂]
  {Γ₁ : BT.QFGroup R T₁} {Γ₂ : BT.QFGroup R T₂} {S : Scheme.{0}} {G : Over S} [GrpObj G] {x : Sp R ⟶ S} {N : ℕ}
  {i₁ : Γ₁.G.left ⟶ G.left} {i₂ : Γ₂.G.left ⟶ G.left}
namespace GlobalTheory.CompanionTheory.Ar.BT.TorIso
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] (T₁ T₂ : Type) [CommGroup T₁] [CommGroup T₂] (Γ₁ : BT.QFGroup R T₁) (Γ₂ : BT.QFGroup R T₂) (S : Scheme.{0}) (G : Over S) [GrpObj G] (x : Sp R ⟶ S) (N : ℕ) (i₁ : Γ₁.G.left ⟶ G.left) (i₂ : Γ₂.G.left ⟶ G.left), Γ₁.IsTorsionAlong G x N i₁ → Γ₂.IsTorsionAlong G x N i₂ → ∃ b : T₁ ≃* T₂, ∀ (L : Type) [AddCommGroup L] [Module R L] (M : LieModel G x L) (χ : T₁ →* Rˣ) (w : Module.Dual R L), Γ₁.IsHT i₁ M N χ w → Γ₂.IsHT i₂ M N (χ.comp b.symm.toMonoidHom) w := by
  intro R _ _ T₁ T₂ _ _ Γ₁ Γ₂ S G _ x N i₁ i₂ h₁ h₂
  obtain ⟨ψ, hψ⟩ := exists_hom h₁ h₂
  obtain ⟨ψ', hψ'⟩ := exists_hom h₂ h₁
  have c₁ : ψ ≫ ψ' = 𝟙 _ := h₁.inj _ _ _ (by simp [hψ, hψ'])
  have c₂ : ψ' ≫ ψ = 𝟙 _ := h₂.inj _ _ _ (by simp [hψ, hψ'])
  choose f hf using exists_pt (Γ₁ := Γ₁) (Γ₂ := Γ₂) ψ
  choose f' hf' using exists_pt (Γ₁ := Γ₂) (Γ₂ := Γ₁) ψ'
  have fmul : ∀ a c, f (a * c) = f a * f c := fun a c => pt_injective Γ₂ (by
    rw [← hf, map_mul, map_mul, hom_mul h₁ h₂ ψ hψ, hf, hf])
  let b : T₁ ≃* T₂ :=
    { toFun := f
      invFun := f'
      left_inv := fun t => pt_injective Γ₁ (by rw [← hf', ← hf, Category.assoc, c₁, Category.comp_id])
      right_inv := fun t => pt_injective Γ₂ (by rw [← hf, ← hf', Category.assoc, c₂, Category.comp_id])
      map_mul' := fmul }
  refine ⟨b, ?_⟩
  rintro L _ _ M χ w ⟨s, hs, hv⟩
  refine ⟨ψ'.left.appTop s, fun t => ?_, fun e => ?_⟩
  · have e₁ : (Γ₂.pt t).left ≫ ψ'.left = (Γ₁.pt (f' t)).left := congrArg (fun z => z.left) (hf' t)
    refine (valAt_comp _ _ s).symm.trans ?_
    rw [e₁]
    exact hs (f' t)
  · obtain ⟨v, v₁, v₂, v₃⟩ := hv e
    have e₁ : ψ.left ≫ ψ'.left = 𝟙 _ := congrArg (fun z => z.left) c₁
    refine ⟨v ≫ ψ.left, ?_, ?_, ?_⟩
    · rw [Category.assoc, Over.w ψ, v₁]
    · rw [Category.assoc, hψ, v₂]
    · refine (valAt_comp _ _ s).symm.trans ?_
      rw [Category.assoc, e₁, Category.comp_id]
      exact v₃
end GlobalTheory.CompanionTheory.Ar.BT.TorIso
