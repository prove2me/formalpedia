-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LocFn.Spread.exists_away_frames
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:55:27.802226+00:00
-- url     : https://prove2.me/submissions/f47fc086-8006-4bca-894d-c1632cdcae6f

import Mathlib
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_9c.hex_41.Def_Formalism_LocalToGlobal_ProjectiveLattices_VAtVNeBot
import Definitions.hex_e6.hex_74.Def_Formalism_LocalToGlobal_ProjectiveLattices_RulInst
import Definitions.hex_e3.hex_00.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StableEig
import Definitions.hex_89.hex_62.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_EigenBasisIffTangentBasis
import Definitions.hex_eb.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsTangentVectorBasisAtPointBaseChange
import Definitions.hex_01.hex_77.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameChangeCommBaseChange
import Definitions.hex_30.hex_c4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniformBaseChange_PullGt
import Definitions.hex_dd.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FramePointMultiplicityCompat
import Theorems.hex_94.hex_5f.Thm_GlobalTheory_CompanionTheory_Ar_LocFn_Spread_exists_away_lift
import Theorems.hex_42.hex_62.Thm_GlobalTheory_CompanionTheory_Ar_LocFn_Spread_exists_spread
import Theorems.hex_a6.hex_51.Thm_GlobalTheory_CompanionTheory_Ar_LocFn_Spread_spread_family
import Theorems.hex_5f.hex_fa.Thm_GlobalTheory_Frames_ChgBC_spMap_comp_ring
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_90.hex_6e.Thm_GlobalTheory_SqZero_IsLiftAlong_mul
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.LocFn
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LocFn GlobalTheory.CompanionTheory.Ar.LocFn.Spread
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
namespace GlobalTheory.CompanionTheory.Ar.LocFn.Spread
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Y : Model Xo c β) (S : Type) [CommRing S] [Algebra c.F S] (z : Formalism.L2.Pj.FrPt Xo c S) (q : Ideal S) [q.IsPrime] (R : Type) [CommRing R] (x : Sp R ⟶ Y.X) [IsOpenImmersion x] (θ : R →+* (Localization.AtPrime q)) (σ₁ σ₂ : E →+* ℂ) (n₁ n₂ : ℕ) (h₁ : D.mult σ₁ = n₁) (h₂ : D.mult σ₂ = n₂) (e₁ : Fin n₁ → (epsAt x ⟶ Y.t.G)) (e₂ : Fin n₂ → (epsAt x ⟶ Y.t.G)) (C₁ : Matrix (Fin n₁) (Fin n₁) (Localization.AtPrime q)) (C₂ : Matrix (Fin n₂) (Fin n₂) (Localization.AtPrime q)), spMap θ ≫ x = spMap (algebraMap S (Localization.AtPrime q)) ≫ zPt z ≫ Y.j → (∀ i, GlobalTheory.CompanionTheory.Ar.IsTanAt Y.t.G x (e₁ i)) → (∀ i, GlobalTheory.CompanionTheory.Ar.IsTanAt Y.t.G x (e₂ i)) → IsUnit C₁.det → IsUnit C₂.det → (∀ i, ∃ V : Sp (DualNumber (Localization.AtPrime q)) ⟶ Xo.univ.t.G.left, Tied Y (spMap (algebraMap S (Localization.AtPrime q)) ≫ zPt z) V (spMap (Formalism.L2.Pj.dualMap θ) ≫ (e₁ i).left) ∧ Formalism.L2.Pj.IsCombAt (spMap (algebraMap S (Localization.AtPrime q)) ≫ z.x) (fun k => spMap (Formalism.L2.Pj.dualMap (algebraMap S (Localization.AtPrime q))) ≫ z.u σ₁ (k.cast h₁.symm)) (C₁ i) V) → (∀ i, ∃ V : Sp (DualNumber (Localization.AtPrime q)) ⟶ Xo.univ.t.G.left, Tied Y (spMap (algebraMap S (Localization.AtPrime q)) ≫ zPt z) V (spMap (Formalism.L2.Pj.dualMap θ) ≫ (e₂ i).left) ∧ Formalism.L2.Pj.IsCombAt (spMap (algebraMap S (Localization.AtPrime q)) ≫ z.x) (fun k => spMap (Formalism.L2.Pj.dualMap (algebraMap S (Localization.AtPrime q))) ≫ z.u σ₂ (k.cast h₂.symm)) (C₂ i) V) → ∃ (g : S) (θ' : R →+* (Localization.Away g)) (C₁' : Matrix (Fin n₁) (Fin n₁) (Localization.Away g)) (C₂' : Matrix (Fin n₂) (Fin n₂) (Localization.Away g)), g ∉ q ∧ spMap θ' ≫ x = spMap (algebraMap S (Localization.Away g)) ≫ zPt z ≫ Y.j ∧ IsUnit C₁'.det ∧ IsUnit C₂'.det ∧ (∀ i, ∃ V : Sp (DualNumber (Localization.Away g)) ⟶ Xo.univ.t.G.left, Tied Y (spMap (algebraMap S (Localization.Away g)) ≫ zPt z) V (spMap (Formalism.L2.Pj.dualMap θ') ≫ (e₁ i).left) ∧ Formalism.L2.Pj.IsCombAt (spMap (algebraMap S (Localization.Away g)) ≫ z.x) (fun k => spMap (Formalism.L2.Pj.dualMap (algebraMap S (Localization.Away g))) ≫ z.u σ₁ (k.cast h₁.symm)) (C₁' i) V) ∧ (∀ i, ∃ V : Sp (DualNumber (Localization.Away g)) ⟶ Xo.univ.t.G.left, Tied Y (spMap (algebraMap S (Localization.Away g)) ≫ zPt z) V (spMap (Formalism.L2.Pj.dualMap θ') ≫ (e₂ i).left) ∧ Formalism.L2.Pj.IsCombAt (spMap (algebraMap S (Localization.Away g)) ≫ z.x) (fun k => spMap (Formalism.L2.Pj.dualMap (algebraMap S (Localization.Away g))) ≫ z.u σ₂ (k.cast h₂.symm)) (C₂' i) V) := by
  intro E _ _ _ H D l Xo c O _ β Y S _ _ z q _ R _ x _ θ σ₁ σ₂ n₁ n₂ h₁ h₂ e₁ e₂ C₁ C₂ hθ ht₁ ht₂ hC₁ hC₂ hy₁ hy₂
  subst h₁ h₂
  obtain ⟨g₀, θ₀, hg₀, hθ₀, hι⟩ := exists_away_lift x (zPt z ≫ Y.j) q θ hθ
  have hu₀ : IsUnit (algebraMap S (Localization.AtPrime q) g₀) :=
    (IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime q) q g₀).2 hg₀
  let ι : Localization.Away g₀ →+* Localization.AtPrime q := IsLocalization.Away.lift g₀ hu₀
  have hιφ : ι.comp (algebraMap S _) = algebraMap S _ := IsLocalization.Away.lift_comp g₀ hu₀
  obtain ⟨Z₁, d₁, hZ₁, hd₁, F₁⟩ := spread_family Y z q x θ σ₁ e₁ C₁ g₀ θ₀ ι hιφ (hι ι hιφ) hθ₀ ht₁ hC₁ hy₁
  obtain ⟨Z₂, d₂, hZ₂, hd₂, F₂⟩ := spread_family Y z q x θ σ₂ e₂ C₂ g₀ θ₀ ι hιφ (hι ι hιφ) hθ₀ ht₂ hC₂ hy₂
  classical
  obtain ⟨g, ρ, hg, hρ, hZ, hd⟩ := exists_spread q g₀ hg₀ ι hιφ (Z₁ ∪ Z₂)
    (fun b hb => (Finset.mem_union.1 hb).elim (hZ₁ b) (hZ₂ b)) (d₁ * d₂)
    (by rw [map_mul]; exact hd₁.mul hd₂)
  rw [map_mul] at hd
  obtain ⟨C₁', u₁, G₁⟩ := F₁ (Localization.Away g) ρ (fun b hb => hZ b (Finset.mem_union_left _ hb))
    (isUnit_of_mul_isUnit_left hd)
  obtain ⟨C₂', u₂, G₂⟩ := F₂ (Localization.Away g) ρ (fun b hb => hZ b (Finset.mem_union_right _ hb))
    (isUnit_of_mul_isUnit_right hd)
  rw [hρ] at G₁ G₂
  refine ⟨g, ρ.comp θ₀, C₁', C₂', hg, ?_, u₁, u₂, G₁, G₂⟩
  rw [← GlobalTheory.Frames.ChgBC.spMap_comp_ring, Category.assoc, hθ₀, ← Category.assoc,
    GlobalTheory.Frames.ChgBC.spMap_comp_ring, hρ]
end GlobalTheory.CompanionTheory.Ar.LocFn.Spread
