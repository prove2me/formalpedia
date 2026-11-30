-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.weilIs_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T00:39:16.154223+00:00
-- url     : https://prove2.me/submissions/6a50ecb1-867d-4551-95ef-8cba6c9910b2

import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_38.hex_6c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidTorsionOfTrivial
import Definitions.hex_cd.hex_8f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_WeilRos
import Theorems.hex_75.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_local_gen
import Theorems.hex_4b.hex_d4.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_theta
import Theorems.hex_d9.hex_9a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_comm_val
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_e5.hex_5d.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_inj
import Theorems.hex_4c.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pull
import Theorems.hex_c1.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_unit_ext
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] [IsCommMonObj A] {L : RigLB A} (c : CubicalStr A L)
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
theorem _root_.solution (hG : GlobalFnsSt) (hA : IsAbelianScheme A) {k : ℕ} {T : Over S} {x y : T ⟶ A} (hx : x ^ k = 1)
    (hy : y ^ k = 1) {w : Γ(T.left, ⊤)ˣ} (hw : ∀ (T' : Over S) (σ : T' ⟶ T) (z : T'.left) (J), Good L.L z J → gm σ.left z ⊤ w =
      cubN (cubV c z J) k 1 (σ ≫ y) (σ ≫ x) * (cubN (cubV c z J) k 1 (σ ≫ x) (σ ≫ y))⁻¹) (e : Γ(T.left, ⊤)ˣ) :
    WeilIs A L.L k x y e ↔ e = w := by
  have pk : ∀ {T' : Over S} (σ : T' ⟶ T) {x : T ⟶ A}, x ^ k = 1 → (σ ≫ x) ^ k = 1 := fun σ _ h => by
    rw [← MonObj.comp_pow, h, MonObj.comp_one]
  constructor
  · refine fun h => unit_ext fun p _ => ?_
    obtain ⟨V, hV, ⟨θ, θ', h₁, h₂⟩, hc⟩ := h p
    let z : (overRes V).left := ⟨p, hV⟩
    choose J hJ using fun ψ : (overRes V).left ⟶ A.left => exists_chart L.isLB (ψ z)
    have e₁ := (comm_val c hG hA θ θ' (h₁ ▸ pk _ hx) (h₂ ▸ pk _ hy) (unitRes V e) (𝟙 _) 1 hJ).1
      (val_corr hJ (hc θ θ' h₁ h₂) _)
    rw [Category.id_comp, Category.id_comp, h₁, h₂, ← hw _ (overResι V) z J hJ] at e₁
    exact gm_inj V.ι z (U := ⊤) (U' := ⊤) trivial trivial (((gm_pull (𝟙 _) V.ι z ⊤ trivial e).trans (by rw [Category.id_comp])).symm.trans e₁)
  · rintro rfl p
    obtain ⟨V₁, hV₁, v₁, hv₁⟩ := exists_local_gen L.isLB (K := Fin 2) ![(1 : T ⟶ A).left, x.left] ![(k : ℤ), -(k : ℤ)] p
    obtain ⟨V₂, hV₂, v₂, hv₂⟩ := exists_local_gen L.isLB (K := Fin 2) ![(1 : T ⟶ A).left, y.left] ![(k : ℤ), -(k : ℤ)] p
    have ex : ∀ (W : T.left.Opens) (le : V₁ ⊓ V₂ ≤ W) (q : T ⟶ A), q ^ k = 1 → ∀ v : LB.Gen (LB.LinComb L.L
        (fun i => W.ι ≫ (![(1 : T ⟶ A).left, q.left] : Fin 2 → _) i) ![(k : ℤ), -(k : ℤ)]), v.IsGen →
        ∃ θ : ThetaGrp A L.L k (overRes (V₁ ⊓ V₂)), θ.pt = overResι (V₁ ⊓ V₂) ≫ q := fun W le q hq v hv =>
      exists_theta c (pk _ hq) (LB.pullGen L.L _ _ v (T.left.homOfLE le)) (pullGen_isGen _ _ _ _ hv _) fun U _ h => by
        rw [Fin.prod_univ_two, ← Category.assoc, ← Category.assoc, Scheme.homOfLE_ι, ← MonObj.comp_one (overResι (V₁ ⊓ V₂))]
        rfl
    obtain ⟨θ₁, e₁⟩ := ex V₁ inf_le_left x hx v₁ hv₁
    obtain ⟨θ₂, e₂⟩ := ex V₂ inf_le_right y hy v₂ hv₂
    refine ⟨V₁ ⊓ V₂, ⟨hV₁, hV₂⟩, ⟨θ₁, θ₂, e₁, e₂⟩, fun θ θ' h₁ h₂ => corr_of_val L.isLB fun z J hJ => ?_⟩
    have i₁ : (lift (fst (overRes (V₁ ⊓ V₂)) A) (snd _ A)).left = 𝟙 _ := by
      rw [lift_fst_snd]; rfl
    have key := (comm_val c hG hA θ θ' (h₁ ▸ pk _ hx) (h₂ ▸ pk _ hy) (unitRes (V₁ ⊓ V₂) e) (fst _ A) (snd _ A) hJ).2 (by
      rw [h₁, h₂, ← Category.assoc, ← Category.assoc, ← hw _ (fst _ A ≫ overResι (V₁ ⊓ V₂)) z J hJ]
      exact gm_pull _ (V₁ ⊓ V₂).ι z ⊤ trivial e)
    rw [i₁] at key
    exact key
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
