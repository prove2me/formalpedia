-- Prove2me | solution 1 for GlobalTheory.WeilCube.weilIs_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T07:16:33.923307+00:00
-- url     : https://prove2.me/submissions/602e23d9-3f64-4e64-a5b9-1ffd141479b8

import Mathlib
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_f6.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_RosatiAdj
import Definitions.hex_58.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_ThetaMove
import Definitions.hex_4c.hex_44.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_WeilIsGrpPullbackIff
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_c1.hex_f3.Thm_GlobalTheory_WeilCube_commIsOf_of_isRatio
import Theorems.hex_0a.hex_9d.Thm_GlobalTheory_WeilCube_exists_theta
import Theorems.hex_26.hex_38.Thm_GlobalTheory_WeilCube_germ_eq_of_unitRes
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_c1.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_unit_ext
import Theorems.hex_56.hex_da.Thm_ReciprocityTheory_ChartRestriction_G_H1_commIsOf_unique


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
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.H1
open scoped CategoryTheory.Obj
open GlobalTheory.WeilCube
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] [IsCommMonObj A] {Lr : RigLB A} (c : CubicalStr A Lr)
namespace GlobalTheory.WeilCube
theorem _root_.solution (hG : GlobalFnsSt) (hA : IsAbelianScheme A) {k : ℕ} {T : Over S} {x y : T ⟶ A} (hx : x ^ k = 1)
    (hy : y ^ k = 1) {e₀ : Γ(T.left, ⊤)ˣ} (he : IsRatio c k x y e₀) (e : Γ(T.left, ⊤)ˣ) :
    WeilIs A Lr.L k x y e ↔ e = e₀ := by
  have rp : ∀ (V : T.left.Opens) (w : T ⟶ A), w ^ k = 1 → (overResι V ≫ w) ^ k = 1 := fun V w hw => by
    rw [← MonObj.comp_pow, hw, MonObj.comp_one]
  have all : ∀ (V : T.left.Opens) (θx θy : ThetaGrp A Lr.L k (overRes V)), θx.pt = overResι V ≫ x →
      θy.pt = overResι V ≫ y → CommIsOf A Lr.L k θx θy (unitRes V e₀) := fun V θx θy h₁ h₂ =>
    commIsOf_of_isRatio c hG hA θx θy (h₁ ▸ rp V x hx) (h₂ ▸ rp V y hy) (by
      rw [h₁, h₂]; exact he.comp c (overResι V))
  constructor
  · intro h
    refine unit_ext fun p _ => ?_
    obtain ⟨V, hp, ⟨θx, θy, h₁, h₂⟩, H⟩ := h p
    exact germ_eq_of_unitRes hp (commIsOf_unique Lr.isLB θx θy _ _ (H θx θy h₁ h₂) (all V θx θy h₁ h₂))
  · rintro rfl p
    obtain ⟨i, hi⟩ := exists_chart Lr.isLB (x.left p)
    obtain ⟨i', hi'⟩ := exists_chart Lr.isLB (y.left p)
    obtain ⟨j, hj⟩ := exists_chart Lr.isLB ((1 : T ⟶ A).left p)
    let V : T.left.Opens := x.left ⁻¹ᵁ Lr.L.U i ⊓ y.left ⁻¹ᵁ Lr.L.U i' ⊓ (1 : T ⟶ A).left ⁻¹ᵁ Lr.L.U j
    have o : ∀ q, (1 : overRes V ⟶ A).left q ∈ Lr.L.U j := fun q => by
      rw [← MonObj.comp_one (overResι V)]; exact q.2.2
    obtain ⟨θx, h₁⟩ := exists_theta c (overResι V ≫ x) (rp V x hx) i j (fun q => q.2.1.1) o
    obtain ⟨θy, h₂⟩ := exists_theta c (overResι V ≫ y) (rp V y hy) i' j (fun q => q.2.1.2) o
    exact ⟨V, ⟨⟨hi, hi'⟩, hj⟩, ⟨θx, θy, h₁, h₂⟩, all V⟩
end GlobalTheory.WeilCube
