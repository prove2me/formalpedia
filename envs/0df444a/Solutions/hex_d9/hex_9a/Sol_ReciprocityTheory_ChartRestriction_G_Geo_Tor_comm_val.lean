-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.comm_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T00:16:14.871823+00:00
-- url     : https://prove2.me/submissions/7f0119f5-9d51-43d5-a0f3-528b95047327

import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_38.hex_6c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidTorsionOfTrivial
import Definitions.hex_cd.hex_8f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_WeilRos
import Theorems.hex_c7.hex_a6.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_thG_mul
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_0b.hex_61.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_cubN_right
import Theorems.hex_4c.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pull
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_0f.hex_3c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isCub_cubV
import Theorems.hex_84.hex_65.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_of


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
theorem _root_.solution (hG : GlobalFnsSt) (hA : IsAbelianScheme A) {k : ℕ} {T : Over S} (θ θ' : ThetaGrp A L.L k T)
    (hx : θ.pt ^ k = 1) (hy : θ'.pt ^ k = 1) (e : Γ(T.left, ⊤)ˣ) {T' : Over S} (σ : T' ⟶ T) (y : T' ⟶ A) {z : T'.left} {J}
    (hJ : Good L.L z J) :
    val (LB.mulGen L.L _ _ _ _ (thG θ) (LB.pullGen L.L _ _ (thG θ') (translT A θ.pt).left)) (lift σ y).left z J =
      val (LB.mulGen L.L _ _ _ _ (LB.mulGen L.L _ _ _ _ (thG θ') (LB.pullGen L.L _ _ (thG θ) (translT A θ'.pt).left))
        (constGen A L.L e)) (lift σ y).left z J ↔ gm σ.left z ⊤ e =
      cubN (cubV c z J) k 1 (σ ≫ θ'.pt) (σ ≫ θ.pt) * (cubN (cubV c z J) k 1 (σ ≫ θ.pt) (σ ≫ θ'.pt))⁻¹ := by
  have C : IsCub (cubV c z J) := isCub_cubV c hJ
  have pk : ∀ {x : T ⟶ A}, x ^ k = 1 → (σ ≫ x) ^ k = 1 := fun h => by rw [← MonObj.comp_pow, h, MonObj.comp_one]
  have hm : (lift σ y).left z ∈ LB.wchart L.L (PEmpty.elim : PEmpty → ((T ⊗ A).left ⟶ A.left)) PEmpty.elim :=
    Set.mem_iInter.2 fun k => k.elim
  have vc : val (constGen A L.L e) (lift σ y).left z J = gm σ.left z ⊤ e := by
    rw [val_of _ _ z J PEmpty.elim fun k => k.elim]
    refine (gm_res (lift σ y).left z le_top hm _).trans ((gm_pull (lift σ y).left (fst T A).left z ⊤ trivial e).trans ?_)
    rw [← Over.comp_left, lift_fst]
  rw [thG_mul c hG hA θ θ' hx hy σ y hJ, val_mul hJ, thG_mul c hG hA θ' θ hy hx σ y hJ, vc]
  have a₁ := cubN_right C (pk hx) (σ ≫ θ'.pt) y
  have a₂ := cubN_right C (pk hy) (σ ≫ θ.pt) y
  rw [C.s01] at a₂
  have E := fun {p q : (T'.left.presheaf.stalk z)ˣ} (e : p = q) => congrArg Additive.ofMul e
  have b₁ := E a₁
  have b₂ := E a₂
  simp only [ofMul_mul] at b₁ b₂
  refine ⟨fun h => Additive.ofMul.injective ?_, fun h => Additive.ofMul.injective ?_⟩
  · have h' := E h
    simp only [ofMul_mul, ofMul_inv] at h' ⊢
    linear_combination (norm := abel) b₂ - b₁ - h'
  · have h' := E h
    simp only [ofMul_mul, ofMul_inv] at h' ⊢
    linear_combination (norm := abel) b₂ - b₁ - h'
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
