-- Prove2me | solution 1 for P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ros_pow__77614fd0cfe1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T08:12:56.980368+00:00
-- url     : https://prove2.me/submissions/0364e938-4c2a-4070-879f-97a3e941e5bd

import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_fe.hex_0c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullFEPf
import Definitions.hex_e7.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThetaVV
import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Theorems.hex_0d.hex_27.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_face__8d4277abb339
import Theorems.hex_d0.hex_5f.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_face__944b82dcaa95
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_0f.hex_3c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isCub_cubV
import Theorems.hex_44.hex_28.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ros_add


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
variable {S : Scheme.{0}} {A : Over S} [GrpObj A]
variable [IsCommMonObj A] {L : RigLB A} (c : CubicalStr A L)
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
theorem _root_.solution (hG : GlobalFnsSt) (hA : IsAbelianScheme A) (f g : A ⟶ A) [IsMonHom f] [IsMonHom g]
    (u : LB.Gen (LB.LinComb L.L (rosatiφ A f g) rosatiε)) (hu : u.IsGen)
    (n : LB.Gen.Corr L.L _ _ _ _ (LB.pullGen L.L _ _ u (zero2 A)) (LB.oneGen L.L)) {T : Over S} {z : T.left} {J}
    (hJ : Good L.L z J) {k : ℕ} {x m : T ⟶ A} (hx : x ^ k = 1) (hm : m ^ k = 1) (hf : m ≫ f = 1) :
    cubN (cubV c z J) k 1 m (x ≫ g) = cubN (cubV c z J) k 1 (x ≫ g) m := by
  have C : IsCub (cubV c z J) := isCub_cubV c hJ
  have ra := fun x x' y => ros_add c hG hA f g u hu n hJ x x' y
  have u₁ : ∀ w, val₂ u z J (1 : T ⟶ A) w = 1 := fun w => by
    have e := (ra 1 1 w).1
    rw [_root_.mul_one, MonObj.one_comp f, C.face, C.face, _root_.mul_one, _root_.one_mul] at e
    exact mul_eq_left.1 e.symm
  have u₂ : ∀ w, val₂ u z J w (1 : T ⟶ A) = 1 := fun w => by
    have e := (ra 1 1 w).2
    rw [_root_.mul_one, MonObj.one_comp g, C.face₃, C.face₃, _root_.mul_one, _root_.one_mul] at e
    exact mul_eq_left.1 e.symm
  have a : ∀ j, val₂ u z J (m ^ j) x * cubN (cubV c z J) j 1 m (x ≫ g) = val₂ u z J m x ^ j := fun j => by
    induction j with
    | zero => simp [cubN, u₁]
    | succ j ih =>
      have e := (ra (m ^ j) m x).1
      rw [hf, C.face₂, _root_.one_mul] at e
      rw [cubN, Finset.prod_range_succ, _root_.one_mul (m ^ j), mul_comm (∏ _ ∈ _, _), ← _root_.mul_assoc, pow_succ m, e,
        pow_succ, ← ih, cubN, mul_right_comm]
  have b : ∀ j, val₂ u z J m (x ^ j) * cubN (cubV c z J) j 1 (x ≫ g) m = val₂ u z J m x ^ j := fun j => by
    induction j with
    | zero => simp [cubN, u₂]
    | succ j ih =>
      have e := (ra (x ^ j) x m).2
      rw [hf, C.face, _root_.one_mul, MonObj.pow_comp, C.s01, C.s12] at e
      rw [cubN, Finset.prod_range_succ, _root_.one_mul ((x ≫ g) ^ j), mul_comm (∏ _ ∈ _, _), ← _root_.mul_assoc, pow_succ x, e,
        pow_succ, ← ih, cubN, mul_right_comm]
  have a' := a k
  have b' := b k
  rw [hm, u₁, _root_.one_mul] at a'
  rw [hx, u₂, _root_.one_mul] at b'
  exact a'.trans b'.symm
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
