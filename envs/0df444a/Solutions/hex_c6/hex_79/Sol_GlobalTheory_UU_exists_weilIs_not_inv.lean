-- Prove2me | solution 1 for GlobalTheory.UU.exists_weilIs_not_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:32:33.825934+00:00
-- url     : https://prove2.me/submissions/b3e8a86c-3fd9-497e-853b-83016e4a6902

import Mathlib
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_56.hex_44.Def_Development_AbelianVarietyTheory_Statements_LocalTrivialization_MulSelfEqOneOfWeilIsInv
import Theorems.hex_2a.hex_2d.Thm_GlobalTheory_UU_mul_self_eq_one_of_weilIs_inv
import Theorems.hex_66.hex_da.Thm_GlobalTheory_UU_CubWeil_unique
import Theorems.hex_d5.hex_06.Thm_GlobalTheory_UU_cubWeil_iff_weilIs
import Theorems.hex_d1.hex_c1.Thm_GlobalTheory_UU_existsUnique_cubWeil


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.UU
variable {S : Scheme.{0}} {B : Over S} [GrpObj B] [IsCommMonObj B] {T : Over S}
namespace GlobalTheory.UU
theorem _root_.solution (hG : GlobalFnsSt) (hW : WeilSt) (hN : WeilNondegSt) {K : Type} [Field K] [IsAlgClosed K]
    (P : PolAV (Spec (CommRingCat.of K))) (rig : LB.Gen (P.L.pull (eSec P.A))) (hr : rig.IsGen)
    (c : CubicalStr P.A ⟨P.L, rig, P.isLB, hr⟩) {N : ℕ} (ho : Odd N) (hK : (N : K) ≠ 0) {x : baseOver _ ⟶ P.A}
    (hx : x ^ N = 1) (h₁ : x ≠ 1) :
    ∃ y ζ, CubWeil c N x y ζ ∧ ζ ≠ 1 ∧ WeilIs P.A P.L N x y ζ ∧ ¬ WeilIs P.A P.L N x y ζ⁻¹ := by
  have := mt (hN K P N hK x hx) h₁
  push Not at this
  obtain ⟨y, hy, hxy⟩ := this
  obtain ⟨ζ, hζ, -⟩ := existsUnique_cubWeil c hx hy
  have w : WeilIs P.A P.L N x y ζ := (cubWeil_iff_weilIs hG P.isAb hx hy ζ).1 hζ
  have n : ζ ≠ 1 := fun e => hxy (e ▸ w)
  refine ⟨y, ζ, hζ, n, w, fun h' => n ?_⟩
  have s := mul_self_eq_one_of_weilIs_inv hG P.isAb hζ h'
  obtain ⟨hex, hmul, -, -⟩ := hW _ P N (baseOver _)
  obtain ⟨k, rfl⟩ := ho
  have pw : ∀ j : ℕ, WeilIs P.A P.L (2 * k + 1 : ℕ) (x ^ (j + 1)) y (ζ ^ (j + 1)) := fun j => by
    induction j with
    | zero => rw [zero_add, pow_one, pow_one]; exact w
    | succ j ih => rw [pow_succ x, pow_succ ζ]; exact hmul _ _ _ _ _ ih w
  have a := pw (2 * k + 1)
  rw [pow_succ x, hx, _root_.one_mul] at a
  have b := (hex x y hx hy).unique a w
  rwa [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, pow_mul, sq, s, one_pow, eq_comm] at b
end GlobalTheory.UU
