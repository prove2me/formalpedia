-- Prove2me | solution 1 for GlobalTheory.UU.KerPair.cubWeil_of_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T05:36:14.579072+00:00
-- url     : https://prove2.me/submissions/f0e930af-5013-48c9-90f3-7e3d3e5cf8cd

import Mathlib
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_7f.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsUniqueTorusCompat
import Definitions.hex_4c.hex_44.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_WeilIsGrpPullbackIff
import Definitions.hex_36.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CubWeilOfGen
import Theorems.hex_cb.hex_da.Thm_GlobalTheory_UU_KerPair_val_mul_pt
import Theorems.hex_35.hex_43.Thm_GlobalTheory_UU_KerPair_val_pow_pt
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_0f.hex_3c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isCub_cubV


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
open GlobalTheory.UU
noncomputable section
open GlobalTheory GlobalTheory.UU GlobalTheory.UU.KerPair
variable {S : Scheme.{0}} {B : Over S} [GrpObj B] [IsCommMonObj B] {L : RigLB B} (c : CubicalStr B L)
  {T : Over S} {x : T ⟶ B}
namespace GlobalTheory.UU.KerPair
theorem _root_.solution : (GlobalFnsSt → ∀ (S : Scheme.{0}) (B : Over S) [GrpObj B] [IsCommMonObj B], IsAbelianScheme B → ∀ (L : RigLB B) (c : CubicalStr B L) (N : ℕ) (T : Over S) (x y : T ⟶ B), x ^ N = 1 → y ^ N = 1 → (∃ u : LB.Gen (translDiff B L.L x), u.IsGen) → CubWeil c N x y 1) := by
  intro hG S B _ _ hB L c N T x y hx hy ⟨u, hu⟩
  refine ⟨hx, hy, fun z J hJ => ?_⟩
  have C := isCub_cubV c hJ
  obtain ⟨U, hU⟩ : ∃ U : (T ⟶ B) → (T.left.presheaf.stalk z)ˣ,
      ∀ b, U b = val (L := L.L) (φ := trφ x) (ε := ![1, -1]) u (lift (𝟙 T) b).left z J := ⟨_, fun _ => rfl⟩
  have m : ∀ a b, U (a * b) * U 1 = cubV c z J x a b * U a * U b := fun a b => by
    simp only [hU]; exact val_mul_pt c hG hB u hu a b z J hJ
  have k : cubN (cubV c z J) N 1 x y * U y ^ N = U 1 ^ N := by
    simp only [hU]; exact val_pow_pt c hG hB u hu hx y z J hJ
  have b : ∀ n : ℕ, U (y ^ n) * U 1 ^ n = U 1 * (cubN (cubV c z J) n 1 y x * U y ^ n) := fun n => by
    induction n with
    | zero => simp [cubN]
    | succ n ih =>
      have e := m (y ^ n) y
      rw [C.s01, C.s12] at e
      simp only [cubN, Finset.prod_range_succ, _root_.one_mul] at ih ⊢
      rw [pow_succ, pow_succ, pow_succ]
      apply Additive.ofMul.injective
      have e' := congrArg Additive.ofMul e
      have ih' := congrArg Additive.ofMul ih
      simp only [ofMul_mul] at e' ih' ⊢
      linear_combination (norm := abel) e' + ih'
  have b' := b N
  rw [hy] at b'
  rw [map_one, _root_.one_mul]
  exact mul_right_cancel (k.trans (mul_left_cancel b'))
end GlobalTheory.UU.KerPair
