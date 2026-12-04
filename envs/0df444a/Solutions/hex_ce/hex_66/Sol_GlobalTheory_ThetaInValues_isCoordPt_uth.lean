-- Prove2me | solution 1 for GlobalTheory.ThetaInValues.isCoordPt_uth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:59:53.918986+00:00
-- url     : https://prove2.me/submissions/6fd76f37-028f-40b9-930c-999ec57af369

import Mathlib
import Definitions.hex_fb.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CharZeroOfIsPrimitiveRoot
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_1d.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaPtEqUnitMulTh
import Definitions.hex_13.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_MulqLawsStatement
import Definitions.hex_38.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsThetaPtOverOfSubsingleton
import Definitions.hex_51.hex_10.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsEquivOfIsPushout
import Definitions.hex_d8.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPowerSectionOfChartFunctions
import Theorems.hex_cf.hex_b5.Thm_GlobalTheory_ThetaInValues_gs_fnOf
import Theorems.hex_74.hex_71.Thm_GlobalTheory_ThetaInValues_exists_gen_of_value
import Theorems.hex_02.hex_3d.Thm_GlobalTheory_ThetaInValues_sU_val
import Theorems.hex_2a.hex_f1.Thm_GlobalTheory_ThetaInValues_good
import Theorems.hex_81.hex_1b.Thm_GlobalTheory_ThetaInValues_exists_symLift
import Theorems.hex_fd.hex_c0.Thm_GlobalTheory_ThetaInValues_exists_th
import Theorems.hex_fa.hex_b3.Thm_GlobalTheory_ThetaInValues_exists_alpha
import Theorems.hex_04.hex_0c.Thm_GlobalTheory_ThetaInValues_isUnit_natCast
import Theorems.hex_d5.hex_a4.Thm_GlobalTheory_AmpleLocal_Sc_pow
import Theorems.hex_de.hex_32.Thm_GlobalTheory_Ex_Roots_pow
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_ca.hex_b9.Thm_GlobalTheory_HasQExpansion_pow
import Theorems.hex_32.hex_27.Thm_GlobalTheory_IsGenerated_pow
import Theorems.hex_61.hex_0a.Thm_GlobalTheory_SymLiftOdd_exists_symLift
import Theorems.hex_11.hex_ca.Thm_GlobalTheory_ThetaCompare_Reg_congr
import Theorems.hex_d9.hex_f5.Thm_GlobalTheory_ThetaCompare_Reg_pow
import Theorems.hex_f1.hex_0b.Thm_GlobalTheory_ThetaCompare_pt_mulT
import Theorems.hex_f1.hex_d8.Thm_GlobalTheory_ThetaCompare_pt_translT
import Theorems.hex_a3.hex_f2.Thm_GlobalTheory_ThetaCompare_sval_twist
import Theorems.hex_68.hex_95.Thm_GlobalTheory_ThetaCompare_sval_valueAt
import Theorems.hex_e5.hex_04.Thm_GlobalTheory_ThetaPtExist_exists_isTwistPull
import Theorems.hex_06.hex_83.Thm_GlobalTheory_ThetaPtExist_exists_isValueAt
import Theorems.hex_b2.hex_a4.Thm_GlobalTheory_VVRank_exists_isTwistPull
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_e8.hex_0e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pt_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
noncomputable section
open GlobalTheory GlobalTheory.ThetaInValues
open ThetaCompare
open ThetaCompare CommPairing
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {F : Type} [Field F] [Algebra (FractionRing R) F]
  {N : NumD F} (ν : NumOf D F N) (y : (TF (R := R) F).left)
namespace GlobalTheory.ThetaInValues
theorem _root_.solution (hG : GlobalFnsSt) {m : ℕ} (hm : Odd m) (hF : (m : F) ≠ 0) {Ix : Type} {b : Ix → N.A}
    (hb : ∀ i, b i ^ m ^ 2 = 1) (x : N.A) :
    IsCoordPt D.P m (T := TF (R := R) F) (fun i => ν.eA (b i)) (ν.eA x) fun i => fnOf (N.uth m (b i) x) := by
  obtain ⟨y⟩ : Nonempty (TF (R := R) F).left := inferInstanceAs (Nonempty (PrimeSpectrum F))
  have : Subsingleton (TF (R := R) F).left := inferInstanceAs (Subsingleton (PrimeSpectrum F))
  have hJ := good ν y
  have hL := D.P.isLB
  obtain ⟨th, ρ, hth, vth⟩ := exists_th ν y
  obtain ⟨α, hα, vα⟩ := exists_alpha ν y m
  obtain ⟨τ, hτ, vτ⟩ : ∃ τ : LB.Gen (LB.LinComb D.P.L (Y := (TF (R := R) F).left) (K := Fin 1)
      (fun _ => (ν.eA x).left) (fun _ => (m : ℤ) ^ 2)), τ.IsGen ∧ val τ (𝟙 _) y ν.J = sU y ρ :=
    exists_gen_of_value hL (fun _ : Fin 1 => (ν.eA x).left) (fun _ => (m : ℤ) ^ 2) hJ ρ
  obtain ⟨s₁, hs₁⟩ := ThetaPtExist.exists_isTwistPull hL (mulT D.P.A _ m) (snd _ D.P.A ^ m) (lift_snd _ _)
    ((m : ℤ) ^ 2) 1 α hα th
  choose U hU vU using fun i => exists_symLift ν y hG hm.pow (κ := (m : ℤ) ^ 2) (Nat.cast_pow m 2).symm (hb i)
  choose s₂ hs₂ using fun i => ThetaPtExist.exists_isTwistPull hL (translT D.P.A (U i).pt) (translPt D.P.A (U i).pt)
    (lift_snd _ _) ((m : ℤ) ^ 2) ((m : ℤ) ^ 2) (U i).φ (U i).isGen s₁
  refine ⟨hm, isUnit_natCast hF, th, s₁, α, τ, U, s₂, hth, hα, hτ, hs₁, hU, hs₂, fun i => ?_⟩
  obtain ⟨v, hv⟩ := ThetaPtExist.exists_isValueAt hL (s₂ i) (ν.eA x) τ hτ
  have b₁ := sval_valueAt hv hJ
  have b₂ := (sval_twist (hs₂ i) (ptSecT D.P.A (ν.eA x)).left hJ).trans (congrArg (fun q => Units.val q * _) (vU i x))
  have b₃ := (sval_twist hs₁ (ptSecT D.P.A (ν.eA (x * b i))).left hJ).trans
    (congrArg (fun q => Units.val q * _) (vα (x * b i)))
  rw [pt_mulT, ← map_pow, vth] at b₃
  rw [pt_translT, (hU i).pt_eq, ← map_mul ν.eA, mul_comm (b i), b₃, b₁, vτ] at b₂
  obtain rfl : v = fnOf (N.uth m (b i) x) := fn_ext fun z _ => by
    obtain rfl := Subsingleton.elim y z
    refine Eq.trans ?_ (show sR y _ = _ from (gs_fnOf y _).symm)
    refine (Units.mul_left_inj (sU y ρ)).1 (b₂.trans ?_)
    rw [sU_val, sU_val, sU_val, ← map_mul, ← map_mul, ← map_mul, NumB.uth, NumB.uV, NumB.mth, N.cub.face, div_one]
    congr 1
    ring
  exact hv
end GlobalTheory.ThetaInValues
