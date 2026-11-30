-- Prove2me | solution 1 for P2M_GlobalTheory_SymLiftMul_sym_val__e49454703f67
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T18:20:39.549891+00:00
-- url     : https://prove2.me/submissions/5cdb2428-bf1c-46c3-8d12-52b2e68e9e0d

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_ba.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThGerm
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_22.hex_29.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IsLocallyNoetherian
import Definitions.hex_a3.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ThetaGrpActsLinearly
import Definitions.hex_5a.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsIffCommIsOfAndLiftSubsingleton
import Definitions.hex_75.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_UniversalSymLiftMulOdd
import Theorems.hex_0e.hex_cf.Thm_GlobalTheory_SymLiftMul_lift_translT
import Theorems.hex_5c.hex_51.Thm_GlobalTheory_SymLiftMul_lift_negT
import Theorems.hex_59.hex_fb.Thm_GlobalTheory_CommPairing_surj_fst
import Theorems.hex_ad.hex_b3.Thm_GlobalTheory_CommPairing_translT_fst
import Theorems.hex_df.hex_af.Thm_GlobalTheory_CommPairing_val_div_eq
import Theorems.hex_b5.hex_b0.Thm_GlobalTheory_CommutatorPairing_lift_translT
import Theorems.hex_3c.hex_de.Thm_GlobalTheory_CommutatorPairing_surj_fst
import Theorems.hex_36.hex_d7.Thm_GlobalTheory_GlobalLift_val_symGen
import Theorems.hex_8d.hex_2c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_surj_fst
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.SymLiftMul
section Alg
variable {G U : Type} [CommGroup G] [CommGroup U] {a b : G} {fa fb fc ν : G → U} {ρ ε : U}
end Alg
open GlobalTheory.CommPairing GlobalTheory.ThetaAct GlobalTheory.GlobalLift
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] {L : LB A.left} {k : ℤ} {T T' : Over S}
private theorem exp_le_qw_div_le_exp_of_far_letters {U : Type} [CommGroup U] (t1 t2 a a' b b' : U) (hv : t1 * b * (t2 * b'⁻¹) = 1)
    (hd : a * b⁻¹ = a' * b'⁻¹) : t1 * a * (t2 * a'⁻¹) = 1 := by
  calc t1 * a * (t2 * a'⁻¹) = t1 * a * (t2 * a'⁻¹) * (b * b⁻¹) * (b'⁻¹ * b') := by
        rw [_root_.mul_inv_cancel, _root_.inv_mul_cancel, _root_.mul_one, _root_.mul_one]
    _ = t1 * b * (t2 * b'⁻¹) * (a * b⁻¹) * (b' * a'⁻¹) := by ac_rfl
    _ = t1 * b * (t2 * b'⁻¹) * (a * b⁻¹) * (a' * b'⁻¹)⁻¹ := by rw [_root_.mul_inv_rev, inv_inv]
    _ = 1 := by rw [hv, _root_.one_mul, hd, _root_.mul_inv_cancel]
private theorem comp_inv_cusp_form_evaluations {X Y : Over S} (f : X ⟶ Y) (x : Y ⟶ A) : f ≫ x⁻¹ = (f ≫ x)⁻¹ := by
  show f ≫ (x ≫ GrpObj.inv) = (f ≫ x) ≫ GrpObj.inv
  rw [Category.assoc]
end GlobalTheory.SymLiftMul
namespace GlobalTheory
end GlobalTheory
end
end

set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.SymLiftMul
open GlobalTheory.CommPairing GlobalTheory.ThetaAct GlobalTheory.GlobalLift
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] {L : LB A.left} {k : ℤ} {T T' : Over S}
namespace GlobalTheory.SymLiftMul
theorem _root_.solution (hG : GlobalFnsSt) (hA : IsAbelianScheme A) (hL : L.IsLB) {θ : ThetaGrp A L k T} {n : ℕ} {x : T ⟶ A}
    (h : SymLift A L k n x θ) {ν : LB.Gen (negLB A L k T)} (hν : ν.IsGen) (σ : T' ⟶ T) {z : T'.left} {J}
    (hJ : Good L z J) (y : T' ⟶ A) :
    tval θ (lift σ ((σ ≫ x)⁻¹ * y)).left z J * nval ν (lift σ y).left z J *
      (tval θ (lift σ y⁻¹).left z J * (nval ν (lift σ ((σ ≫ x)⁻¹ * y)).left z J)⁻¹) = 1 := by
  obtain ⟨hpt, -, nu, hnu, hsym⟩ := h
  have hv := val_corr hJ hsym (lift σ y).left
  rw [val_symGen θ nu _ hJ, val_one] at hv
  have hd : nval ν (lift σ y).left z J * (nval nu (lift σ y).left z J)⁻¹ =
      nval ν ((lift σ y).left ≫ (translT A θ.pt⁻¹).left) z J *
        (nval nu ((lift σ y).left ≫ (translT A θ.pt⁻¹).left) z J)⁻¹ :=
    GlobalTheory.CommPairing.val_div_eq hL (fst T A).left (GlobalTheory.CommPairing.surj_fst hG hA T) hν hnu _ _
      (by rw [Category.assoc, GlobalTheory.CommPairing.translT_fst]) z J hJ
  rw [lift_translT, lift_negT, comp_inv_cusp_form_evaluations, hpt] at hv
  rw [lift_translT, comp_inv_cusp_form_evaluations, hpt] at hd
  exact exp_le_qw_div_le_exp_of_far_letters _ _ _ _ _ _ hv hd
end GlobalTheory.SymLiftMul
