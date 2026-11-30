-- Prove2me | solution 1 for GlobalTheory.SymLiftMul.pow_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:54:26.919056+00:00
-- url     : https://prove2.me/submissions/f8e426d7-e5ac-4a6a-b0c0-139fea5c8145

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
import Theorems.hex_b5.hex_b0.Thm_GlobalTheory_CommutatorPairing_lift_translT
import Theorems.hex_c8.hex_c1.Thm_GlobalTheory_GlobalLift_val_powGen
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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
private theorem comp_pow_cusp_form_evaluations {X Y : Over S} (f : X ⟶ Y) (x : Y ⟶ A) (m : ℕ) : f ≫ x ^ m = (f ≫ x) ^ m := by
  induction m with
  | zero => rw [pow_zero, pow_zero, MonObj.comp_one]
  | succ m ih => rw [pow_succ, pow_succ, MonObj.comp_mul, ih]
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
theorem _root_.solution {θ : ThetaGrp A L k T} {n : ℕ} (h : LB.Gen.Corr L _ _ _ _ (powGen A L k θ n) (LB.oneGen L))
    (σ : T' ⟶ T) {z : T'.left} {J} (hJ : Good L z J) (y : T' ⟶ A) :
    ∏ j ∈ Finset.range n, tval θ (lift σ ((σ ≫ θ.pt) ^ j * y)).left z J = 1 := by
  have h1 := val_corr hJ h (lift σ y).left
  rw [val_powGen θ n _ hJ, val_one] at h1
  refine Eq.trans ?_ h1
  rw [Finset.prod_range]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [lift_translT, comp_pow_cusp_form_evaluations]
end GlobalTheory.SymLiftMul
