-- Prove2me | solution 1 for GlobalTheory.ThetaCoord.tval_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T04:48:31.523449+00:00
-- url     : https://prove2.me/submissions/32de8344-bfb9-4fa4-bad3-d0e1cbdb8f3f

import Mathlib
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_bd.hex_97.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenOfLocalOnBase
import Definitions.hex_af.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsCommVOfLe
import Definitions.hex_da.hex_24.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SymmetricLiftOddOrderExistsUnique
import Definitions.hex_a3.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ThetaGrpActsLinearly
import Definitions.hex_5a.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsIffCommIsOfAndLiftSubsingleton
import Definitions.hex_65.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SpanEqTopOfFunctionals
import Definitions.hex_7f.hex_70.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_ExistsGeneratorOfIsField
import Definitions.hex_38.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsThetaPtOverOfSubsingleton
import Theorems.hex_e9.hex_cb.Thm_GlobalTheory_ThetaCoord_scalar_eq
import Theorems.hex_eb.hex_2a.Thm_GlobalTheory_ThetaCoord_lift_translT
import Theorems.hex_0f.hex_9c.Thm_GlobalTheory_ThetaCoord_lift_fst_left
import Theorems.hex_bb.hex_c0.Thm_GlobalTheory_ThetaCoord_prod_tval
import Theorems.hex_7a.hex_0d.Thm_GlobalTheory_ThetaCoord_sym_tval
import Theorems.hex_71.hex_16.Thm_GlobalTheory_CommPairing_commIsOf_iff
import Theorems.hex_cd.hex_72.Thm_GlobalTheory_CommutatorPairing_commIsOf_iff
import Theorems.hex_fe.hex_83.Thm_GlobalTheory_CommutatorPairing_exists_ratio
import Theorems.hex_b5.hex_b0.Thm_GlobalTheory_CommutatorPairing_lift_translT
import Theorems.hex_61.hex_8b.Thm_GlobalTheory_GlobalLift_weilIs_iff_commIsOf
import Theorems.hex_64.hex_0e.Thm_GlobalTheory_SymLiftOdd_exists_ratio
import Theorems.hex_73.hex_2b.Thm_GlobalTheory_SymLiftOdd_lift_translT
import Theorems.hex_01.hex_26.Thm_GlobalTheory_ThetaAct_exists_mul
import Theorems.hex_c3.hex_99.Thm_GlobalTheory_ThetaAct_exists_ratio
import Theorems.hex_84.hex_61.Thm_GlobalTheory_WeilMul_exists_mul
import Theorems.hex_c8.hex_40.Thm_GlobalTheory_WeilMul_exists_ratio
import Theorems.hex_04.hex_91.Thm_GlobalTheory_WeilMul_lift_translT
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_e8.hex_0e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pt_eq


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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ThetaCoord
open CommPairing GlobalLift VVRank
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] {L : LB A.left} {T T' : Over S} {k : ℤ}
namespace GlobalTheory.ThetaCoord
theorem _root_.solution (hG : GlobalFnsSt) (hA : IsAbelianScheme A) (hL : L.IsLB) {q : ℕ} (hq : Odd q) {x y : T ⟶ A}
    (hy : y ^ q = 1) {θx θy θ : ThetaGrp A L k T} (Hx : SymLift A L k q x θx) (Hy : SymLift A L k q y θy)
    (H : SymLift A L k q (y * x) θ) {c : Γ(T.left, ⊤)ˣ} (hc : WeilIs A L k x y c) (π : T' ⟶ T)
    {z : T'.left} {J} (hJ : Good L z J) (p : T' ⟶ A) :
    tval θx (lift π p).left z J * tval θy (lift π ((π ≫ x) * p)).left z J =
      gm π.left z ⊤ c ^ ((q + 1) / 2) * tval θ (lift π p).left z J := by
  have := hA.comm
  obtain ⟨l, rfl⟩ := hq
  obtain rfl := Hx.pt_eq
  obtain rfl := Hy.pt_eq
  obtain ⟨θ', hp, hv⟩ := ThetaAct.exists_mul hL θx θy
  obtain ⟨d, hd⟩ := ThetaAct.exists_ratio hG hA hL θ θ' (H.pt_eq.trans hp.symm)
  have hd' : ∀ p : T' ⟶ A, tval θx (lift π p).left z J * tval θy (lift π ((π ≫ θx.pt) * p)).left z J =
      gm π.left z ⊤ d * tval θ (lift π p).left z J := fun p => by
    rw [← lift_translT, ← hv _ _ z J hJ]
    apply Units.ext
    rw [hd _ _ z J hJ, lift_fst_left, Units.val_mul, gs_unit _ _ ⊤ trivial]
  obtain ⟨ν, hν, -⟩ := H.sym
  have hc' := (commIsOf_iff hL _ _ _).1 ((weilIs_iff_commIsOf hG hA hL _ _ _).1 hc)
  rw [hd', show (2 * l + 1 + 1) / 2 = l + 1 by omega]
  refine congrArg (· * _) (scalar_eq (fun p : T' ⟶ A => tval θx (lift π p).left z J)
    (fun p => tval θy (lift π p).left z J) (fun p => tval θ (lift π p).left z J)
    (fun p => nval ν (lift π p).left z J) (π ≫ θx.pt) (π ≫ θy.pt) _ _ l
    (by rw [← MonObj.comp_pow, hy, MonObj.comp_one]) (prod_tval Hx π hJ) (prod_tval Hy π hJ)
    (fun m => by rw [← MonObj.comp_mul]; exact prod_tval H π hJ m)
    (sym_tval hG hA hL Hx hν π hJ) (sym_tval hG hA hL Hy hν π hJ)
    (fun m => by rw [← MonObj.comp_mul]; exact sym_tval hG hA hL H hν π hJ m) (fun m => ?_) hd')
  have := hc' _ (lift π m).left z J hJ
  rwa [lift_translT, lift_translT, lift_fst_left] at this
end GlobalTheory.ThetaCoord
