-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Loc.PK.fix_lv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T18:51:37.919178+00:00
-- url     : https://prove2.me/submissions/83a9ce3d-98dd-4ed9-825d-52a8215c99f6

import Definitions.hex_3f.hex_8d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_FixedPointCriteria_Cond
import Definitions.hex_03.hex_b3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_IsFixPOrderPowIffLeAndAssocPow
import Definitions.hex_1b.hex_66.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsUnitSmulOrderOfMemGs
import Definitions.hex_cd.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_OrderLevelInjectiveOfSmulEq
import Definitions.hex_62.hex_a2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_NcardUnitTranslatesOrderEqRelIndex
import Definitions.hex_cb.hex_4e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_FixedPointCriteria_FixMlIff
import Theorems.hex_9a.hex_ca.Thm_UpperTheory_V_Z_Sym_Loc_PK_fix_ml_iff
import Theorems.hex_3c.hex_30.Thm_UpperTheory_V_Z_Sym_Loc_PK_nU_Gu
import Theorems.hex_b6.hex_19.Thm_UpperTheory_V_Z_Sym_Loc_PS_nU_sc
import Theorems.hex_71.hex_bf.Thm_UpperTheory_isFixP_order_pow_iff_le_and_assoc_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc UpperTheory.V.Z.Sym.Loc.PK
open QuadraticAlgebra UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] {τ : K}
variable [IsDomain O] [IsDiscreteValuationRing O] {Δ : K}
namespace UpperTheory.V.Z.Sym.Loc.PK
theorem _root_.solution (L : IsLoc O Δ) (hτ : τ ^ 2 - 4 ≠ 0) {π : O} {n : ℕ} {e : Oˣ} {h : O} {x : Etau K τ}
    (C : Cond π n e h x) (t : K) (r : Kˣ) {u : (Etau K τ)ˣ} (hu : u ∈ Gu O τ) (m : ℕ) :
    IsFixP O τ t (PS.ml (PS.sc τ r * u) (Ord O (yy π m x))) ↔
      m ≤ n ∧ ∃ w : Oˣ, t * (r : K) ^ 2 * algebraMap O K (π ^ m) = algebraMap O K w * algebraMap O K (π ^ n) := by
  obtain ⟨v, hv⟩ := nU_Gu L hu
  have hvi : algebraMap O K v * algebraMap O K (v⁻¹ : Oˣ) = 1 := by rw [← map_mul, Units.mul_inv, map_one]
  have e1 : ((PS.nU (PS.sc τ r * u) : Kˣ) : K) = (r : K) ^ 2 * algebraMap O K v := by
    rw [map_mul, PS.nU_sc, Units.val_mul, hv, Units.val_pow_eq_pow_val]
  rw [fix_ml_iff, UpperTheory.isFixP_order_pow_iff_le_and_assoc_pow O K Δ τ L hτ π n e h x C, e1]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨w, hw⟩
    refine ⟨w * v⁻¹, ?_⟩
    rw [Units.val_mul, map_mul]
    linear_combination (algebraMap O K (v⁻¹ : Oˣ)) * hw - (t * (r : K) ^ 2 * algebraMap O K (π ^ m)) * hvi
  · rintro ⟨w, hw⟩
    refine ⟨w * v, ?_⟩
    rw [Units.val_mul, map_mul]
    linear_combination (algebraMap O K v) * hw
end UpperTheory.V.Z.Sym.Loc.PK
