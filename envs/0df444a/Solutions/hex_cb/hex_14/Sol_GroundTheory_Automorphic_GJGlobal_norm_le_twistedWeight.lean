-- Prove2me | solution 1 for GroundTheory.Automorphic.GJGlobal.norm_le_twistedWeight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T09:32:12.411887+00:00
-- url     : https://prove2.me/submissions/46f455f4-79ba-49d8-883c-9afc2979dbf1

import Mathlib
import Definitions.hex_f7.hex_a7.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalDefs
import Definitions.hex_80.hex_b2.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaFinite
import Definitions.hex_d1.hex_25.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsDecay
import Definitions.hex_b8.hex_e6.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalLattice
import Theorems.hex_da.hex_08.Thm_GroundTheory_Automorphic_GJGlobal_infNorm_nonneg
import Theorems.hex_7e.hex_80.Thm_GroundTheory_Automorphic_GJGlobal_infNorm_smul
import Theorems.hex_05.hex_f8.Thm_GroundTheory_Automorphic_GJGlobal_centralScale_pos
import Theorems.hex_91.hex_59.Thm_GroundTheory_Automorphic_GJGlobal_exists_centralSection_mul_eq
import Theorems.hex_28.hex_ca.Thm_GroundTheory_Automorphic_GJGlobal_isInBox_smul_iff
import Theorems.hex_a9.hex_f3.Thm_GroundTheory_Automorphic_GJGlobal_inv_one_add_mul_pow_le
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Topology Filter Set
open scoped NumberField.AdeleRing Classical nonZeroDivisors
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJGlobal
open GroundTheory.Global GJMatrix
variable {K : Type*} [Field K] [NumberField K]
variable {n : ℕ}
variable {n : ℕ}
namespace GroundTheory.Automorphic.GJGlobal
theorem _root_.solution {Φ : Matrix (Fin n) (Fin n) 𝔸[K] → ℂ} {C : ℝ} (hC : 0 ≤ C)
    {I : (FractionalIdeal (𝓞 K)⁰ K)ˣ} {M : ℕ}
    (hmaj : ∀ X, ‖Φ X‖ ≤ C * ((1 + infNorm X) ^ M)⁻¹ * (if IsInBox I X then 1 else 0))
    (t : {r : ℝ // 0 < r}) (x y : AdelicGLn.AdelicGL K n) (ξ : Matrix (Fin n) (Fin n) K) :
    ‖Φ (((Reduction.centralSection K n t * x⁻¹ : AdelicGLn.AdelicGL K n) :
        Matrix (Fin n) (Fin n) 𝔸[K]) * ratMat ξ * (y : Matrix (Fin n) (Fin n) 𝔸[K]))‖ ≤
      C * (max 1 (centralScale (K := K) n t)⁻¹) ^ M * twistedWeight I M x y ξ := by
  obtain ⟨a, ha1, ha2, hmul⟩ := exists_centralSection_mul_eq (K := K) (n := n) t
  set W := ((x⁻¹ : AdelicGLn.AdelicGL K n) : Matrix (Fin n) (Fin n) 𝔸[K]) * ratMat ξ *
    (y : Matrix (Fin n) (Fin n) 𝔸[K]) with hW
  have heq : ((Reduction.centralSection K n t * x⁻¹ : AdelicGLn.AdelicGL K n) :
      Matrix (Fin n) (Fin n) 𝔸[K]) * ratMat ξ * (y : Matrix (Fin n) (Fin n) 𝔸[K]) = a • W := by
    rw [Units.val_mul, hW, ← hmul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
  rw [heq]
  refine (hmaj _).trans ?_
  rw [infNorm_smul ha1, isInBox_smul_iff ha2]
  unfold twistedWeight
  rw [← hW]
  have hb : (0 : ℝ) ≤ if IsInBox I W then 1 else 0 := by split_ifs <;> norm_num
  calc C * ((1 + centralScale n t * infNorm W) ^ M)⁻¹ * (if IsInBox I W then 1 else 0)
      ≤ C * ((max 1 (centralScale (K := K) n t)⁻¹) ^ M * ((1 + infNorm W) ^ M)⁻¹) *
          (if IsInBox I W then 1 else 0) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (inv_one_add_mul_pow_le
          (centralScale_pos n t) (infNorm_nonneg W) M) hC) hb
    _ = _ := by ring
end GroundTheory.Automorphic.GJGlobal
