-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.one_le_const_mul_height_mul_vecHeight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:02:37.553471+00:00
-- url     : https://prove2.me/submissions/211193c7-345e-4099-93c1-7c42e96ddfc1

import Mathlib
import Definitions.hex_09.hex_a1.Def_GroundTheory_AutomorphicForms_Reduction
import Definitions.hex_ee.hex_a2.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_Height
import Definitions.hex_f5.hex_e4.Def_GroundTheory_AutomorphicForms_GL2Classical_Cuspidal
import Definitions.hex_0d.hex_68.Def_GroundTheory_AutomorphicForms_GL2Classical_KFinite
import Definitions.hex_ef.hex_41.Def_GroundTheory_AutomorphicForms_GL2Classical_GrowthReduction
import Theorems.hex_bd.hex_84.Thm_GroundTheory_Automorphic_GL2Classical_height_eq_prod_locHeight
import Theorems.hex_99.hex_8c.Thm_GroundTheory_Automorphic_AutomorphicForm_finite_mulSupport_locHeight_finAt
import Theorems.hex_13.hex_1f.Thm_GroundTheory_Automorphic_AutomorphicForm_height_inv
import Theorems.hex_a5.hex_75.Thm_GroundTheory_Automorphic_AutomorphicForm_locHeight_pos
import Theorems.hex_1f.hex_f1.Thm_GroundTheory_Automorphic_AutomorphicForm_norm_apply_le_locHeight
import Theorems.hex_99.hex_97.Thm_GroundTheory_Automorphic_Reduction_adelicNorm_le_of_local
import Theorems.hex_ac.hex_c4.Thm_GroundTheory_Automorphic_Reduction_euclidNorm_vecMul_le
import Theorems.hex_17.hex_c4.Thm_GroundTheory_Automorphic_Reduction_finComp_vecMul_GL
import Theorems.hex_4a.hex_ce.Thm_GroundTheory_Automorphic_Reduction_hasFiniteContent_height
import Theorems.hex_ef.hex_dc.Thm_GroundTheory_Automorphic_Reduction_hasFiniteContent_ratVec
import Theorems.hex_a6.hex_a5.Thm_GroundTheory_Automorphic_Reduction_infComp_vecMul_GL
import Theorems.hex_d5.hex_52.Thm_GroundTheory_Automorphic_Reduction_norm_vecMul_le_of_norm_le
import Theorems.hex_6a.hex_73.Thm_GroundTheory_Automorphic_Reduction_one_le_adelicNorm_ratVec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Set Filter Topology CongruenceSubgroup
open UpperHalfPlane hiding I I_re I_im
open scoped NumberField.AdeleRing MatrixGroups ModularForm Manifold
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm Reduction GroundTheory.Global GroundTheory.Global.IdeleGroup
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.GL2Classical
theorem _root_.solution (g : AdelicGLn.AdelicGL K n) {x : Fin n → K}
    (hx : x ≠ 0) :
    1 ≤ (∏ w : InfinitePlace K, (√(n : ℝ) * n) ^ w.mult) * AutomorphicForm.height g *
      Reduction.height g x := by
  set y' := ratVec x ᵥ* (g : Matrix (Fin n) (Fin n) 𝔸[K]) with hy'
  have hy : ratVec x = y' ᵥ* ((g⁻¹ : AdelicGLn.AdelicGL K n) : Matrix (Fin n) (Fin n) 𝔸[K]) := by
    rw [hy', vecMul_vecMul, ← Units.val_mul, mul_inv_cancel, Units.val_one, vecMul_one]
  have hfc : HasFiniteContent y' := hasFiniteContent_height g hx
  have hinfb : ∀ w, euclidNorm (infComp w (ratVec x)) ≤ √(n : ℝ) * (n * locHeight (infAt w g⁻¹)) *
      euclidNorm (infComp w y') := fun w => by
    conv_lhs => rw [hy, infComp_vecMul_GL]
    exact euclidNorm_vecMul_le (locHeight_pos _).le (fun i j => norm_apply_le_locHeight _ i j) _
  have hfinb : ∀ v, ‖finComp v (ratVec x)‖ ≤ locHeight (finAt v g⁻¹) * ‖finComp v y'‖ := fun v => by
    conv_lhs => rw [hy, finComp_vecMul_GL]
    exact norm_vecMul_le_of_norm_le v (locHeight_pos _).le
      (fun i j => norm_apply_le_locHeight _ i j) _
  have hb1 : ∀ v, v ∉ (finite_mulSupport_locHeight_finAt g⁻¹).toFinset →
      locHeight (finAt v g⁻¹) = 1 := fun v hv => by
    by_contra h
    exact hv ((finite_mulSupport_locHeight_finAt g⁻¹).mem_toFinset.2 h)
  have key := adelicNorm_le_of_local (hasFiniteContent_ratVec hx) hfc
    (fun w => √(n : ℝ) * (n * locHeight (infAt w g⁻¹))) (fun v => locHeight (finAt v g⁻¹))
    (finite_mulSupport_locHeight_finAt g⁻¹).toFinset hinfb hb1 hfinb
  have hinf : ∏ w : InfinitePlace K, (√(n : ℝ) * (n * locHeight (infAt w g⁻¹))) ^ w.mult =
      (∏ w : InfinitePlace K, (√(n : ℝ) * n) ^ w.mult) *
        ∏ w : InfinitePlace K, locHeight (infAt w g⁻¹) ^ w.mult := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [← mul_pow, mul_assoc]
  rw [hinf, ← finprod_eq_prod _ (finite_mulSupport_locHeight_finAt g⁻¹)] at key
  have hH : Reduction.height g x = adelicNorm y' := rfl
  rw [← height_inv g, height_eq_prod_locHeight g⁻¹, hH]
  calc (1 : ℝ) ≤ adelicNorm (ratVec x) := one_le_adelicNorm_ratVec hx
    _ ≤ _ := key
    _ = _ := by ring
end GroundTheory.Automorphic.GL2Classical
