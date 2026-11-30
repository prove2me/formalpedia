-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.ideleModule_det_le_height_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:05:54.52215+00:00
-- url     : https://prove2.me/submissions/3c7d1f79-ae3b-431b-bec8-a2a8c4977af6

import Mathlib
import Definitions.hex_09.hex_a1.Def_GroundTheory_AutomorphicForms_Reduction
import Definitions.hex_ee.hex_a2.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_Height
import Definitions.hex_f5.hex_e4.Def_GroundTheory_AutomorphicForms_GL2Classical_Cuspidal
import Definitions.hex_0d.hex_68.Def_GroundTheory_AutomorphicForms_GL2Classical_KFinite
import Definitions.hex_ef.hex_41.Def_GroundTheory_AutomorphicForms_GL2Classical_GrowthReduction
import Theorems.hex_23.hex_b2.Thm_GroundTheory_Automorphic_GL2Classical_norm_det_fin_two_le
import Theorems.hex_1d.hex_24.Thm_GroundTheory_Automorphic_GL2Classical_norm_det_fin_two_le_of_ultrametric
import Theorems.hex_19.hex_0a.Thm_GroundTheory_Automorphic_GL2Classical_det_infAt_eq
import Theorems.hex_f8.hex_11.Thm_GroundTheory_Automorphic_GL2Classical_det_finAt_eq
import Theorems.hex_99.hex_8c.Thm_GroundTheory_Automorphic_AutomorphicForm_finite_mulSupport_locHeight_finAt
import Theorems.hex_1f.hex_f1.Thm_GroundTheory_Automorphic_AutomorphicForm_norm_apply_le_locHeight
import Theorems.hex_63.hex_c9.Thm_GroundTheory_Automorphic_Reduction_finprod_le_finprod_of_nonneg
import Theorems.hex_43.hex_6d.Thm_GroundTheory_Global_IdeleGroup_ideleModule_eq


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
theorem _root_.solution (g : AdelicGLn.AdelicGL K 2) :
    (ideleModule K (AdelicGLn.det K 2 g) : ℝ) ≤
      (∏ w : InfinitePlace K, (2 : ℝ) ^ w.mult) * AutomorphicForm.height g ^ 2 := by
  rw [ideleModule_eq]
  have hinf : ∏ w : InfinitePlace K, ‖((AdelicGLn.det K 2 g : IdeleGroup K) : 𝔸[K]).1 w‖ ^ w.mult ≤
      (∏ w : InfinitePlace K, (2 : ℝ) ^ w.mult) *
        (∏ w : InfinitePlace K, locHeight (infAt w g) ^ w.mult) ^ 2 := by
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod (fun w _ => pow_nonneg (norm_nonneg _) _) fun w _ => ?_
    rw [det_infAt_eq]
    calc ‖(infAt w g : Matrix (Fin 2) (Fin 2) w.Completion).det‖ ^ w.mult
        ≤ (2 * locHeight (infAt w g) ^ 2) ^ w.mult :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_det_fin_two_le _
            fun i j => norm_apply_le_locHeight (infAt w g) i j) _
      _ = 2 ^ w.mult * (locHeight (infAt w g) ^ w.mult) ^ 2 := by ring
  have hf1 : (Function.mulSupport fun v : HeightOneSpectrum (𝓞 K) =>
      ‖((AdelicGLn.det K 2 g : IdeleGroup K) : 𝔸[K]).2 v‖).Finite :=
    GroundTheory.Global.IdeleGroup.finite_mulSupport_norm _
  have hf2 := finite_mulSupport_locHeight_finAt g
  have hfin : ∏ᶠ v : HeightOneSpectrum (𝓞 K), ‖((AdelicGLn.det K 2 g : IdeleGroup K) : 𝔸[K]).2 v‖ ≤
      (∏ᶠ v : HeightOneSpectrum (𝓞 K), locHeight (finAt v g)) ^ 2 := by
    rw [finprod_pow hf2]
    refine finprod_le_finprod_of_nonneg hf1 (hf2.subset (Function.mulSupport_pow _ 2))
      (fun v => norm_nonneg _) fun v => ?_
    rw [det_finAt_eq]
    exact norm_det_fin_two_le_of_ultrametric _ fun i j => norm_apply_le_locHeight (finAt v g) i j
  calc (∏ w : InfinitePlace K, ‖((AdelicGLn.det K 2 g : IdeleGroup K) : 𝔸[K]).1 w‖ ^ w.mult) *
        ∏ᶠ v : HeightOneSpectrum (𝓞 K), ‖((AdelicGLn.det K 2 g : IdeleGroup K) : 𝔸[K]).2 v‖
      ≤ ((∏ w : InfinitePlace K, (2 : ℝ) ^ w.mult) *
          (∏ w : InfinitePlace K, locHeight (infAt w g) ^ w.mult) ^ 2) *
        (∏ᶠ v : HeightOneSpectrum (𝓞 K), locHeight (finAt v g)) ^ 2 :=
        mul_le_mul hinf hfin (finprod_nonneg fun _ => norm_nonneg _)
          (mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity) (sq_nonneg _))
    _ = _ := by rw [AutomorphicForm.height]; ring
end GroundTheory.Automorphic.GL2Classical
