-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.leviModulus_of_mem_integralGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:34:16.90515+00:00
-- url     : https://prove2.me/submissions/2d83799b-a964-459d-851a-bfda27cbe2b5

import Mathlib
import Definitions.hex_27.hex_06.Def_GroundTheory_AutomorphicForms_GL2_GJFEInducedInv
import Definitions.hex_a7.hex_4a.Def_GroundTheory_AutomorphicForms_GL2_GJFEInducedChar
import Theorems.hex_89.hex_da.Thm_GroundTheory_Automorphic_GodementJacquet_modulus_eq_one_of_ord
import Theorems.hex_fe.hex_a2.Thm_GroundTheory_Automorphic_GodementJacquet_blockOrd_of_mem_integralGL
import Theorems.hex_52.hex_61.Thm_GroundTheory_Automorphic_GodementJacquet_det_ne_zero_of_GL


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal Parabolic Measures MeasureTheory
open scoped NNReal
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F] {n : ℕ} {α : Type*} [LinearOrder α] {β : Fin n → α}
omit [MeasurableSpace F] [BorelSpace F]
namespace GroundTheory.Automorphic.GodementJacquet
theorem _root_.solution {k : levi F n β}
    (hk : (k : GL (Fin n) F) ∈ integralGL F n) : leviModulus β k = 1 := by
  refine Finset.prod_eq_one fun a _ => ?_
  rw [modulus_eq_one_of_ord (det_ne_zero_of_GL _) (blockOrd_of_mem_integralGL a hk), one_pow]
end GroundTheory.Automorphic.GodementJacquet
