-- Prove2me | solution 1 for GroundTheory.Automorphic.CuspidalSpectrum.archProj_mul_finEmb_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:46:48.129131+00:00
-- url     : https://prove2.me/submissions/611d2984-37a8-477d-9450-c65af103ff8d

import Mathlib
import Definitions.hex_9e.hex_70.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_ExistsLintegralConstantTermL2SqLe
import Definitions.hex_67.hex_1e.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_Smoothing
import Theorems.hex_11.hex_f6.Thm_GroundTheory_Automorphic_CuspidalSpectrum_archIncl_mul_finEmb_comm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open NumberField IsDedekindDomain
open scoped ENNReal Pointwise NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.CuspidalSpectrum
open Reduction AutomorphicForm RightCosetSpace
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.CuspidalSpectrum
theorem _root_.solution (A : ArchUnits K n) (u : AdelicGLn.FiniteAdelicGL K n) :
    (archProj K n A : AdelicGLn.AdelicGL K n) * finEmb K n u =
      finEmb K n u * archProj K n A := by
  rw [coe_archProj, mul_assoc, centralSection_inv_mul_comm, ← mul_assoc,
    archIncl_mul_finEmb_comm, mul_assoc]
end GroundTheory.Automorphic.CuspidalSpectrum
