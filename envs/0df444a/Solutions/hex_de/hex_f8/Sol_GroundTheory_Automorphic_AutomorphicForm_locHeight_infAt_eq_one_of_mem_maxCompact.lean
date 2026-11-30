-- Prove2me | solution 1 for GroundTheory.Automorphic.AutomorphicForm.locHeight_infAt_eq_one_of_mem_maxCompact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T10:35:04.376207+00:00
-- url     : https://prove2.me/submissions/45ecfc61-900a-450b-a1f3-d64fc858eb71

import Mathlib
import Definitions.hex_09.hex_a1.Def_GroundTheory_AutomorphicForms_Reduction
import Definitions.hex_ee.hex_a2.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_Height
import Theorems.hex_82.hex_69.Thm_GroundTheory_Automorphic_AutomorphicForm_locHeight_eq_one
import Theorems.hex_39.hex_a8.Thm_GroundTheory_Automorphic_Reduction_norm_apply_le_one_of_mem_archCompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set
open scoped NumberField.AdeleRing NNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.AutomorphicForm
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
open Reduction
namespace GroundTheory.Automorphic.AutomorphicForm
theorem _root_.solution {k : AdelicGLn.AdelicGL K n}
    (hk : k ∈ maxCompact) (w : InfinitePlace K) : locHeight (infAt w k) = 1 := by
  have h1 : infAt w k ∈ archCompact w := hk.1 w
  have h2 : (infAt w k)⁻¹ ∈ archCompact w := inv_mem h1
  exact locHeight_eq_one (fun i j => norm_apply_le_one_of_mem_archCompact h1 i j)
    fun i j => norm_apply_le_one_of_mem_archCompact h2 i j
end GroundTheory.Automorphic.AutomorphicForm
