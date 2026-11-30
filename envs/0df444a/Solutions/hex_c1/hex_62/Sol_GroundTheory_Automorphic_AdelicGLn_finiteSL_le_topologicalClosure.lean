-- Prove2me | solution 1 for GroundTheory.Automorphic.AdelicGLn.finiteSL_le_topologicalClosure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:38:34.345227+00:00
-- url     : https://prove2.me/submissions/a80829d4-cbce-45ae-b490-27eb40dc88a8

import Mathlib
import Definitions.hex_5c.hex_fa.Def_GroundTheory_AutomorphicForms_AdelicGLn
import Definitions.hex_03.hex_05.Def_GroundTheory_AutomorphicForms_StrongApproximationSLElementary
import Definitions.hex_cb.hex_c6.Def_GroundTheory_GlobalFields_Adele_Approximation
import Definitions.hex_1a.hex_7c.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharDual
import Definitions.hex_0d.hex_81.Def_GroundTheory_AutomorphicForms_StrongApproximationSLDense
import Theorems.hex_8b.hex_79.Thm_GroundTheory_Automorphic_AdelicGLn_mem_finiteSL
import Theorems.hex_2f.hex_6d.Thm_GroundTheory_Automorphic_AdelicGLn_elementarySubgroup_le_topologicalClosure
import Theorems.hex_a7.hex_60.Thm_GroundTheory_Automorphic_AdelicGLn_mem_closure_elementarySubgroup

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set Matrix
open scoped RestrictedProduct
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.AdelicGLn
variable (K : Type*) [Field K] [NumberField K]
variable (n : ℕ)
variable {K n}
variable (K n)
namespace GroundTheory.Automorphic.AdelicGLn
theorem _root_.solution :
    finiteSL K n ≤ (rationalFiniteSL K n).topologicalClosure := fun _ hg =>
  closure_minimal (elementarySubgroup_le_topologicalClosure K n)
    (Subgroup.isClosed_topologicalClosure _) (mem_closure_elementarySubgroup ((mem_finiteSL K n).1 hg))
end GroundTheory.Automorphic.AdelicGLn
