-- Prove2me | solution 2 for GroundTheory.Automorphic.GJStandardL.archAbsDet_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T19:45:45.529033+00:00
-- url     : https://prove2.me/submissions/d541ec88-8912-40d0-b70d-ccbca4a3cdf4

import Mathlib
import Definitions.hex_dc.hex_c7.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLDefs
import Definitions.hex_38.hex_b6.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLBump
import Theorems.hex_c9.hex_d7.Thm_GroundTheory_Automorphic_GJStandardL_isUnit_infiniteAdeleRing_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Set Topology Metric IsDedekindDomain NumberField NumberField.mixedEmbedding
open scoped NumberField.AdeleRing SchwartzMap Classical ENNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJStandardL
open GodementJacquet GLnLocal
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.GJStandardL
theorem _root_.solution (x : AdelicGLn.InfiniteAdelicGL K n) : 0 < archAbsDet x := by
  have hu : IsUnit (x : Matrix (Fin n) (Fin n) (InfiniteAdeleRing K)).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 x.isUnit
  exact Finset.prod_pos fun w _ ↦ pow_pos (norm_pos_iff.2 (isUnit_infiniteAdeleRing_iff.1 hu w)) _
end GroundTheory.Automorphic.GJStandardL
