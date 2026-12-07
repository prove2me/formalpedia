-- Prove2me | solution 1 for GlobalTheory.T.exists_openAddSubgroup_finite_points_alt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-07T21:33:43.530631+00:00
-- url     : https://prove2.me/submissions/d01ca24f-42a2-45d7-a836-78a0cc062f4b

import Mathlib
import Definitions.hex_fb.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsOpenAddSubgroupFinitePoints
import Mathlib
import Definitions.hex_7b.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsQuasiFam
import Definitions.hex_fc.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RealSizeNonneg
import Definitions.hex_dc.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsOpenAddSubgroupFinitePointsStatement
import Theorems.hex_f4.hex_d5.Thm_GlobalTheory_FinSubgroup_exists_openAddSubgroup_finite_points


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (V : Set (AE D)), V ∈ nhds (0 : AE D) → ∃ U : AddSubgroup (AE D), IsOpen (U : Set (AE D)) ∧ ∀ a ∈ U, infPart D a = 0 → a ∈ V := by
  first | exact @GlobalTheory.FinSubgroup.exists_openAddSubgroup_finite_points | exact GlobalTheory.FinSubgroup.exists_openAddSubgroup_finite_points | (intros; apply GlobalTheory.FinSubgroup.exists_openAddSubgroup_finite_points <;> assumption)
end _root_.GlobalTheory.T
