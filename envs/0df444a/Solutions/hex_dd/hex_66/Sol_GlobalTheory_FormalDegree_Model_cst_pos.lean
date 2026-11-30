-- Prove2me | solution 1 for GlobalTheory.FormalDegree.Model.cst_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:25:26.069409+00:00
-- url     : https://prove2.me/submissions/8f750c9c-63f1-4aeb-b679-17f9f02b466c

import Mathlib
import Definitions.hex_f4.hex_49.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__SubmatrixMemUJsetIff_2a19d0d76c348cec
import Definitions.hex_db.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_RhoCompactTwiceEqOfSignBlockOrdered
import Definitions.hex_c7.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__UnitaryOneOneChambers_bcbffca318838353
import Theorems.hex_3e.hex_af.Thm_GlobalTheory_FormalDegree_Model_compact_const

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.S MeasureTheory Matrix
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.FormalDegree GlobalTheory.FormalDegree.Model
namespace GlobalTheory.FormalDegree.Model
theorem _root_.solution (n : ℕ) (s : Bool) : 0 < cst n s := by
  have := compact_const n s
  refine inv_pos.2 (ENNReal.toReal_pos ?_ (measure_ne_top _ _))
  exact (isOpen_univ.measure_pos _ Set.univ_nonempty).ne'
end GlobalTheory.FormalDegree.Model
