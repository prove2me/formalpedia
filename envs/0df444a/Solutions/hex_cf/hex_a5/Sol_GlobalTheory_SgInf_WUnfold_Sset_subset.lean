-- Prove2me | solution 1 for GlobalTheory.SgInf.WUnfold.Sset_subset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T14:34:58.361397+00:00
-- url     : https://prove2.me/submissions/849c6d3c-8e4a-4500-b930-a4e15fe1d4cc

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_a1.hex_58.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetNotGG
import Theorems.hex_04.hex_ea.Thm_GlobalTheory_SgInf_WUnfold_mul_mem_GG_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.SgInf GlobalTheory.SgInf.WUnfold
variable {k r : ℕ}
namespace GlobalTheory.SgInf.WUnfold
theorem _root_.solution (z : Fin (2 * r + k + 1) → ℂ) : Sset k r z ⊆ GG k r := by
  rintro s ⟨h, hh, m, hm, rfl⟩
  exact (mul_mem_GG_iff hh.1).2 hm.1
end GlobalTheory.SgInf.WUnfold
