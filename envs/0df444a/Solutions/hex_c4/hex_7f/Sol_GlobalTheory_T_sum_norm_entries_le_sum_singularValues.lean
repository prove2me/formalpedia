-- Prove2me | solution 1 for GlobalTheory.T.sum_norm_entries_le_sum_singularValues
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T05:11:27.425021+00:00
-- url     : https://prove2.me/submissions/be048990-c0f8-40c0-9238-4cb6d7e19f16

import Mathlib
import Definitions.hex_83.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumNormEntriesLeSumSingularValues
import Definitions.hex_cb.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StarMulOfMemKc
import Definitions.hex_8c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumNormEntriesLeSumSingularValuesStatement
import Theorems.hex_9f.hex_ab.Thm_GlobalTheory_CartanInt_Frob_sum_norm_le_sum_singVal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.PolarU GlobalTheory.IndefiniteRowSideFullHecke.CartanCoshPower GlobalTheory.CartanInt Matrix MeasureTheory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p q : ℕ) (B : Matrix (Fin p) (Fin q) ℂ), ∑ i, ∑ j, ‖B i j‖ ≤ (((p + q : ℕ) : ℝ) + 1) / 2 * ∑ i ∈ Finset.range (min p q), singVal B i := by
  first | exact @GlobalTheory.CartanInt.Frob.sum_norm_le_sum_singVal | exact GlobalTheory.CartanInt.Frob.sum_norm_le_sum_singVal | (intros; apply GlobalTheory.CartanInt.Frob.sum_norm_le_sum_singVal <;> assumption)
end _root_.GlobalTheory.T
