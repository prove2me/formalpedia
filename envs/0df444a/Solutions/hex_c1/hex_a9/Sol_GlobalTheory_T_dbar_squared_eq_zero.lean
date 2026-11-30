-- Prove2me | solution 1 for GlobalTheory.T.dbar_squared_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:58:10.93565+00:00
-- url     : https://prove2.me/submissions/14e6d1bc-7cd9-4aa0-bd5b-65bfe8b692ab

import Mathlib
import Definitions.hex_81.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarSquaredEqZero
import Mathlib
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
import Definitions.hex_30.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WedgeContrSelfApply
import Definitions.hex_33.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarSquaredEqZeroStatement
import Theorems.hex_d6.hex_96.Thm_GlobalTheory_TorsionForm_FlatAcyc_dbarF_dbarF


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc
open scoped Real ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {g : ℕ} (f : (Fin g → ℂ) → Ext (0 + 0 + g))
    (hf1 : ∀ v, Differentiable ℝ (fun z => d01 f z v))
    (hsym : ∀ z v w, d01 (fun z' => d01 f z' v) z w = d01 (fun z' => d01 f z' w) z v)
    (z : Fin g → ℂ), dbarF (dbarF f) z = 0 := by
  first | exact @GlobalTheory.TorsionForm.FlatAcyc.dbarF_dbarF | exact GlobalTheory.TorsionForm.FlatAcyc.dbarF_dbarF | (intros; apply GlobalTheory.TorsionForm.FlatAcyc.dbarF_dbarF <;> assumption)
end _root_.GlobalTheory.T
