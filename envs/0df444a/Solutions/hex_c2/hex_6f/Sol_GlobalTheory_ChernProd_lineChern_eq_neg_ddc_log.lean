-- Prove2me | solution 1 for GlobalTheory.ChernProd.lineChern_eq_neg_ddc_log
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:05:26.89958+00:00
-- url     : https://prove2.me/submissions/5263f2ac-5992-4794-938b-818dc25318ee

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_c7.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineChernProductSum
import Theorems.hex_a0.hex_a8.Thm_GlobalTheory_HermFrame_chernOne_line


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex ComplexConjugate GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HodgeFrameGram
open scoped ComplexOrder ContDiff
open GlobalTheory GlobalTheory.ChernProd
namespace GlobalTheory.ChernProd
theorem _root_.solution {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] {f : E → ℝ} {y : E} (hf : ContDiffAt ℝ 2 f y)
    (hf0 : 0 < f y) (ξ η : E) :
    lineChern f y ξ η = -ddc (fun x => Real.log (f x)) y ξ η :=
  chernOne_line (n := Unit) hf hf0.ne' (Filter.Eventually.of_forall fun _ => rfl) ξ η
end GlobalTheory.ChernProd
