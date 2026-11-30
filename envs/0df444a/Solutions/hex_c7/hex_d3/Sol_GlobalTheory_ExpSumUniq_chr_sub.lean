-- Prove2me | solution 1 for GlobalTheory.ExpSumUniq.chr_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T10:42:17.014541+00:00
-- url     : https://prove2.me/submissions/5ccb4e9a-9a5e-4387-8fc8-090ec984a17e

import Mathlib
import Definitions.hex_cc.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExpSumCoeffEqZeroOfVanishing

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open GlobalTheory GlobalTheory.ExpSumUniq
namespace GlobalTheory.ExpSumUniq
theorem _root_.solution {N : ℕ} (a b t : Fin N → ℝ) : chr (a - b) t = chr a t / chr b t := by
  unfold chr
  rw [← Complex.exp_sub]
  congr 1
  simp only [Pi.sub_apply, Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib]
  ring
end GlobalTheory.ExpSumUniq
