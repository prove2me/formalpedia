-- Prove2me | solution 1 for GlobalTheory.PsCo.PcdSFB.iteratedDeriv_scale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:29:35.263506+00:00
-- url     : https://prove2.me/submissions/8563e013-e230-4d78-a3f4-3305596383ab

import Definitions.hex_91.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RangeShape
import Mathlib
import Definitions.hex_9c.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IteratedDerivScale

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open GlobalTheory.PsCo.Pc1 GlobalTheory.PsCo.Pc3
open scoped ContDiff
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.PcdSFB
namespace GlobalTheory.PsCo.PcdSFB
theorem _root_.solution {G : ℝ → ℝ} (hG : ContDiff ℝ ∞ G) (k : ℕ) (t x : ℝ) :
    iteratedDeriv k (fun y => G (t * y)) x = t ^ k * iteratedDeriv k G (t * x) := by
  have h := iteratedDeriv_comp_const_mul (n := k) (hG.of_le (by exact_mod_cast le_top)) t
  rw [h]
end GlobalTheory.PsCo.PcdSFB
