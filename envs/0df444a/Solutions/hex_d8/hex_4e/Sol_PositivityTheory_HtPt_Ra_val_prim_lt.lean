-- Prove2me | solution 1 for PositivityTheory.HtPt.Ra.val_prim_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T00:04:13.672236+00:00
-- url     : https://prove2.me/submissions/7e689179-c7f6-4c21-b417-dc426bec2df3

import Mathlib
import Definitions.hex_67.hex_0d.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RaTlog
import Theorems.hex_5e.hex_c9.Thm_PositivityTheory_HtPt_Ra_val_prim

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix TensorProduct
open Matrix
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ra
open Polynomial
variable {K : Type} [Field K] (v : Valuation K NNReal)
namespace PositivityTheory.HtPt.Ra
theorem _root_.solution (p : ℕ) [Fact p.Prime] (hp : v (p : K) < 1) {ζ : K}
    (hζ : IsPrimitiveRoot ζ p) : v (ζ - 1) < 1 := by
  by_contra h
  have := one_le_pow₀ (n := p - 1) (not_lt.1 h)
  rw [val_prim v p hζ] at this
  exact absurd hp (not_lt.2 this)
end PositivityTheory.HtPt.Ra
