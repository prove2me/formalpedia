-- Prove2me | solution 1 for Formalism.MainNotions.G.GramWindowAlt.clog_le_lg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T13:11:01.289733+00:00
-- url     : https://prove2.me/submissions/8ae8291f-6050-496c-8afa-31b8c00f5760

import Definitions.hex_e2.hex_de.Def_Formalism_SharpRestriction_GrowthBounds_FockGramWindow_FirstCoefficientLeDiv
import Definitions.hex_e6.hex_d3.Def_Formalism_SharpRestriction_GrowthBounds_FockGramWindow_InitialPointNumericBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GramWindowAlt
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.CountingStatementReduction Formalism.MainNotions.G.SymmetricFormBlocks
namespace Formalism.MainNotions.G.GramWindowAlt
theorem _root_.solution (p : ℕ) (hp : 1 < p) (x : ℕ) (hx : 2 ≤ x) : (Nat.clog p x : ℝ) ≤ Real.logb p x + 1 := by
  have hpos : 0 < Nat.clog p x := Nat.clog_pos hp (by omega)
  have hk := Nat.pow_pred_clog_lt_self hp (by omega : 1 < x)
  have hpR : (1 : ℝ) < p := by exact_mod_cast hp
  have hxR : (0 : ℝ) < x := by positivity
  have h1 : (p : ℝ) ^ (Nat.clog p x).pred < x := by exact_mod_cast hk
  have h2 : ((Nat.clog p x).pred : ℝ) < Real.logb p x := by
    rw [Real.lt_logb_iff_rpow_lt hpR hxR, Real.rpow_natCast]
    exact h1
  have h3 : Nat.clog p x = (Nat.clog p x).pred + 1 := (Nat.succ_pred_eq_of_pos hpos).symm
  rw [h3]
  push_cast
  linarith
end Formalism.MainNotions.G.GramWindowAlt
