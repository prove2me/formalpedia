-- Prove2me | solution 1 for PositivityTheory.Rg.Rsw.L.LMajor.lmajABump_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T23:50:30.722628+00:00
-- url     : https://prove2.me/submissions/9006d61d-51a0-42ab-9ea3-53cff547a551

import Mathlib
import Definitions.hex_35.hex_b3.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LmajABumpDerivZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.L.LMajor
open Metric
open scoped ContDiff
namespace PositivityTheory.Rg.Rsw.L.LMajor
theorem _root_.solution (m : ℕ) : ∃ C, ∀ t : ℝ, ‖iteratedFDeriv ℝ m lmajABump t‖ ≤ C :=
  ((lmajABump.contDiff (n := ⊤)).continuous_iteratedFDeriv (mod_cast le_top)).bounded_above_of_compact_support
    (lmajABump.hasCompactSupport.iteratedFDeriv m)
end PositivityTheory.Rg.Rsw.L.LMajor
