-- Prove2me | solution 1 for PositivityTheory.RgHe3.BaseIntegrality.floor_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T16:50:48.257833+00:00
-- url     : https://prove2.me/submissions/d60df09a-a961-4519-89af-373dfd464446

import Definitions.hex_fb.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_Restrict
import Definitions.hex_93.hex_a5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_HarishChandraMultiplicityBound
import Definitions.hex_f3.hex_3a.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_IntegerLowerBounds_BaseOfFarModelsFrame

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open PositivityTheory PositivityTheory.RgHe3
open ReciprocityTheory.ChartRestriction.DS PositivityTheory.UnitaryDecomposition PositivityTheory.RgHe
open PositivityTheory.RgHe3.BaseIntegrality
namespace PositivityTheory.RgHe3.BaseIntegrality
theorem _root_.solution {w : ℝ} {z : ℤ} (hw : w = z) (h0 : 0 ≤ w) : ((⌊w⌋₊ : ℕ) : ℝ) = w := by
  have hz : (0 : ℤ) ≤ z := by rw [hw] at h0; exact_mod_cast h0
  have e : w = ((z.toNat : ℕ) : ℝ) := by
    rw [hw]
    have := Int.toNat_of_nonneg hz
    exact_mod_cast this.symm
  rw [e, Nat.floor_natCast]
end PositivityTheory.RgHe3.BaseIntegrality
