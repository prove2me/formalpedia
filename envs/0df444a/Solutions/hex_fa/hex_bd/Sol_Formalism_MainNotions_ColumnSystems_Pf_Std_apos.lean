-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.Std.apos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T12:34:25.413549+00:00
-- url     : https://prove2.me/submissions/268da623-9dd6-4dfe-b450-8b181a184656

import Definitions.hex_d3.hex_9f.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_Transported
import Definitions.hex_8f.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ThresholdLowerBounds
import Theorems.hex_31.hex_50.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_p5r

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
open Formalism.MainNotions.ColumnSystems.Pf.Std
variable {C0 Cde CE1 CE2 H : ℝ} {X : Loc}
namespace Formalism.MainNotions.ColumnSystems.Pf.Std
theorem _root_.solution (S : Std C0 Cde CE1 CE2 H X) : (0 : ℝ) < X.a := by
  have hne : (X.a : ℝ) ≠ 0 := by
    intro h
    have hp := S.pab
    rw [h, zero_div] at hp
    have := p5r S
    linarith
  exact lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hne)
end Formalism.MainNotions.ColumnSystems.Pf.Std
