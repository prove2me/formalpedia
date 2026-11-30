-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.Std.two_rank_mul_Q_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T12:54:14.890881+00:00
-- url     : https://prove2.me/submissions/797e1862-fe94-4c45-8457-cd4e326dfb7d

import Definitions.hex_5a.hex_29.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FamilyFourthBound
import Definitions.hex_4b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegmentStatementHolds
import Definitions.hex_8f.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ThresholdLowerBounds
import Definitions.hex_f1.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CoarseDegreeAlternative
import Theorems.hex_7e.hex_0b.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_kQ
import Theorems.hex_ba.hex_ae.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_Q1
import Theorems.hex_69.hex_25.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_k5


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
variable {C0 Cde CE1 CE2 H : ℝ} {X : Loc}
namespace Formalism.MainNotions.ColumnSystems.Pf
namespace Std
theorem _root_.solution (hH : 1 ≤ H) (h : Std C0 Cde CE1 CE2 H X) : 2 * (X.k * X.Q) ≤ X.b' := by
  have hk5 := h.k5
  have hk : 0 < X.k := by linarith
  have hQ0 : 0 < X.Q := by linarith [h.Q1]
  have h1 := h.kQ hH
  have : X.k * X.Q * 2 ≤ X.k * X.Q * (X.k * X.k) :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  nlinarith
end Std
end Formalism.MainNotions.ColumnSystems.Pf
