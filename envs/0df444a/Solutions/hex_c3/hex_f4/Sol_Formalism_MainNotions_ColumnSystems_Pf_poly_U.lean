-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.poly_U
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:45:42.37198+00:00
-- url     : https://prove2.me/submissions/5dde7a59-aea1-4fda-9c19-7bc4bc3c95b5

import Definitions.hex_5a.hex_29.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FamilyFourthBound
import Definitions.hex_4b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegmentStatementHolds
import Definitions.hex_8f.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ThresholdLowerBounds
import Definitions.hex_f1.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CoarseDegreeAlternative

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
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution {de ε be : ℝ} (hε : 0 ≤ ε) (hde : 40 * ε ≤ de) (hde6 : de < 1 / 6) (hbe : be ≤ de / 2 - 18 * ε) :
    1 ≤ (1 - be - ε) * ((1 - de) * (1 + 2 * de)) := by
  have hde0 : 0 ≤ de := by linarith
  have hu : 0 ≤ (1 - de) * (1 + 2 * de) := mul_nonneg (by linarith) (by linarith)
  have h1 : (1 - de / 2) * ((1 - de) * (1 + 2 * de)) ≤ (1 - be - ε) * ((1 - de) * (1 + 2 * de)) :=
    mul_le_mul_of_nonneg_right (by linarith) hu
  have h3 : (1 - de / 2) * ((1 - de) * (1 + 2 * de)) = 1 + de * (1 / 2 - 5 / 2 * de + de ^ 2) := by ring
  have h4 : 0 ≤ de * (1 / 2 - 5 / 2 * de + de ^ 2) := mul_nonneg hde0 (by nlinarith [sq_nonneg de])
  linarith
end Formalism.MainNotions.ColumnSystems.Pf
