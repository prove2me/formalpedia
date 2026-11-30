-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.finPos_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T11:28:39.65875+00:00
-- url     : https://prove2.me/submissions/6a9808aa-b9c7-4fe7-b8b1-b9abf45fbbbb

import Definitions.hex_1f.hex_62.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountLow
import Definitions.hex_83.hex_24.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegmentChainDegreeEven
import Definitions.hex_c8.hex_1c.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CoarseDegreeRatioConsecutive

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
open Formalism.MainNotions.G Finset
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (N n : ℕ) (h : n < N + 1) : finPos N n = ⟨n, h⟩ := by
  unfold finPos
  exact Fin.ext (Nat.min_eq_left (by omega))
end Formalism.MainNotions.ColumnSystems.Pf
