-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.jE_S
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T11:16:51.154194+00:00
-- url     : https://prove2.me/submissions/5488af73-9c64-4024-b870-df0368aac841

import Definitions.hex_4f.hex_9c.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_KLettersDegEven
import Definitions.hex_83.hex_24.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegmentChainDegreeEven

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
open Formalism.MainNotions.G Function
variable {s r : ℕ}
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (S : SegData s) (jl : Fin S.t → ℕ) {i : ℕ} (h : i < S.sigma) : jE S jl i = 0 := by
  unfold jE
  split_ifs with h1
  · exact absurd h1.1 (by omega)
  · rfl
end Formalism.MainNotions.ColumnSystems.Pf
