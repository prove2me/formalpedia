-- Prove2me | solution 1 for Formalism.MainNotions.loss_bound_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T12:13:55.379387+00:00
-- url     : https://prove2.me/submissions/fd1def2f-4e34-4c09-95b8-a24a1f5511de

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_a1.hex_21.Def_Formalism_SharpRestriction_AdmissibleParameterJoins

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions
open Formalism.BasicNotions Formalism.D5
namespace Formalism.MainNotions
theorem _root_.solution {D : D7} (L : SizeData₂ D) : 0 ≤ L.B0 := by
  have h : 0 < L.sc.x := lt_trans one_pos L.sc.one_lt_alt
  unfold SizeData₂.B0 sizeBudget bSize
  positivity
end Formalism.MainNotions
