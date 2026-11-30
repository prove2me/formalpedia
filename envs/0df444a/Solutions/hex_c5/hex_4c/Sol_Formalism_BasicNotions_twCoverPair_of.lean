-- Prove2me | solution 1 for Formalism.BasicNotions.twCoverPair_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T11:38:28.874957+00:00
-- url     : https://prove2.me/submissions/25056247-d72c-4053-94f3-d176d9d90301

import Definitions.hex_cc.hex_66.Def_Formalism_LocalRingCardinality_DataParamsS
import Definitions.hex_6a.hex_f2.Def_Formalism_LocalRingCardinality_DataBu
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.MainNotions.S
noncomputable section
open Formalism Formalism.BasicNotions
namespace Formalism.BasicNotions
theorem _root_.solution {D : Formalism.BasicNotions.D7} (h : NTw.CoverAtSplitPlaces D.ntw) : TwCoverPair D := fun p hp w hw hw' =>
  let ⟨i, hi, h1⟩ := h p hp w hw hw'
  ⟨i, hi, Or.inl h1⟩
end Formalism.BasicNotions
