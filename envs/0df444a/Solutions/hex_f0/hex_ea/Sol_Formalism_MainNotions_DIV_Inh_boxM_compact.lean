-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Inh.boxM_compact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T09:03:23.715736+00:00
-- url     : https://prove2.me/submissions/ed4557d4-395a-4fe6-87f5-f02242bda378

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_06.hex_af.Def_Lemmata_ProductIdentities_ProdInvZpowMulOfProdZpowEqOne
import Definitions.hex_e7.hex_75.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_THProvA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.BasicNotions.TH
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Inh
variable (p q : ℕ)
variable {p q}
variable (p q)
variable {p q : ℕ}
namespace Formalism.MainNotions.DIV.Inh
theorem _root_.solution : IsCompact (boxM p q) :=
  isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
end Formalism.MainNotions.DIV.Inh
