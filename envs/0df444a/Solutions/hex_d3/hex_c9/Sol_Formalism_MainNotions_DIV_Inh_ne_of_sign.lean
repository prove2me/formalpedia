-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Inh.ne_of_sign
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T04:59:22.254049+00:00
-- url     : https://prove2.me/submissions/915cf7f4-2bfc-486a-afff-df993cef026e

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
open MvPolynomial
variable {p q r s : ℕ}
namespace Formalism.MainNotions.DIV.Inh
theorem _root_.solution {l l' : Ln p q r s} (h : linePos l ≠ linePos l') : l ≠ l' := fun e => h (e ▸ rfl)
end Formalism.MainNotions.DIV.Inh
