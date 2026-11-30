-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Inh.nonempty_TH_DSRep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T12:33:46.395116+00:00
-- url     : https://prove2.me/submissions/1a5a870d-a41c-4cac-af93-5c680f227a2b

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_06.hex_af.Def_Lemmata_ProductIdentities_ProdInvZpowMulOfProdZpowEqOne
import Definitions.hex_e7.hex_75.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_THProvA
import Theorems.hex_2c.hex_75.Thm_Formalism_MainNotions_DIV_Inh_nonempty_DSRep_definite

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
namespace Formalism.MainNotions.DIV.Inh
theorem _root_.solution (hD : DSExists) (p q : ℕ) : Nonempty (DSRep (stdGrp p q)) := by
  by_cases h : p = 0 ∨ q = 0
  · exact nonempty_DSRep_definite h
  · exact hD p q (by omega) (by omega)
end Formalism.MainNotions.DIV.Inh
