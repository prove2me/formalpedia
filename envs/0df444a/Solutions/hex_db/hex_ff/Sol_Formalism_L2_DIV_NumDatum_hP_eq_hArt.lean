-- Prove2me | solution 1 for Formalism.L2.DIV.NumDatum.hP_eq_hArt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T01:11:24.039074+00:00
-- url     : https://prove2.me/submissions/0a653590-49a5-4f0a-b75d-856892468702

import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_eb.hex_8a.Def_Formalism_LogFactorialIndices_StatementSize
import Definitions.hex_08.hex_e5.Def_Formalism_QuotientMetricDivisors_TheoremDivIneqRowsShift
import Definitions.hex_c8.hex_cb.Def_Formalism_MirabolicMackeyTheory_StatementT
import Definitions.hex_31.hex_e4.Def_Formalism_LocalToGlobal_Divisibility_Numbers
import Theorems.hex_dd.hex_1a.Thm_Formalism_L2_DIV_frobUnitMod_of_coprime

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions Formalism.FrobeniusOrbits NumberField IsDedekindDomain
open scoped BigOperators
open Formalism.L2.DIV.NumDatum
variable (N : NumDatum)
namespace Formalism.L2.DIV.NumDatum
theorem _root_.solution (p : ℕ) : N.hP p = hArt N.H.toHostRaw p := by
  unfold hP hArt
  split
  · rename_i h
    rw [frobUnitMod_of_coprime h]
  · rfl
end Formalism.L2.DIV.NumDatum
