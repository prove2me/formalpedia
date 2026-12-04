-- Prove2me | solution 1 for Formalism.L2.Rows.kaSmallOf_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T11:24:20.246646+00:00
-- url     : https://prove2.me/submissions/23942a4a-5714-4723-9c13-4714c4572e7a

import Definitions.hex_17.hex_45.Def_Formalism_LocalToGlobal_HilbertRowConditions_IsHilbertCF
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_03.hex_a2.Def_Formalism_LocalToGlobal_HilbertRowConditions_KaTiedIffKapDef
import Theorems.hex_d2.hex_e9.Thm_Formalism_L2_Rows_getQ_e_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.Rows
open Formalism.BasicNotions Formalism.L2.Host
namespace Formalism.L2.Rows
theorem _root_.solution (D : D7) (j : ℕ) (hj : 1 ≤ j) (hjm : j ≤ D.R.m) (τ : D.what₂.Tau) (c : ℕ) :
    kaSmallOf D j τ c = -DV.aMinusQ D j τ c := by
  unfold kaSmallOf aMinusAt DV.aMinusQ
  rw [getQ_e_eq D j hj hjm τ]
  unfold getQ
  ring
end Formalism.L2.Rows
