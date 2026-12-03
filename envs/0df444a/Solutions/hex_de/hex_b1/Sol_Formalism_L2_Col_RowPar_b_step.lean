-- Prove2me | solution 1 for Formalism.L2.Col.RowPar.b_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T06:50:49.183311+00:00
-- url     : https://prove2.me/submissions/91f58f07-d478-4ace-a6fc-22eaf089b2f6

import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Theorems.hex_d1.hex_47.Thm_Formalism_L2_Col_RowPar_gap_be
import Theorems.hex_26.hex_fc.Thm_Formalism_L2_Col_RowPar_gap_eb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions
open Formalism.L2.Col.RowPar
variable {R : Ranks} (P : HCParam R)
namespace Formalism.L2.Col.RowPar
theorem _root_.solution {c : ℕ} (h : c + 1 < R.m) : (of P).bAt c + 1 ≤ (of P).bAt (c + 1) := by
  have h1 := gap_be P (c := c) (by omega)
  have h2 := gap_eb P h
  have ht : (0 : ℚ) ≤ R.t := by positivity
  linarith
end Formalism.L2.Col.RowPar
