-- Prove2me | Theorems.hex_25.hex_5b.Thm_Formalism_L2_Pj_nval_inv_nonneg
-- name    : Formalism.L2.Pj.nval_inv_nonneg
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T18:30:32.752102+00:00
-- url     : https://prove2.me/theorems/255b398a-3091-5861-8d58-0fdfe9567e24
-- title:
--   Pj: nval inv nonneg
-- statement:
--   The Pj construction uses the nval inv nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/LiftModelPf.lean#L22-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/LiftModelPf.lean#L22-L23

import Definitions.hex_9d.hex_c3.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftSec
import Definitions.hex_b3.hex_97.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftLoc
import Definitions.hex_31.hex_6e.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftRG
import Definitions.hex_c5.hex_b1.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftUnit
import Definitions.hex_39.hex_3a.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftInSt
import Definitions.hex_29.hex_d1.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftModelSt
import Definitions.hex_33.hex_4f.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftModelPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Gaps.EtaleWeightGaps NumberField IsDedekindDomain Finset

theorem Formalism.L2.Pj.nval_inv_nonneg {T : CDVR} {x : T.Fr} (hx : x ≠ 0) (h0 : vV T.V x = 0) : 0 ≤ nval T.V 1 x⁻¹ := by sorry
