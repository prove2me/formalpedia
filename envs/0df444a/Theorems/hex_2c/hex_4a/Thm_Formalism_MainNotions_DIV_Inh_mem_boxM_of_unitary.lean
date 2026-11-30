-- Prove2me | Theorems.hex_2c.hex_4a.Thm_Formalism_MainNotions_DIV_Inh_mem_boxM_of_unitary
-- name    : Formalism.MainNotions.DIV.Inh.mem_boxM_of_unitary
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T04:03:41.736394+00:00
-- url     : https://prove2.me/theorems/2c4a99c2-b1fb-4d43-9a53-0f1cb1cc5f8d
-- title:
--   Inh: mem box M of unitary
-- statement:
--   The Inh construction uses the mem box M of unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/THProvA.lean#L683-L685
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/THProvA.lean#L683-L685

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

theorem Formalism.MainNotions.DIV.Inh.mem_boxM_of_unitary {M : Mat p q} (h : M ∈ Matrix.unitaryGroup (Ix p q) ℂ) : M ∈ boxM p q := by sorry
