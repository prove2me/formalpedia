-- Prove2me | Theorems.hex_2c.hex_23.Thm_Formalism_BaseCaseIdentities_Data_fixPt_close
-- name    : Formalism.BaseCaseIdentities.Data.fixPt_close
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T14:28:14.516722+00:00
-- url     : https://prove2.me/theorems/2c237a9f-8934-46b1-bdaf-8549f5eee983
-- title:
--   Data: fix Pt close
-- statement:
--   The Data construction uses the fix Pt close property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusBaseCase/FrobeniusBaseCaseProofs/HasUniqueFixedPoint.lean#L195-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusBaseCase/FrobeniusBaseCaseProofs/HasUniqueFixedPoint.lean#L195-L197

import Definitions.hex_87.hex_95.Def_Formalism_FrobeniusBaseCase_Statement
import Definitions.hex_ed.hex_99.Def_Formalism_FrobeniusBaseCase_FrobeniusBaseCaseProofs_HasUniqueFixedPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries
open Formalism Formalism.BaseCaseIdentities
noncomputable section
open Classical
variable {k : Type*} [Field k] {Z : Type*} {C : Type*}
open Formalism.BaseCaseIdentities.Data
variable [Fintype Z] [Fintype C] (D : Data k Z C)

theorem Formalism.BaseCaseIdentities.Data.fixPt_close (n : ℕ) (c : C) : OrdGE (n + 1) (D.fixPt c - (D.Psi)^[n] 0 c) := by sorry
