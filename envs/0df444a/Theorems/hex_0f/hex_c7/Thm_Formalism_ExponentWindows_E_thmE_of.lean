-- Prove2me | Theorems.hex_0f.hex_c7.Thm_Formalism_ExponentWindows_E_thmE_of
-- name    : Formalism.ExponentWindows.E.thmE_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T20:49:43.181162+00:00
-- url     : https://prove2.me/theorems/0fc77f6f-e87b-5eca-9fcd-86abfdbf12c7
-- title:
--   E: thm E of
-- statement:
--   The E construction uses the thm E of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/BaseGamC.lean#L85-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/BaseGamC.lean#L85-L126

import Mathlib
import Definitions.hex_d2.hex_3b.Def_Formalism_DistinguishedUnitIdeals_StatementE
import Definitions.hex_01.hex_a8.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_BaseGamC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E
open PowerSeries
open PhiGammaCoboundaries

theorem Formalism.ExponentWindows.E.thmE_of (h1 : RhoExists) (h2 : RhoLin) (h3 : RhoFun) (h4 : Step1) : ThmEAssembly := by sorry
