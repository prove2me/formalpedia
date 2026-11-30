-- Prove2me | Theorems.hex_0b.hex_18.Thm_Formalism_ZeroFreeDirichlet_l_log_deriv_right
-- name    : Formalism.ZeroFreeDirichlet.l_log_deriv_right
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-22T20:48:24.657692+00:00
-- url     : https://prove2.me/theorems/0b1828d7-f747-42cb-a8d2-eb9cfd3ba38e
-- title:
--   Zero Free Dirichlet: l log deriv right
-- statement:
--   The Zero Free Dirichlet construction uses the l log deriv right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LandauZeroFreeBounds/ExceptionalZeroBounds/LRight.lean#L116-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LandauZeroFreeBounds/ExceptionalZeroBounds/LRight.lean#L116-L126

import Definitions.hex_5e.hex_69.Def_Formalism_LandauZeroFreeBounds_NoZeroComplexOf
import Definitions.hex_61.hex_1a.Def_Formalism_ZeroFreeRegion_ZetaLogDerivativeBounds_ZetaInvBound
import Definitions.hex_03.hex_58.Def_Formalism_ZeroFreeRegion_ZetaLogDerivativeBounds_LogDerivRight
import Definitions.hex_dc.hex_75.Def_Formalism_LandauZeroFreeBounds_ExceptionalZeroBounds_LRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex Filter Topology ArithmeticFunction LSeries
open scoped LSeries.notation ArithmeticFunction.Moebius
noncomputable section
open Formalism Formalism.ZeroFreeDirichlet

theorem Formalism.ZeroFreeDirichlet.l_log_deriv_right : LLogDerivRight := by sorry
