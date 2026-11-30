-- Prove2me | Theorems.hex_2f.hex_87.Thm_UpperTheory_V_GradeZeroInterpolatingElement_wt_eq_zero
-- name    : UpperTheory.V.GradeZeroInterpolatingElement.wt_eq_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T02:26:21.91389+00:00
-- url     : https://prove2.me/theorems/2f87a144-f638-4c8a-825c-c71cea330661
-- title:
--   Grade Zero Interpolating Element: wt eq zero
-- statement:
--   The Grade Zero Interpolating Element construction uses the wt eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/SymplecticGSp4/MapRepApply.lean#L32-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/SymplecticGSp4/MapRepApply.lean#L32-L32

import Mathlib
import Definitions.hex_26.hex_65.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_MapRepApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Polynomial
open UpperTheory UpperTheory.V UpperTheory.V.GradeZeroInterpolatingElement

theorem UpperTheory.V.GradeZeroInterpolatingElement.wt_eq_zero (i j : Fin 4) : wt i j = 0 ↔ i = j := by sorry
