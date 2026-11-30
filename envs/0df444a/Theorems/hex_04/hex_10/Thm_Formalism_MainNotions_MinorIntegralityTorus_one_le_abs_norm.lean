-- Prove2me | Theorems.hex_04.hex_10.Thm_Formalism_MainNotions_MinorIntegralityTorus_one_le_abs_norm
-- name    : Formalism.MainNotions.MinorIntegralityTorus.one_le_abs_norm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:39:46.741998+00:00
-- url     : https://prove2.me/theorems/0410e8da-0b2d-55a9-9a59-53ef803d25ed
-- title:
--   Minor Integrality Torus: one le abs norm
-- statement:
--   The Minor Integrality Torus construction uses the one le abs norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/MinorIntegralityTorus.lean#L20-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/MinorIntegralityTorus.lean#L20-L33

import Definitions.hex_07.hex_3e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_KTwoMinorIntegrality
import Definitions.hex_45.hex_48.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MinorIntegralityTorus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.MinorIntegralityTorus
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt

theorem Formalism.MainNotions.MinorIntegralityTorus.one_le_abs_norm {K : Type*} [Field K] [NumberField K] (x : K) (hx : IsIntegral ℤ x) (h0 : x ≠ 0) :
    1 ≤ |((Algebra.norm ℚ x : ℚ) : ℝ)| := by sorry
