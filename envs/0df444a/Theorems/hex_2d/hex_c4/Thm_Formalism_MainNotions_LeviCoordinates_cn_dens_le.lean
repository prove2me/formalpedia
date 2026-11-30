-- Prove2me | Theorems.hex_2d.hex_c4.Thm_Formalism_MainNotions_LeviCoordinates_cn_dens_le
-- name    : Formalism.MainNotions.LeviCoordinates.cn_dens_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:32:14.751195+00:00
-- url     : https://prove2.me/theorems/2dc4c618-a996-4eef-ac29-262f6dddc783
-- title:
--   Levi Coordinates: cn dens le
-- statement:
--   The Levi Coordinates construction uses the cn dens le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CnDensNonneg.lean#L103-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CnDensNonneg.lean#L103-L125

import Definitions.hex_f1.hex_33.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CNDefs
import Definitions.hex_de.hex_1c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnDensNonneg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory Finset
open scoped ENNReal

theorem Formalism.MainNotions.LeviCoordinates.cn_dens_le {a : ℕ} (j : Fin a → ℕ) (n0 f : ℕ) {t : Fin a → ℝ} (ht : t ∈ cn_Reg a) :
    cn_dens j n0 f t ≤ ∏ x, t x ^ (2 * j x * n0 * f) := by sorry
