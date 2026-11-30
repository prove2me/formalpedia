-- Prove2me | Theorems.hex_1f.hex_8d.Thm_Formalism_MainNotions_LeviCoordinates_cn_int_tau
-- name    : Formalism.MainNotions.LeviCoordinates.cn_int_tau
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T12:51:59.148596+00:00
-- url     : https://prove2.me/theorems/1f8dbc1a-65e1-5c4d-a146-00970a05ccd4
-- title:
--   Levi Coordinates: cn int tau
-- statement:
--   The Levi Coordinates construction uses the cn int tau property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CnDensNonneg.lean#L28-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CnDensNonneg.lean#L28-L42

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

theorem Formalism.MainNotions.LeviCoordinates.cn_int_tau (f j n0 : ℕ) (hf : 1 ≤ f) (hj : 1 ≤ j) (hn : 1 ≤ n0) :
    Integrable ((Set.Ioo (0 : ℝ) (1 / 2)).indicator fun t : ℝ => t ^ (2 * j * n0 * f) * (2 * (f : ℝ) * j / t)) ∧
      ∫ t, (Set.Ioo (0 : ℝ) (1 / 2)).indicator (fun t : ℝ => t ^ (2 * j * n0 * f) * (2 * (f : ℝ) * j / t)) t =
        (1 / 2) ^ (2 * j * n0 * f) / (n0 : ℝ) := by sorry
