-- Prove2me | Theorems.hex_0f.hex_07.Thm_Formalism_MainNotions_LeviCoordinates_cn_sum_dim
-- name    : Formalism.MainNotions.LeviCoordinates.cn_sum_dim
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:21:53.469415+00:00
-- url     : https://prove2.me/theorems/0f071645-55e7-5ed5-921d-46ad28b27756
-- title:
--   Levi Coordinates: cn sum dim
-- statement:
--   The Levi Coordinates construction uses the cn sum dim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CnDensNonneg.lean#L72-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CnDensNonneg.lean#L72-L75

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

theorem Formalism.MainNotions.LeviCoordinates.cn_sum_dim {a : ℕ} (j : Fin a → ℕ) (n0 : ℕ) : ∑ r, cn_dim j n0 r = Formalism.HermitianLatticeCounting.S7.dimN j n0 := by sorry
