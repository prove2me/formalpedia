-- Prove2me | Theorems.hex_04.hex_e5.Thm_Formalism_MainNotions_LeviCoordinates_cn_two_qq
-- name    : Formalism.MainNotions.LeviCoordinates.cn_two_qq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:52:27.594612+00:00
-- url     : https://prove2.me/theorems/04e5e0d8-1328-5f7a-9e80-465578708bfd
-- title:
--   Levi Coordinates: cn two qq
-- statement:
--   The Levi Coordinates construction uses the cn two qq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CnTwoPowMul.lean#L21-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CnTwoPowMul.lean#L21-L25

import Definitions.hex_3b.hex_19.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnOneLtRd
import Definitions.hex_f0.hex_b2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CndRefine
import Definitions.hex_c0.hex_f4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnTwoPowMul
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
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma

theorem Formalism.MainNotions.LeviCoordinates.cn_two_qq (X : CData) {n₀ : ℕ} {A : ℝ} (hX : X.HypB n₀ A) (hn : 5 ≤ X.I.n) : 2 * X.qq + 1 ≤ X.I.n := by sorry
