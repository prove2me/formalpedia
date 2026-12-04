-- Prove2me | Theorems.hex_16.hex_0e.Thm_Formalism_IndefR_DiscreteSeriesPlaces_gap_minus
-- name    : Formalism.IndefR.DiscreteSeriesPlaces.gap_minus
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T21:57:32.658278+00:00
-- url     : https://prove2.me/theorems/160ec1d0-23a4-5e0c-800c-fcd5ca7427c4
-- title:
--   Discrete Series Places: gap minus
-- statement:
--   The Discrete Series Places construction uses the gap minus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DiscreteSeriesParameterPos.lean#L30-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DiscreteSeriesParameterPos.lean#L30-L59

import Definitions.hex_0f.hex_cd.Def_Formalism_LocalToGlobal_IndefiniteReal_DiscreteSeriesPlaces
import Definitions.hex_12.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_MultGood
import Definitions.hex_85.hex_4c.Def_Formalism_LocalRingCardinality_HeightBoundGeFourthPowerRank
import Definitions.hex_c4.hex_da.Def_Formalism_LocalRingCardinality_PosOfIsomEmb
import Definitions.hex_80.hex_99.Def_Formalism_SharpRestriction_Divisibility_FunctionModelRallisFromInputs
import Mathlib
import Definitions.hex_bd.hex_9c.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLw
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_1a.hex_66.Def_Formalism_LocalToGlobal_IndefiniteReal_DiscreteSeriesParameterPos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.NTheta Formalism.IndefR.Mult Matrix
open Formalism Formalism.IndefR Formalism.IndefR.DiscreteSeriesPlaces
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.IndefR.DiscreteSeriesPlaces.gap_minus {R : Ranks} (hc : HCParam R) (h : ℝ)
    (hb : ∀ (j j' : ℕ) (hj : j < R.m) (hj' : j' < R.m), j' = j + 1 → h ≤ ((hc.b ⟨j', hj'⟩ - hc.b ⟨j, hj⟩ : ℚ) : ℝ))
    (c d : ℕ) (hcr : c < R.r) (hdr : d < R.r) (hcs : sgA R c = false) (hdc : d ≠ c) :
    h ≤ |((lamAt hc d : ℚ) : ℝ) - ((lamAt hc c : ℚ) : ℝ)| := by sorry
