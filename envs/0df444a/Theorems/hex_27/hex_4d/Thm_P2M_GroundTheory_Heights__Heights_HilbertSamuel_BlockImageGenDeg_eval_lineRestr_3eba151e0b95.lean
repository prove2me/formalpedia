-- Prove2me | Theorems.hex_27.hex_4d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageGenDeg_eval_lineRestr_3eba151e0b95
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageGenDeg_eval_lineRestr_3eba151e0b95
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:21:51.925173+00:00
-- url     : https://prove2.me/theorems/274da948-e816-5972-87ab-89893c92624b
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Gen Deg eval line Restr 3eba151e0b95: P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Gen Deg eval line Restr 3eba151e0b95
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Gen Deg eval line Restr 3eba151e0b95 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Gen Deg eval line Restr 3eba151e0b95 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockImageGenDeg.lean#L59-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockImageGenDeg.lean#L59-L67

import Mathlib
import Definitions.hex_7c.hex_04.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockImageGenDeg
import Definitions.hex_95.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsHilbert
import Definitions.hex_6c.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGenericFibreVar
import Definitions.hex_3c.hex_db.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_Statements
import Definitions.hex_ed.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGenFibreHomog
import Definitions.hex_9d.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockImageHilb
import Definitions.hex_2e.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsHeightsirationalHilb
import Definitions.hex_bd.hex_8c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPolySandwich
import Definitions.hex_a0.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockImageGenDeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.BlockImageGenDeg
open GroundTheory.Heights₂.Heights.NumbersDVR (hilbFn mixedDiff diffStep eventualValue intNum)
open fwdDiff

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageGenDeg_eval_lineRestr_3eba151e0b95 {K : Type*} [DecidableEq K] (p : MvPolynomial K ℚ) (k₀ : K) (m : K → ℚ) (t : ℚ) :
    (lineRestr p k₀ m).eval t = MvPolynomial.eval (fun k => if k = k₀ then t else m k) p := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BlockImageGenDeg».«eval_lineRestr» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageGenDeg_eval_lineRestr_3eba151e0b95
