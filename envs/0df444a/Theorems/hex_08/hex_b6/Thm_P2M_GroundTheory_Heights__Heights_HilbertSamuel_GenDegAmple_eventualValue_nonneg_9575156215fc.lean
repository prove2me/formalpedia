-- Prove2me | Theorems.hex_08.hex_b6.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenDegAmple_eventualValue_nonneg_9575156215fc
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenDegAmple_eventualValue_nonneg_9575156215fc
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T00:05:36.046173+00:00
-- url     : https://prove2.me/theorems/08b6c84d-6407-5a45-bdda-4b5a3985618e
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Deg Ample eventual Value nonneg 9575156215fc: P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Deg Ample eventual Value nonneg 9575156215fc
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Deg Ample eventual Value nonneg 9575156215fc construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Deg Ample eventual Value nonneg 9575156215fc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenDegAmple.lean#L26-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenDegAmple.lean#L26-L33

import Mathlib
import Definitions.hex_f9.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGenDegAmple
import Definitions.hex_6c.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGenericFibreVar
import Definitions.hex_07.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsMultiDegreePositive
import Definitions.hex_99.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenDegTwist
import Definitions.hex_5f.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PIntersectionRecursion
import Definitions.hex_8f.hex_68.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenDegAmple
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I1
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.GenDegAmple
open GroundTheory.Heights₂.Heights.NumbersDVR

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenDegAmple_eventualValue_nonneg_9575156215fc {K : Type} [Fintype K] (f : (K → ℤ) → ℤ) (hf : ∀ m, 0 ≤ f m) :
    0 ≤ eventualValue f := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GenDegAmple».«eventualValue_nonneg» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenDegAmple_eventualValue_nonneg_9575156215fc
