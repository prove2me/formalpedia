-- Prove2me | Theorems.hex_1b.hex_fc.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_cycEval_sub_fun_d2f85cf7bd19
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_cycEval_sub_fun_d2f85cf7bd19
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:53:57.683956+00:00
-- url     : https://prove2.me/theorems/1bfc72a8-8169-5653-b0a9-52465180672c
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR cyc Eval sub fun d2f85cf7bd19: P2 M Ground Theory Heights  Heights Numbers DVR cyc Eval sub fun d2f85cf7bd19
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR cyc Eval sub fun d2f85cf7bd19 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR cyc Eval sub fun d2f85cf7bd19 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreFlagCutTools.lean#L254-L258
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreFlagCutTools.lean#L254-L258

import Mathlib
import Definitions.hex_fd.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsSegreFlagCut
import Definitions.hex_60.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PGenericProjClosureDivisor
import Definitions.hex_34.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PPairCocycle
import Definitions.hex_48.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PPairNumSectionCut
import Definitions.hex_13.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreFlagCutTools
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial GenericProjClosureDivisor
noncomputable section
variable {K : Type} [DecidableEq K] {ι : K → Type} {O : Type} [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O]

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_cycEval_sub_fun_d2f85cf7bd19 (n₁ n₂ Z : Ideal (MRing ι O) → ℤ) (hZ : (Function.support Z).Finite) :
    cycEval (fun W => n₁ W - n₂ W) Z = cycEval n₁ Z - cycEval n₂ Z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«cycEval_sub_fun» := P2M_GroundTheory_Heights__Heights_NumbersDVR_cycEval_sub_fun_d2f85cf7bd19
