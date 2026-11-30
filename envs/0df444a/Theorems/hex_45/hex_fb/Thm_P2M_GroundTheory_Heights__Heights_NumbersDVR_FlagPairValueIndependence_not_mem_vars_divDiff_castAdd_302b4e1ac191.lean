-- Prove2me | Theorems.hex_45.hex_fb.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_FlagPairValueIndependence_not_mem_vars_divDiff_castAdd_302b4e1ac191
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_FlagPairValueIndependence_not_mem_vars_divDiff_castAdd_302b4e1ac191
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:50:02.160627+00:00
-- url     : https://prove2.me/theorems/45fbb20e-d6ba-5e79-8bf5-97408f1f4ffa
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR Flag Pair Value Independence not mem vars div Diff cast Add 302b4e1ac191: P2 M Ground Theory Heights  Heights Numbers DVR Flag Pair Value Independence n
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR Flag Pair Value Independence not mem vars div Diff cast Add 302b4e1ac191 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR Flag Pair Value Independence not mem vars div Diff cast Add 302b4e1ac191 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PTwinFlagPairValueIndep.lean#L33-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PTwinFlagPairValueIndep.lean#L33-L64

import Mathlib
import Definitions.hex_9a.hex_a3.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ImportsBisLast
import Definitions.hex_71.hex_48.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ImportsTerAlt
import Definitions.hex_5a.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ImportsBisFurther
import Definitions.hex_8a.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinPlainPolyPairNum
import Definitions.hex_c2.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinFlagPairValueIndep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial
open GroundTheory.Heights₂.Heights.NumbersDVR.FlagPairValueIndependence

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_FlagPairValueIndependence_not_mem_vars_divDiff_castAdd_302b4e1ac191 {N r : ℕ} (i : Fin N) (j : Fin r) (G : MvPolynomial (Fin N) ℤ)
    (Q : MvPolynomial (Fin r) ℤ) :
    Fin.natAdd (N + r) (Fin.natAdd N j) ∉ (IndefiniteRowSideFullHecke.NumbersDVR.Bundles.divDiff (Fin.castAdd r i)
      (rename (Fin.castAdd r) G * rename (Fin.natAdd N) Q)).vars := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«FlagPairValueIndependence».«not_mem_vars_divDiff_castAdd» := P2M_GroundTheory_Heights__Heights_NumbersDVR_FlagPairValueIndependence_not_mem_vars_divDiff_castAdd_302b4e1ac191
