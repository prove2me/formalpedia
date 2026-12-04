-- Prove2me | Theorems.hex_04.hex_7d.Thm_P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_measurable_chartShift_9e9bbb2e1510
-- name    : P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_measurable_chartShift_9e9bbb2e1510
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T15:16:15.481726+00:00
-- url     : https://prove2.me/theorems/047d666e-1e89-5b80-894c-dbd3ac4d0961
-- title:
--   P2 M Ground Theory Heights  Theta Iso Frames Chart measurable chart Shift 9e9bbb2e1510: P2 M Ground Theory Heights  Theta Iso Frames Chart measurable chart Shift 9e9bbb2e1510
-- statement:
--   The P2 M Ground Theory Heights  Theta Iso Frames Chart measurable chart Shift 9e9bbb2e1510 construction uses the P2 M Ground Theory Heights  Theta Iso Frames Chart measurable chart Shift 9e9bbb2e1510 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/EisensteinZeta/AdicFrames/ContinuousFramePairLeft.lean#L161-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/EisensteinZeta/AdicFrames/ContinuousFramePairLeft.lean#L161-L164

import Mathlib
import Definitions.hex_7b.hex_3f.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_Imports
import Definitions.hex_a7.hex_35.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_ContinuousOnChartProjM
import Definitions.hex_66.hex_f3.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_FramePairAddRight
import Definitions.hex_2e.hex_0f.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_InstSecondCountableTopologyFrameSp
import Definitions.hex_b4.hex_e1.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_ContinuousFramePairLeft
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Theta
open GroundTheory.Heights₂.Theta.IsoFrames
open GroundTheory.Heights₂.Theta.IsoFrames.Chart
open MeasureTheory Topology Filter Set Matrix TensorProduct GroundTheory.Automorphic FibreMeasure
noncomputable section
variable {K E : Type*} [Field K] [Field E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {R : Type*} [CommRing R] [Algebra K R] [TopologicalSpace R] [IsTopologicalRing R]
  [LocallyCompactSpace R] [T2Space R] [SecondCountableTopology R]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ} {H : Matrix ι ι E}
attribute [local instance] scTop finite_of_isQuadraticExtension isModuleTopology_tensor
  isTopologicalRing_tensor
local infixl:70 " ⬝ " => @HMul.hMul _ _ _ instHMulOfFintypeOfMulOfAddCommMonoid
variable {Z : Matrix ι (Fin p) (R ⊗[K] E)}
variable (hRu : IsOpen {r : R | IsUnit r}) (hRi : ∀ r : R, IsUnit r → ContinuousAt Ring.inverse r)
include hRu hRi

theorem P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_measurable_chartShift_9e9bbb2e1510 (S : HermSp K E R p) : Measurable (chartShift H Z S) := by sorry

alias «GroundTheory».«Heights₂».«Theta».«IsoFrames».«Chart».«measurable_chartShift» := P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_measurable_chartShift_9e9bbb2e1510
