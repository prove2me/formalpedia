-- Prove2me | Theorems.hex_34.hex_89.Thm_P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_chartShift_add_iso_0de9667c7f4b
-- name    : P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_chartShift_add_iso_0de9667c7f4b
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T15:16:17.262039+00:00
-- url     : https://prove2.me/theorems/3489865a-8129-5296-9017-4cf525c2f89e
-- title:
--   P2 M Ground Theory Heights  Theta Iso Frames Chart chart Shift add iso 0de9667c7f4b: P2 M Ground Theory Heights  Theta Iso Frames Chart chart Shift add iso 0de9667c7f4b
-- statement:
--   The P2 M Ground Theory Heights  Theta Iso Frames Chart chart Shift add iso 0de9667c7f4b construction uses the P2 M Ground Theory Heights  Theta Iso Frames Chart chart Shift add iso 0de9667c7f4b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/EisensteinZeta/AdicFrames/ContinuousFramePairLeft.lean#L130-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/EisensteinZeta/AdicFrames/ContinuousFramePairLeft.lean#L130-L143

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

theorem P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_chartShift_add_iso_0de9667c7f4b (hZ : gram K E R H Z = 0) (S : HermSp K E R p) (X : FrameSp K E R ι p)
    (d : FrameSp K E R (Fin p) p) :
    chartShift H Z S (ofM (toM X + Z ⬝ toM d)) = chartShift H Z S X := by sorry

alias «GroundTheory».«Heights₂».«Theta».«IsoFrames».«Chart».«chartShift_add_iso» := P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_chartShift_add_iso_0de9667c7f4b
