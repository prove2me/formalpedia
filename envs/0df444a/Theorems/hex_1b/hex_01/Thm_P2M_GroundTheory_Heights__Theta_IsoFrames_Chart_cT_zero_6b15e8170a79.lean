-- Prove2me | Theorems.hex_1b.hex_01.Thm_P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_cT_zero_6b15e8170a79
-- name    : P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_cT_zero_6b15e8170a79
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T14:09:18.023618+00:00
-- url     : https://prove2.me/theorems/1b0172d5-d175-5b71-bc21-77c1ff839626
-- title:
--   P2 M Ground Theory Heights  Theta Iso Frames Chart c T zero 6b15e8170a79: P2 M Ground Theory Heights  Theta Iso Frames Chart c T zero 6b15e8170a79
-- statement:
--   The P2 M Ground Theory Heights  Theta Iso Frames Chart c T zero 6b15e8170a79 construction uses the P2 M Ground Theory Heights  Theta Iso Frames Chart c T zero 6b15e8170a79 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/EisensteinZeta/AdicFrames/FramePairAddRight.lean#L59-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/EisensteinZeta/AdicFrames/FramePairAddRight.lean#L59-L60

import Mathlib
import Definitions.hex_7d.hex_0a.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_IsHermitianForExH
import Definitions.hex_66.hex_f3.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_FramePairAddRight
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
open Matrix TensorProduct GroundTheory.Automorphic
noncomputable section
variable {K E : Type*} [Field K] [Field E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {R : Type*} [CommRing R] [Algebra K R]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}
local infixl:70 " ⬝ " => @HMul.hMul _ _ _ instHMulOfFintypeOfMulOfAddCommMonoid

theorem P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_cT_zero_6b15e8170a79 {m n : Type*} : cT K E R (0 : Matrix m n (R ⊗[K] E)) = 0 := by sorry

alias «GroundTheory».«Heights₂».«Theta».«IsoFrames».«Chart».«cT_zero» := P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_cT_zero_6b15e8170a79
