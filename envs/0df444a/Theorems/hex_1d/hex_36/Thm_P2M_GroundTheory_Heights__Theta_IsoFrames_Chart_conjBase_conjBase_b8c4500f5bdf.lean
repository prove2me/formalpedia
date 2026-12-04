-- Prove2me | Theorems.hex_1d.hex_36.Thm_P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_conjBase_conjBase_b8c4500f5bdf
-- name    : P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_conjBase_conjBase_b8c4500f5bdf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T14:10:04.397333+00:00
-- url     : https://prove2.me/theorems/1d361718-d99e-5535-94f1-ef8341590fae
-- title:
--   P2 M Ground Theory Heights  Theta Iso Frames Chart conj Base conj Base b8c4500f5bdf: P2 M Ground Theory Heights  Theta Iso Frames Chart conj Base conj Base b8c4500f5bdf
-- statement:
--   The P2 M Ground Theory Heights  Theta Iso Frames Chart conj Base conj Base b8c4500f5bdf construction uses the P2 M Ground Theory Heights  Theta Iso Frames Chart conj Base conj Base b8c4500f5bdf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/EisensteinZeta/AdicFrames/FramePairAddRight.lean#L27-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/EisensteinZeta/AdicFrames/FramePairAddRight.lean#L27-L31

import Mathlib
import Definitions.hex_7d.hex_0a.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_IsHermitianForExH
import Definitions.hex_66.hex_f3.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_FramePairAddRight
import Theorems.hex_44.hex_b2.Thm_GroundTheory_Automorphic_Anisotropic_conjBase_conjBase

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

theorem P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_conjBase_conjBase_b8c4500f5bdf (z : (R ⊗[K] E)) : conjBase K E R (conjBase K E R z) = z := by sorry

alias «GroundTheory».«Heights₂».«Theta».«IsoFrames».«Chart».«conjBase_conjBase» := P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_conjBase_conjBase_b8c4500f5bdf
