-- Prove2me | Theorems.hex_43.hex_fe.Thm_P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_framePair_mul_left_03dec66de96e
-- name    : P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_framePair_mul_left_03dec66de96e
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T14:09:36.529533+00:00
-- url     : https://prove2.me/theorems/43fe31f5-bde2-51a1-9fa2-5c0174b8849d
-- title:
--   P2 M Ground Theory Heights  Theta Iso Frames Chart frame Pair mul left 03dec66de96e: P2 M Ground Theory Heights  Theta Iso Frames Chart frame Pair mul left 03dec66de96e
-- statement:
--   The P2 M Ground Theory Heights  Theta Iso Frames Chart frame Pair mul left 03dec66de96e construction uses the P2 M Ground Theory Heights  Theta Iso Frames Chart frame Pair mul left 03dec66de96e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/EisensteinZeta/AdicFrames/FramePairAddRight.lean#L112-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/EisensteinZeta/AdicFrames/FramePairAddRight.lean#L112-L115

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
variable {H : Matrix ι ι E}

theorem P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_framePair_mul_left_03dec66de96e {q r : ℕ} (X : Matrix ι (Fin p) (R ⊗[K] E)) (d : Matrix (Fin p) (Fin r) (R ⊗[K] E))
    (Y : Matrix ι (Fin q) (R ⊗[K] E)) :
    framePair K E R H (X * d) Y = cT K E R d * framePair K E R H X Y := by sorry

alias «GroundTheory».«Heights₂».«Theta».«IsoFrames».«Chart».«framePair_mul_left» := P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_framePair_mul_left_03dec66de96e
