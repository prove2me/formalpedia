-- Prove2me | Theorems.hex_29.hex_88.Thm_GlobalTheory_OmTwist_om_mul
-- name    : GlobalTheory.OmTwist.om_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:48:41.958904+00:00
-- url     : https://prove2.me/theorems/2988810f-f7e9-5230-aa03-14c0924e9a7b
-- title:
--   Om Twist: om mul
-- statement:
--   The Om Twist construction uses the om mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/OmQuotientTwistDet.lean#L12-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/OmQuotientTwistDet.lean#L12-L19

import Mathlib
import Definitions.hex_be.hex_6a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweDualityGL_c4f3064dc8a43034
import Definitions.hex_b0.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OmQuotientTwistDet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThetaGL
open scoped TensorProduct
open GlobalTheory GlobalTheory.OmTwist
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.OmTwist.om_mul {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] (μ χ : kˣ →* ℂˣ)
    (g : GL a k) (h : GL b k) (Φ : Matrix b a k → ℂ) :
    om (μ * χ) g h Φ =
      (((χ (Matrix.GeneralLinearGroup.det g)) * (χ (Matrix.GeneralLinearGroup.det h))⁻¹ : ℂˣ) : ℂ) •
        om μ g h Φ := by sorry
