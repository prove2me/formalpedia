-- Prove2me | Theorems.hex_08.hex_36.Thm_GlobalTheory_FrameIndep_inner_theta
-- name    : GlobalTheory.FrameIndep.inner_theta
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:23:56.279682+00:00
-- url     : https://prove2.me/theorems/0836ca60-a170-5e26-9b62-148423807d21
-- title:
--   Frame Indep: inner theta
-- statement:
--   The Frame Indep construction uses the inner theta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RiemannianHaarIndependentOfOrthonormalFrame.lean#L139-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RiemannianHaarIndependentOfOrthonormalFrame.lean#L139-L168

import Mathlib
import Definitions.hex_26.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InstMeasurableSpaceRealSU
import Definitions.hex_e1.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RiemannianHaarIndependentOfOrthonormalFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FrameIndep
open NumberField MeasureTheory Matrix GlobalTheory.SUVol ReciprocityTheory.ChartRestriction.G.FD
open scoped InnerProductSpace ComplexConjugate

theorem GlobalTheory.FrameIndep.inner_theta {ι : Type} [Fintype ι] {r : ℕ} (d : Fin r → ℝ) (hd : ∀ a, d a * d a = 1) (Y Z : WW ι r)
    (hY : ∀ t, IsSkew (Matrix.diagonal fun a => (d a : ℂ)) (blk Y t)) :
    ⟪cjW (fun _ => Matrix.diagonal fun a => (d a : ℂ)) (fun _ => Matrix.diagonal fun a => (d a : ℂ)) Y, Z⟫_ℝ =
      -(∑ t, (blk Y t * blk Z t).trace).re := by sorry
