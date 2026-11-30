-- Prove2me | solution 1 for GlobalTheory.FrameIndep.trace_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:27:55.932712+00:00
-- url     : https://prove2.me/submissions/8b35ea92-6daf-463c-bc45-19e289a7acb1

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
namespace GlobalTheory.FrameIndep
theorem _root_.solution {r : ℕ} {k l Y : Matrix (Fin r) (Fin r) ℂ} (hlk : l * k = 1) :
    (k * Y * l).trace = Y.trace := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hlk, Matrix.one_mul]
end GlobalTheory.FrameIndep
