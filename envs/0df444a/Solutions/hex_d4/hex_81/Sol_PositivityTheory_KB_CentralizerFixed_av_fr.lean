-- Prove2me | solution 1 for PositivityTheory.KB.CentralizerFixed.av_fr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:48:57.921171+00:00
-- url     : https://prove2.me/submissions/c971a407-36c3-471e-a51d-d10f2d9d6f12

import Definitions.hex_76.hex_88.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CentralPositiveSemidefinite_AvCongr
import Definitions.hex_9c.hex_b9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CentralPositiveSemidefinite_ContinuousOnPullbackCentralScalingSimplexParam
import Theorems.hex_ba.hex_8f.Thm_PositivityTheory_KB_CentralizerFixed_continuous_pullback_centralScaling_line_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open NumberField NumberField.InfinitePlace Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
namespace PositivityTheory.KB.CentralizerFixed
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
section One
variable {q : ℕ} (v : InfinitePlace L → ℝ) (ω : Form (HS L N) q)
variable {v ω}
private theorem pb_pb_apply_eq_pb_mul {q : ℕ} (g k : Gp L N) (ω : Form (HS L N) q) (h : HS L N) :
    pb g (pb k ω) h = pb (k * g) ω h := by
  unfold pb
  ext u
  simp [actL_mul, Function.comp_def]
end One
end PositivityTheory.KB.CentralizerFixed
end
end

set_option autoImplicit false
noncomputable section
open NumberField NumberField.InfinitePlace Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.CentralizerFixed
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
variable {q : ℕ} (v : InfinitePlace L → ℝ) (ω : Form (HS L N) q)
variable {v ω}
namespace PositivityTheory.KB.CentralizerFixed
theorem _root_.solution (F1 : ContinuousOn (fun p : ℝ × HS L N => pb (sc (p.1 • v)) ω p.2) (Set.univ ×ˢ Pos L N))
    (x : Gp L N) : fr (av v ω) x = ∫ τ in (0 : ℝ)..1, fr ω (sc (τ • v) * x) := by
  have hx : actL x (one L N).1 ∈ Pos L N := (x • one L N).2
  have hint := (continuous_pullback_centralScaling_line_apply F1 hx).intervalIntegrable (μ := volume) 0 1
  have e1 : fr (av v ω) x = ContinuousAlternatingMap.compContinuousLinearMapCLM (actL x)
      (∫ τ in (0:ℝ)..1, pb (sc (τ • v)) ω (actL x (one L N).1)) := rfl
  rw [e1, ← ContinuousLinearMap.intervalIntegral_comp_comm _ hint]
  congr 1
  funext τ
  show pb x (pb (sc (τ • v)) ω) (one L N).1 = pb (sc (τ • v) * x) ω (one L N).1
  rw [pb_pb_apply_eq_pb_mul]
end PositivityTheory.KB.CentralizerFixed
