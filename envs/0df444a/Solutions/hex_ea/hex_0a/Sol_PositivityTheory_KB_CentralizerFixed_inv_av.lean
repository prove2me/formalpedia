-- Prove2me | solution 1 for PositivityTheory.KB.CentralizerFixed.inv_av
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:49:04.535884+00:00
-- url     : https://prove2.me/submissions/47725635-651e-44ff-93a1-3473541770a6

import Definitions.hex_f2.hex_a9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CentralPositiveSemidefinite_TSpan
import Definitions.hex_76.hex_88.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CentralPositiveSemidefinite_AvCongr
import Theorems.hex_0b.hex_39.Thm_PositivityTheory_KB_CentralizerFixed_av_congr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.InfinitePlace Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.CentralizerFixed
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
namespace PositivityTheory.KB.CentralizerFixed
theorem _root_.solution (hA : TAv) {q : ℕ} (v : InfinitePlace L → ℝ) {ω : Form (HS L N) q}
    (hc : ContinuousOn ω (Pos L N)) {g : Gp L N} (hg : ∀ t, sc t * g = g * sc t) (hinv : FInv ω g) :
    FInv (av v ω) g := by
  intro h hh
  have := (hA L N q v ω hc).2.1 g hg h hh
  change pb g (av v ω) h = _
  rw [this]
  exact av_congr v (fun k hk => hinv k hk) h hh
end PositivityTheory.KB.CentralizerFixed
