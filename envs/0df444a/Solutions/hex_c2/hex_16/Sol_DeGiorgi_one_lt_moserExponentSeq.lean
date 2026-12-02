-- Prove2me | solution 1 for DeGiorgi.one_lt_moserExponentSeq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T19:42:57.142157+00:00
-- url     : https://prove2.me/submissions/94612dee-8fa5-4e88-8072-52523486ffbb

import Definitions.hex_4a.hex_ed.Def_DeGiorgi_MoserIteration_Constants
import Definitions.hex_bd.hex_92.Def_DeGiorgi_MoserIteration_Sequences
import Theorems.hex_0f.hex_45.Thm_DeGiorgi_moserExponentSeq_ge_initial

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
namespace DeGiorgi
theorem _root_.solution (hd : 2 < (d : ℝ)) {p₀ : ℝ} (hp₀ : 1 < p₀) (n : ℕ) :
    1 < moserExponentSeq d p₀ n := by
  have hp₀_nonneg : 0 ≤ p₀ := by linarith
  have hp_ge :
      p₀ ≤ moserExponentSeq d p₀ n :=
    moserExponentSeq_ge_initial (d := d) hd hp₀_nonneg n
  linarith
end DeGiorgi
