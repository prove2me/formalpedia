-- Prove2me | solution 1 for DeGiorgi.deGiorgiCutoffTestGeneral_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:23:50.628882+00:00
-- url     : https://prove2.me/submissions/efdf72fa-2625-414c-aa8c-7dd19c15cd57

import Definitions.hex_2c.hex_c7.Def_DeGiorgi_DeGiorgiIteration_CutoffAdmissibility
import Definitions.hex_4f.hex_c3.Def_DeGiorgi_DeGiorgiIteration_Energy
import Theorems.hex_6c.hex_ca.Thm_DeGiorgi_positivePartSub_nonneg


set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
omit [NeZero d]
namespace DeGiorgi
theorem _root_.solution
    {η u : E → ℝ} {k : ℝ}
    (hη_nonneg : ∀ x, 0 ≤ η x) :
    ∀ x, 0 ≤ deGiorgiCutoffTestGeneral η u k x := by
  intro x
  have hpp : 0 ≤ positivePartSub u k x := positivePartSub_nonneg
  exact mul_nonneg (hη_nonneg x) (mul_nonneg (hη_nonneg x) hpp)
end DeGiorgi
