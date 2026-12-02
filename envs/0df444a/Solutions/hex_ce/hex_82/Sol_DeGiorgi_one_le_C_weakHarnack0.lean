-- Prove2me | solution 1 for DeGiorgi.one_le_C_weakHarnack0
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:54:40.159374+00:00
-- url     : https://prove2.me/submissions/a7ffdbc5-fd8d-49ce-b1f2-70acafad0035

import Definitions.hex_52.hex_de.Def_DeGiorgi_MoserIteration_CutoffPrep_PreEstimate
import Mathlib.Topology.MetricSpace.Thickening
import Definitions.hex_ff.hex_8c.Def_DeGiorgi_MoserIteration_Iteration
import Theorems.hex_da.hex_82.Thm_DeGiorgi_C_Moser_le_C_weakHarnack0
import Theorems.hex_ff.hex_e5.Thm_DeGiorgi_one_le_C_Moser


set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
namespace DeGiorgi
theorem _root_.solution :
    1 ≤ C_weakHarnack0 d := by
  exact (one_le_C_Moser (d := d)).trans (C_Moser_le_C_weakHarnack0 (d := d))
end DeGiorgi
