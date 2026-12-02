-- Prove2me | solution 1 for P2M_DeGiorgi_one_le___of_normalized_eef7dfa1951c
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:47:10.9924+00:00
-- url     : https://prove2.me/submissions/daa75dad-2c3c-4dcb-a74f-89086c16d485

import Definitions.hex_c9.hex_ad.Def_DeGiorgi_Supersolutions
import Definitions.hex_03.hex_73.Def_DeGiorgi_Crossover
import Definitions.hex_b6.hex_79.Def_DeGiorgi_Support_MeasureBounds
import Definitions.hex_38.hex_9b.Def_DeGiorgi_WeakHarnack

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
namespace DeGiorgi
theorem _root_.solution
    (A : NormalizedEllipticCoeff d (ball (0 : E) 1)) :
    1 ≤ A.1.Λ := by
  have := A.1.hΛ; rw [A.2] at this; exact this
end DeGiorgi
