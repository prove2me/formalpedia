-- Prove2me | solution 1 for NRR.EMP.normalizedWeight_unique
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:30:16.619692+00:00
-- url     : https://prove2.me/submissions/83b25f30-7f60-48bb-8978-c1d17d4976a1

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_a3.hex_b8.Def_NRR_EMP_EqualAreaWeights
import Definitions.hex_c0.hex_1b.Def_NRR_EMP_EqualAreaWeightsUniqueness
import Definitions.hex_d9.hex_19.Def_NRR_EMP_NormalizedWeights
import Definitions.hex_5b.hex_c0.Def_NRR_EMP_NormalizedWeightSelection
import Theorems.hex_4f.hex_ca.Thm_NRR_EMP_normalizedWeight_isEqualArea
import Theorems.hex_4f.hex_53.Thm_NRR_EMP_normalizedWeight_normalized
import Theorems.hex_f3.hex_99.Thm_NRR_EMP_equalArea_weights_unique_normalized


set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open NRR
variable {n : ℕ}
namespace NRR
namespace EMP
theorem _root_.solution
    (K : Geometry.ConvexBody Plane) (s : Fin n → Plane)
    (hn : 0 < n) (hs : Function.Injective s)
    {w : Fin n → ℝ}
    (hw : EMP.IsEqualAreaWeight K s w)
    (hnorm : EMP.WeightNormalized w) :
    w = EMP.normalizedWeight K s hn hs :=
  EMP.equalArea_weights_unique_normalized K s hn hs hw
    (EMP.normalizedWeight_isEqualArea K s hn hs) hnorm
    (EMP.normalizedWeight_normalized K s hn hs)
end EMP
end NRR
