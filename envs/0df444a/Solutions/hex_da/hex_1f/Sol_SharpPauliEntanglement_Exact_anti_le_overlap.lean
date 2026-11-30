-- Prove2me | solution 1 for SharpPauliEntanglement.Exact.anti_le_overlap
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:22:48.83144+00:00
-- url     : https://prove2.me/submissions/9b1d0134-5450-43c7-82b7-13e93dde7a17

import Definitions.hex_1a.hex_a1.Def_SharpPauliEntanglement_Exact_PauliLib2
set_option autoImplicit false
noncomputable section
attribute [local instance] Classical.decEq Classical.propDecidable
open scoped BigOperators
open SharpPauliEntanglement.Exact
theorem solution {n m : ℕ} (H : PauliHamiltonian (Fin n) (Fin m)) :
    antiGraph H ≤ overlapGraph H :=
  antiGraph_le_overlapGraph H
