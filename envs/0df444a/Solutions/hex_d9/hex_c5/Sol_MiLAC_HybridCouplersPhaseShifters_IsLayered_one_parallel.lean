-- Prove2me | solution 1 for MiLAC.HybridCouplersPhaseShifters.IsLayered.one_parallel
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-20T22:46:02.256189+00:00
-- url     : https://prove2.me/submissions/1dd976ce-f47c-4ea9-a802-69ce5e05e098

module
public import Definitions.hex_aa.hex_94.Def_LeanPool_MicrowaveNetworks_Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Definitions.hex_7c.hex_28.Def_LeanPool_MicrowaveNetworks_HybridCouplersPhaseShifters
public import Theorems.hex_a1.hex_22.Thm_MiLAC_HybridCouplersPhaseShifters_parallel_swap
public import Theorems.hex_14.hex_32.Thm_MiLAC_HybridCouplersPhaseShifters_IsLayered_of_netEquiv
public import Theorems.hex_c6.hex_b2.Thm_MiLAC_HybridCouplersPhaseShifters_IsLayered_parallel_one

set_option autoImplicit true
@[expose] public section
public section
open MiLAC MiLAC.HybridCouplersPhaseShifters
namespace MiLAC.HybridCouplersPhaseShifters
namespace IsLayered
theorem _root_.solution {n : ℕ} {S : Network n}
    (hS : IsLayered S) (m : ℕ) : IsLayered (parallel (1 : Network m) S) :=
  IsLayered.of_netEquiv (X := ⟨m + n, parallel (1 : Network m) S⟩)
    (parallel_swap _ _) (hS.parallel_one m)
end IsLayered
end MiLAC.HybridCouplersPhaseShifters
