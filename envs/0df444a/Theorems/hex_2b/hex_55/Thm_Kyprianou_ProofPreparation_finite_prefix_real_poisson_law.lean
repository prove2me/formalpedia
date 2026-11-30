-- Prove2me | Theorems.hex_2b.hex_55.Thm_Kyprianou_ProofPreparation_finite_prefix_real_poisson_law
-- name    : Kyprianou.ProofPreparation.finite_prefix_real_poisson_law
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-16T22:30:58.093427+00:00
-- url     : https://prove2.me/theorems/2b559bfc-a85f-48ca-8c63-27218b9910a7
-- title:
--   Kyprianou.ProofPreparation.finite_prefix_real_poisson_law
-- statement:
--   Automatically extracted helper theorem Kyprianou.ProofPreparation.finite_prefix_real_poisson_law from oversized parent candidate 81a258adc97c4344f640c13016c61161d02554f5de4b4ab7ab8267bce3298d43.
-- source:
--   candidate-decomposition:2004a3aa-1f5c-4edd-8bf7-f67523bab94c:81a258adc97c4344f640c13016c61161d02554f5de4b4ab7ab8267bce3298d43

import Mathlib
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Definitions.hex_5a.hex_63.Def_Kyprianou_Ch02_CompletedPoissonFiltration
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true
open MeasureTheory ProbabilityTheory Filter Complex
open scoped NNReal ENNReal Nat Topology
set_option autoImplicit false

namespace Kyprianou.ProofPreparation
theorem finite_prefix_real_poisson_law
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (rate : Nat -> NNReal) (N : Nat -> Omega -> Nat)
    (hlaw : forall k, P.map (N k) = poissonMeasure (rate k))
    (hind : iIndepFun N P) (n : Nat) :
    P.map (fun w : Omega =>
      (((∑ k ∈ Finset.range (n + 1), N k w) : Nat) : Real)) =
      (poissonMeasure (∑ k ∈ Finset.range (n + 1), rate k)).map
        (Nat.cast : Nat -> Real) := by sorry
end Kyprianou.ProofPreparation
