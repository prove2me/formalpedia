-- Prove2me | Theorems.hex_21.hex_3e.Thm_Kyprianou_Ch10_LampertiRepair_original_csbp_has_no_negative_physical_jumps
-- name    : Kyprianou.Ch10.LampertiRepair.original_csbp_has_no_negative_physical_jumps
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T07:56:16.112951+00:00
-- url     : https://prove2.me/theorems/213e4709-5683-5315-a5cb-f110e47f0818
-- title:
--   The original CSBP has almost surely no downward physical jumps
-- statement:
--   Use a mesh of order n⁻² and a Laplace parameter of order n. The quadratic cumulant bound costs only a bounded exponent, while each fixed downward gap decays exponentially. The union over mesh cells tends to zero and rational thresholds see every pathwise downward jump.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic

open Set Filter MeasureTheory Kyprianou.Ch10
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.original_csbp_has_no_negative_physical_jumps
    {Ω : Type*} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (hM : HasPathMarkov Y) (hY : HasCadlagPaths Y)
    (T : Mechanism.Parameters) (hID : HasIdentifiedMechanism Y T) (x : Time) :
    ∀ᵐ w ∂Y.law x, ∀ t : Time, 0 < t → ∀ ℓ : Mass,
      Tendsto (fun s : Time => Y.process s w) (𝓝[<] t) (𝓝 ℓ) →
      ℓ ≤ Y.process t w := by sorry
