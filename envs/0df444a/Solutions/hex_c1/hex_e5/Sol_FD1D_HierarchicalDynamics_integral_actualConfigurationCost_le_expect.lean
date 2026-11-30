-- Prove2me | solution 1 for FD1D.HierarchicalDynamics.integral_actualConfigurationCost_le_expect
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T12:53:50.932126+00:00
-- url     : https://prove2.me/submissions/78de7a96-5fa9-4302-8040-ad9671e98965

import Definitions.hex_2f.hex_63.Def_FD1D_FinalArithmetic
import Definitions.hex_77.hex_b8.Def_FD1D_InvariantTransport
import Definitions.hex_1c.hex_53.Def_FD1D_Realization
import Definitions.hex_3f.hex_88.Def_FD1D_MeasureBridge
import Theorems.hex_ea.hex_e6.Thm_FD1D_FiniteLaw_integral_le_expect_of_map_eq
import Theorems.hex_ae.hex_3a.Thm_FD1D_HierarchicalDynamics_stateActualCost_pointwise


set_option autoImplicit true
open FD1D
noncomputable section
open MeasureTheory
open ProbabilityTheory
open scoped BigOperators ENNReal
open FD1D.HierarchicalDynamics
variable {L m : ℕ}
namespace FD1D.HierarchicalDynamics
theorem _root_.solution
    {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace (InventoryState (DyadicNode L) m)]
    [MeasurableSingletonClass (InventoryState (DyadicNode L) m)]
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (P : Measure Ω)
    (μ : FiniteLaw (InventoryState (DyadicNode L) m))
    (C : Ω → SupplyConfiguration L m)
    (hstate : AEMeasurable (fun ω => (C ω).countState) P)
    (hcost : Integrable (fun ω => actualConfigurationCost a hm (C ω)) P)
    (hmap :
      Measure.map (fun ω => (C ω).countState) P = μ.toMeasure) :
    ∫ ω, actualConfigurationCost a hm (C ω) ∂P ≤
      μ.expect (fun x =>
        1 / ((2 ^ L : ℕ) : ℝ) +
          cdfTransportArea
            (haarCombination (haarNodeLeft (L := L))
              (haarNodeWidth (L := L))
              (stateHaarCoefficient a x))) := by
  apply FiniteLaw.integral_le_expect_of_map_eq P μ
    (fun ω => (C ω).countState)
    (fun ω => actualConfigurationCost a hm (C ω))
    (fun x =>
      1 / ((2 ^ L : ℕ) : ℝ) +
        cdfTransportArea
          (haarCombination (haarNodeLeft (L := L))
            (haarNodeWidth (L := L))
            (stateHaarCoefficient a x)))
    hstate hcost
  · filter_upwards with ω
    exact stateActualCost_pointwise a ha hm (C ω)
      (SupplyConfiguration.canonicalFallback hm)
  · exact hmap
end FD1D.HierarchicalDynamics
