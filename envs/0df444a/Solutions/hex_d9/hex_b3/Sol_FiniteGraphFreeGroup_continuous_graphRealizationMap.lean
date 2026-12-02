-- Prove2me | solution 1 for FiniteGraphFreeGroup.continuous_graphRealizationMap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T14:02:47.419157+00:00
-- url     : https://prove2.me/submissions/462b3245-b406-4ad9-bb36-568e643bdd93

import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Constructions
import Mathlib.Topology.Order
import Definitions.hex_df.hex_c0.Def_FiniteGraphFreeGroup_Proof
import Definitions.hex_2e.hex_e2.Def_FiniteGraphFreeGroup_Realization

set_option autoImplicit true
open Set Function
open CategoryTheory CategoryTheory.SingleObj Quiver
open unitInterval
noncomputable section
universe u
open FiniteGraphFreeGroup
namespace FiniteGraphFreeGroup
theorem _root_.solution {V W : Type u} [Quiver.{u} V]
    [Quiver.{u} W] (F : V ⥤q W) :
    Continuous (graphRealizationMap F) := by
  let f : graphRealizationPre V → graphRealization W :=
    fun x => graphRealizationQuotient (graphRealizationPreMap F x)
  have hcont : Continuous (graphRealizationPreMap F) := by
    apply continuous_sumElim.2
    constructor
    · exact continuous_inl.comp continuous_of_discreteTopology
    · apply continuous_inr.comp
      apply continuous_sigma
      intro e
      change Continuous (fun t : I =>
        (⟨graphDiscreteEdge
            ⟨F.obj (graphEdgeUnderlying e).left,
              F.obj (graphEdgeUnderlying e).right,
              F.map (graphEdgeUnderlying e).hom⟩, t⟩ :
          Σ _e : WithDiscreteTopology (Quiver.Total W), I))
      exact (continuous_sigmaMk (i := graphDiscreteEdge
        ⟨F.obj (graphEdgeUnderlying e).left,
          F.obj (graphEdgeUnderlying e).right,
          F.map (graphEdgeUnderlying e).hom⟩)).comp continuous_id
  have hf : Continuous f := continuous_quotient_mk'.comp hcont
  change Continuous (Quotient.lift f _)
  apply hf.quotient_lift
end FiniteGraphFreeGroup
