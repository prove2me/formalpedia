-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.kdRe_mp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T15:30:39.576416+00:00
-- url     : https://prove2.me/submissions/c353cb28-1772-49dc-8710-962a4bb91924

import Definitions.hex_d3.hex_76.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_KDensA
import Definitions.hex_eb.hex_f1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_KDensB
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open Finset Matrix MeasureTheory
namespace ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}
private lemma measurePreserving_prodAssoc_volume {X Y Z : Type*} [MeasureSpace X] [MeasureSpace Y] [MeasureSpace Z]
    [SigmaFinite (volume : Measure X)] [SigmaFinite (volume : Measure Y)]
    [SigmaFinite (volume : Measure Z)] :
    MeasurePreserving (MeasurableEquiv.prodAssoc : (X × Y) × Z ≃ᵐ X × Y × Z) volume volume :=
  measurePreserving_prodAssoc volume volume volume
private lemma measurePreserving_prodComm_volume {X Y : Type*} [MeasureSpace X] [MeasureSpace Y]
    [SigmaFinite (volume : Measure X)] [SigmaFinite (volume : Measure Y)] :
    MeasurePreserving (MeasurableEquiv.prodComm : X × Y ≃ᵐ Y × X) volume volume :=
  Measure.measurePreserving_swap
section KDChart
open Set Topology
variable {N : ℕ}
section KDCont
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
end KDCont
end KDChart
end ReciprocityTheory.ChartRestriction.DS
end
end

set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution {α β γ δ : Type*} [MeasureSpace α] [MeasureSpace β] [MeasureSpace γ] [MeasureSpace δ]
    [SigmaFinite (volume : Measure α)] [SigmaFinite (volume : Measure β)] [SigmaFinite (volume : Measure γ)]
    [SigmaFinite (volume : Measure δ)] : MeasurePreserving (kdRe α β γ δ) volume volume := by
  unfold kdRe
  exact (MeasurePreserving.symm _ measurePreserving_prodAssoc_volume).comp
    (((MeasurePreserving.id volume).prod
      (measurePreserving_prodAssoc_volume.comp ((measurePreserving_prodComm_volume.prod (MeasurePreserving.id volume)).comp
        (MeasurePreserving.symm _ measurePreserving_prodAssoc_volume)))).comp measurePreserving_prodAssoc_volume)
end ReciprocityTheory.ChartRestriction.DS
