-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.measurableEmbedding_upqMat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:44:21.126138+00:00
-- url     : https://prove2.me/submissions/a659c7b3-3abb-4476-acbb-c1aba647ee61

import Definitions.hex_c6.hex_bc.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_OmegaPQ
import Definitions.hex_61.hex_f2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_MeasurableEmbeddingUpqMat
import Theorems.hex_86.hex_7a.Thm_ReciprocityTheory_ChartRestriction_DS_upqT_borel
import Theorems.hex_8b.hex_a1.Thm_ReciprocityTheory_ChartRestriction_DS_isClosedEmbedding_upqMat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory Topology Filter
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ} {P Q : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (e : Fin P ⊕ Fin Q ≃ Fin n) {ε : Fin n → Bool}
    (he1 : ∀ i, ε (e (Sum.inl i)) = true) (he2 : ∀ j, ε (e (Sum.inr j)) = false) :
    @MeasurableEmbedding (Formalism.BasicNotions.UpqT P Q) (Fin n → Fin n → ℂ) _ _ (fun g => upqMat e g) := by
  haveI := upqT_borel P Q
  exact Topology.IsClosedEmbedding.measurableEmbedding (β := Fin n → Fin n → ℂ)
    (isClosedEmbedding_upqMat e he1 he2)
end ReciprocityTheory.ChartRestriction.DS
