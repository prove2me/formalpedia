-- Prove2me | Theorems.hex_02.hex_b2.Thm_ReciprocityTheory_ChartRestriction_DS_image_expBall
-- name    : ReciprocityTheory.ChartRestriction.DS.image_expBall
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T15:03:57.178501+00:00
-- url     : https://prove2.me/theorems/02b2e40a-f412-5f12-bab0-345942d703f7
-- title:
--   DS: image exp Ball
-- statement:
--   The DS construction uses the image exp Ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarVolumes/MeasurableEmbeddingUpqMat.lean#L286-L310
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarVolumes/MeasurableEmbeddingUpqMat.lean#L286-L310

import Definitions.hex_c6.hex_bc.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_OmegaPQ
import Definitions.hex_61.hex_f2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_MeasurableEmbeddingUpqMat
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

theorem ReciprocityTheory.ChartRestriction.DS.image_expBall (e : Fin P ⊕ Fin Q ≃ Fin n) {ε : Fin n → Bool}
    (he1 : ∀ i, ε (e (Sum.inl i)) = true) (he2 : ∀ j, ε (e (Sum.inr j)) = false) (r : ℝ) :
    upqMat e '' {g : Formalism.BasicNotions.UpqT P Q | ∃ X ∈ Formalism.BasicNotions.ballU P Q r, Formalism.BasicNotions.UpqT.mat g =
        NormedSpace.exp (X : Matrix (Fin P ⊕ Fin Q) (Fin P ⊕ Fin Q) ℂ)} =
      (fun g : UJ ε => toM g) '' expSet {s : GCo ε | gToLie e he1 he2 s ∈ Formalism.BasicNotions.ballU P Q r} := by sorry
