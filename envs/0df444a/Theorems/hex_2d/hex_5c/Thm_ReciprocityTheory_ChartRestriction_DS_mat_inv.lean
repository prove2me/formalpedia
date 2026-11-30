-- Prove2me | Theorems.hex_2d.hex_5c.Thm_ReciprocityTheory_ChartRestriction_DS_mat_inv
-- name    : ReciprocityTheory.ChartRestriction.DS.mat_inv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T15:03:02.845292+00:00
-- url     : https://prove2.me/theorems/2d5c5174-3b0d-57e4-81db-1082356df574
-- title:
--   DS: mat inv
-- statement:
--   The DS construction uses the mat inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarVolumes/MeasurableEmbeddingUpqMat.lean#L191-L200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarVolumes/MeasurableEmbeddingUpqMat.lean#L191-L200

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

theorem ReciprocityTheory.ChartRestriction.DS.mat_inv (g : Formalism.BasicNotions.UpqT P Q) :
    ((((show Formalism.UG.Upq P Q from g) : GL (Fin P ⊕ Fin Q) ℂ)⁻¹ : GL (Fin P ⊕ Fin Q) ℂ) :
      Matrix (Fin P ⊕ Fin Q) (Fin P ⊕ Fin Q) ℂ) =
      Formalism.UG.Jpq P Q * (Formalism.BasicNotions.UpqT.mat g)ᴴ * Formalism.UG.Jpq P Q := by sorry
