-- Prove2me | solution 1 for BourgainUnion.Euclidean.lemma_3_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T18:34:49.632194+00:00
-- url     : https://prove2.me/submissions/384ea844-9ee9-43f0-a479-c1f89047dc3f

import Mathlib
import Definitions.hex_45.hex_59.Def_BourgainUnion_Euclidean_EmbeddingModel
import Theorems.hex_69.hex_3e.Thm_BourgainUnion_Euclidean_Route_terminal_of_extension

set_option autoImplicit false
open scoped BigOperators ENNReal
noncomputable section
open BourgainUnion.Euclidean

theorem solution {X : Type*} [MetricSpace X] [Fintype X]
    (V : Set X) (hV : V.Nonempty) (D : ℝ) (hD : 1 ≤ D)
    (φ F : X → H2)
    (hnoncontract : ∀ x ∈ V, ∀ y ∈ V, dist x y ≤ dist (φ x) (φ y))
    (hextend : Set.EqOn F φ V) (hF : LipOn D F Set.univ) :
    ∃ g : X → H2, Terminal V (3*Real.sqrt 2*D) g :=
  Route.terminal_of_extension V hV D hD φ F hnoncontract hextend hF
