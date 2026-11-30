-- Prove2me | solution 1 for IxMeans.MeansTie.first_gap_vector_anchored
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:38:08.313456+00:00
-- url     : https://prove2.me/submissions/a389f052-8a5b-4016-8a14-30d186869a0d

import Definitions.hex_5e.hex_f0.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_PackedMeans_IndexMeans_MeansPf
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Definitions.hex_1e.hex_3f.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_LeafMeans_MeansTie
import Theorems.hex_8f.hex_fc.Thm_IxMeans_MeansTie_anchored_anchor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open IxMeans IxMeans.MeansTie
namespace IxMeans.MeansTie
theorem _root_.solution (N p A T D : ℕ) (c0 : ℝ) (u : Fin N → ℝ) (h : A < N) :
    firstGapVector N p A T D c0 u ⟨A, h⟩ = 0 := anchored_anchor _ _ h
end IxMeans.MeansTie
