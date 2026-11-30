-- Prove2me | Theorems.hex_17.hex_a0.Thm_IxMeans_MeansTie_first_gap_vector_difference
-- name    : IxMeans.MeansTie.first_gap_vector_difference
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:33:40.147156+00:00
-- url     : https://prove2.me/theorems/17a02902-465b-5131-862a-9817ad7476a0
-- title:
--   Means Tie: first gap vector difference
-- statement:
--   The Means Tie construction uses the first gap vector difference property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteForms/IndefiniteTree/RealCubicMeans/LeafBounds/LeafMeans/MeansTie.lean#L52-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteForms/IndefiniteTree/RealCubicMeans/LeafBounds/LeafMeans/MeansTie.lean#L52-L59

import Definitions.hex_5e.hex_f0.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_PackedMeans_IndexMeans_MeansPf
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Definitions.hex_1e.hex_3f.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_LeafMeans_MeansTie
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

theorem IxMeans.MeansTie.first_gap_vector_difference (N p A T D : ℕ) (c0 : ℝ) (u : Fin N → ℝ) (k : ℕ) (h : k + 1 < N) :
    firstGapVector N p A T D c0 u ⟨k, by omega⟩ - firstGapVector N p A T D c0 u ⟨k + 1, h⟩ =
      ((⌊((u ⟨k, by omega⟩ - c0 * de N p ⟨k, by omega⟩ - kap N p ⟨k, by omega⟩) -
          (u ⟨k + 1, h⟩ - c0 * de N p ⟨k + 1, h⟩ - kap N p ⟨k + 1, h⟩)) / ((T : ℝ) + D + 1)⌋ : ℤ) : ℝ) := by sorry
