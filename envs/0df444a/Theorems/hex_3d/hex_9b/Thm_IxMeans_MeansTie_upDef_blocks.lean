-- Prove2me | Theorems.hex_3d.hex_9b.Thm_IxMeans_MeansTie_upDef_blocks
-- name    : IxMeans.MeansTie.upDef_blocks
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:35:03.563151+00:00
-- url     : https://prove2.me/theorems/3d9b4b51-1e12-5a1b-9c6f-8d6f3442dfb2
-- title:
--   Means Tie: up Def blocks
-- statement:
--   The Means Tie construction uses the up Def blocks property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteForms/IndefiniteTree/RealCubicMeans/LeafBounds/LeafMeans/MeansTie.lean#L64-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteForms/IndefiniteTree/RealCubicMeans/LeafBounds/LeafMeans/MeansTie.lean#L64-L67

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

theorem IxMeans.MeansTie.upDef_blocks (N p A T D : ℕ) (c0 : ℝ) (u : Fin N → ℝ) (i : Fin N) :
    upDef N p A T D c0 u i = firstGapVector N p A T D c0 u i + if (i : ℕ) < p then 0 else 3 * N := by sorry
