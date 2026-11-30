-- Prove2me | Theorems.hex_3b.hex_e2.Thm_IxMeans_MeansTie_anchored_gap
-- name    : IxMeans.MeansTie.anchored_gap
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:37:21.296412+00:00
-- url     : https://prove2.me/theorems/3be23017-2499-4c20-97b7-617f2b4663a3
-- title:
--   Means Tie: anchored gap
-- statement:
--   The Means Tie construction uses the anchored gap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteForms/IndefiniteTree/RealCubicMeans/LeafBounds/LeafMeans/MeansTie.lean#L31-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteForms/IndefiniteTree/RealCubicMeans/LeafBounds/LeafMeans/MeansTie.lean#L31-L45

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

theorem IxMeans.MeansTie.anchored_gap {N : ℕ} (G : ℕ → ℝ) (A k : ℕ) (h : k + 1 < N) :
    anchored (N := N) G A ⟨k, by omega⟩ - anchored G A ⟨k + 1, h⟩ = G k := by sorry
