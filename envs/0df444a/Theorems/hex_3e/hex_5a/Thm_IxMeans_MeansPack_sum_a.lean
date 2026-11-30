-- Prove2me | Theorems.hex_3e.hex_5a.Thm_IxMeans_MeansPack_sum_a
-- name    : IxMeans.MeansPack.sum_a
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:21:39.505291+00:00
-- url     : https://prove2.me/theorems/3e5a35dd-4028-5bdd-b776-76bb06a663ca
-- title:
--   Means Pack: sum a
-- statement:
--   The Means Pack construction uses the sum a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteForms/IndefiniteTree/RealCubicMeans/LeafBounds/PackedMeans/IndexMeans/MeansPf.lean#L251-L261
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteForms/IndefiniteTree/RealCubicMeans/LeafBounds/PackedMeans/IndexMeans/MeansPf.lean#L251-L261

import Definitions.hex_a6.hex_f4.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_LeafMeans_LeafMeansFree
import Definitions.hex_5e.hex_f0.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_PackedMeans_IndexMeans_MeansPf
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
open IxMeans
open IxMeans.MeansPack
variable {Tau ι : Type} [Fintype Tau] [Fintype ι] (P : MeansPack Tau ι)

theorem IxMeans.MeansPack.sum_a : ∑ p ∈ P.Sp, P.ap p * Real.log p =
    (P.Up + P.Pa) * ∑ p ∈ P.SB, (P.cpp p + C7 * P.vdd p) * Real.log p := by sorry
