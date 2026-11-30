-- Prove2me | Theorems.hex_14.hex_4e.Thm_IxMeans_MeansTie_sum_vdd_log
-- name    : IxMeans.MeansTie.sum_vdd_log
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:35:01.683816+00:00
-- url     : https://prove2.me/theorems/144ea434-6dff-5b00-a87f-a8f91b2db8f7
-- title:
--   Means Tie: sum vdd log
-- statement:
--   The Means Tie construction uses the sum vdd log property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteForms/IndefiniteTree/RealCubicMeans/LeafBounds/LeafMeans/MeansTie.lean#L188-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteForms/IndefiniteTree/RealCubicMeans/LeafBounds/LeafMeans/MeansTie.lean#L188-L198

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
variable {Tau ι : Type} [Fintype Tau] [Fintype ι]

theorem IxMeans.MeansTie.sum_vdd_log {P : MeansPack Tau ι} {Lv : Leaves Tau} (t : DefTie P Lv) (hdE : 1 ≤ Lv.dE) :
    ∑ q ∈ Lv.dE.primeFactors, P.vdd q * Real.log q = Real.log P.rd := by sorry
