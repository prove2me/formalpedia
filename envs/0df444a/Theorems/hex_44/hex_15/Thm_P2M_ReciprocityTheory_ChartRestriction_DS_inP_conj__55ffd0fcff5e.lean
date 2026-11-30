-- Prove2me | Theorems.hex_44.hex_15.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_inP_conj__55ffd0fcff5e
-- name    : P2M_ReciprocityTheory_ChartRestriction_DS_inP_conj__55ffd0fcff5e
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:40:56.496236+00:00
-- url     : https://prove2.me/theorems/4415cdad-f89d-5866-9ef7-f6534fc9b373
-- title:
--   P2 M Reciprocity Theory Chart Restriction DS in P conj  55ffd0fcff5e: P2 M Reciprocity Theory Chart Restriction DS in P conj  55ffd0fcff5e
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction DS in P conj  55ffd0fcff5e construction uses the P2 M Reciprocity Theory Chart Restriction DS in P conj  55ffd0fcff5e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/AdKMeasurePreserving.lean#L33-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/AdKMeasurePreserving.lean#L33-L52

import Definitions.hex_8a.hex_c6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_TraceMulSelfEqSumEigenvaluesSq
import Definitions.hex_31.hex_5c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_AdKMeasurePreserving
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}

theorem P2M_ReciprocityTheory_ChartRestriction_DS_inP_conj__55ffd0fcff5e {ε : Fin n → Bool} (k : KG ε) (X : Matrix (Fin n) (Fin n) ℂ) (hX : inP ε X) :
    inP ε (toMK k * X * (toMK k)ᴴ) := by sorry

alias «ReciprocityTheory».«ChartRestriction».«DS».«inP_conj₂» := P2M_ReciprocityTheory_ChartRestriction_DS_inP_conj__55ffd0fcff5e
