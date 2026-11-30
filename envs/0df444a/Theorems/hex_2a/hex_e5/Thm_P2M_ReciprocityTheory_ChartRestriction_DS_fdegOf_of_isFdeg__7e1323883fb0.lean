-- Prove2me | Theorems.hex_2a.hex_e5.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_fdegOf_of_isFdeg__7e1323883fb0
-- name    : P2M_ReciprocityTheory_ChartRestriction_DS_fdegOf_of_isFdeg__7e1323883fb0
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T16:53:38.507982+00:00
-- url     : https://prove2.me/theorems/2ae5a36f-99dc-5d05-96b4-89141f228fe1
-- title:
--   P2 M Reciprocity Theory Chart Restriction DS fdeg Of of is Fdeg  7e1323883fb0: P2 M Reciprocity Theory Chart Restriction DS fdeg Of of is Fdeg  7e1323883fb0
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction DS fdeg Of of is Fdeg  7e1323883fb0 construction uses the P2 M Reciprocity Theory Chart Restriction DS fdeg Of of is Fdeg  7e1323883fb0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/FdegTransfer.lean#L40-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/FdegTransfer.lean#L40-L58

import Definitions.hex_ee.hex_17.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarMirror
import Definitions.hex_47.hex_25.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_FdegTransfer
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

theorem P2M_ReciprocityTheory_ChartRestriction_DS_fdegOf_of_isFdeg__7e1323883fb0 {ε : Fin n → Bool} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {μ : Measure (Formalism.REAL.UJ ε)} {d : ℝ}
    (hd : Formalism.MainNotions.S.IsFdeg μ σ d) {w : H} (hw : w ≠ 0) : Formalism.MainNotions.S.fdegOf μ σ w = d := by sorry

alias «ReciprocityTheory».«ChartRestriction».«DS».«fdegOf_of_isFdeg'» := P2M_ReciprocityTheory_ChartRestriction_DS_fdegOf_of_isFdeg__7e1323883fb0
