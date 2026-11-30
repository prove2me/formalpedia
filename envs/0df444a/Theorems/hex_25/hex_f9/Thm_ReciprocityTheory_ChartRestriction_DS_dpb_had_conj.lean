-- Prove2me | Theorems.hex_25.hex_f9.Thm_ReciprocityTheory_ChartRestriction_DS_dpb_had_conj
-- name    : ReciprocityTheory.ChartRestriction.DS.dpb_had_conj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T05:56:33.030501+00:00
-- url     : https://prove2.me/theorems/25f92aed-f864-555d-9d7c-3c51df69e845
-- title:
--   DS: dpb had conj
-- statement:
--   The DS construction uses the dpb had conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/DetPbB.lean#L61-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/DetPbB.lean#L61-L73

import Definitions.hex_c6.hex_39.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_PmatIsHermitian
import Definitions.hex_52.hex_27.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_DetPbB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.dpb_had_conj (Q M : Matrix (Fin n) (Fin n) ℂ) (F G : Fin n → Fin n → ℂ)
    (hFG : ∀ i j k l, Q i j ≠ 0 → Q l k ≠ 0 → F i l = G j k) :
    Matrix.of (fun i l => F i l * (Q * M * Qᴴ) i l) = Q * Matrix.of (fun j k => G j k * M j k) * Qᴴ := by sorry
