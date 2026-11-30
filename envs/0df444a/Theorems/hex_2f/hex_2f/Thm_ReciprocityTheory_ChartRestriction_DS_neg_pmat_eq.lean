-- Prove2me | Theorems.hex_2f.hex_2f.Thm_ReciprocityTheory_ChartRestriction_DS_neg_pmat_eq
-- name    : ReciprocityTheory.ChartRestriction.DS.neg_pmat_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T05:59:26.337666+00:00
-- url     : https://prove2.me/theorems/2f2f2aeb-dc07-5f96-b356-5070f96baaa6
-- title:
--   DS: neg pmat eq
-- statement:
--   The DS construction uses the neg pmat eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/PSpecB.lean#L46-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/PSpecB.lean#L46-L59

import Definitions.hex_8a.hex_c6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_TraceMulSelfEqSumEigenvaluesSq
import Definitions.hex_d2.hex_92.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_PSpecB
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

theorem ReciprocityTheory.ChartRestriction.DS.neg_pmat_eq {ε : Fin n → Bool} (z : PCoord ε → ℂ) :
    -pmat z = ((pmat_isHermitian z).eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) *
        diagonal (fun a => ((-pev z a : ℝ) : ℂ)) *
        star ((pmat_isHermitian z).eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) := by sorry
