-- Prove2me | Theorems.hex_00.hex_09.Thm_ReciprocityTheory_ChartRestriction_DS_q_le_of_cayley_signature
-- name    : ReciprocityTheory.ChartRestriction.DS.q_le_of_cayley_signature
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:00:33.980127+00:00
-- url     : https://prove2.me/theorems/0009e847-a2d2-5c02-bdbe-f44a1009fe1c
-- title:
--   DS: q le of cayley signature
-- statement:
--   The DS construction uses the q le of cayley signature property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/CoefLocGap.lean#L87-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/CoefLocGap.lean#L87-L114

import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_1b.hex_0b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_PsiExistsStatement
import Definitions.hex_b7.hex_bf.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_CoefLocGap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open Formalism.MainNotions.CayleySignature

theorem ReciprocityTheory.ChartRestriction.DS.q_le_of_cayley_signature (k r : ℕ) : qOf (eps48 k r) ≤ r + 1 := by sorry
