-- Prove2me | Theorems.hex_1e.hex_ab.Thm_GlobalTheory_Shares_finite_sum_le
-- name    : GlobalTheory.Shares.finite_sum_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T15:58:24.619663+00:00
-- url     : https://prove2.me/theorems/1eabbf0c-885d-5052-b6dd-398f5fdaf1e2
-- title:
--   Shares: finite sum le
-- statement:
--   The Shares construction uses the finite sum le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ShareRhoROfAnFacts.lean#L15-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ShareRhoROfAnFacts.lean#L15-L18

import Mathlib
import Definitions.hex_8d.hex_da.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_Generic
import Definitions.hex_17.hex_ec.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_TheoremZeroOfReducedInputs
import Definitions.hex_a2.hex_10.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_CombBound4Of
import Definitions.hex_3c.hex_ae.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_DescentStatementPf
import Definitions.hex_e2.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CardExponentsAndChooseRatioBoundsPairStatement
import Definitions.hex_3a.hex_db.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsValueBasisInSpanningFormsStatement
import Definitions.hex_6a.hex_04.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_GenericSectionsPolynomialDictionaryStatement
import Definitions.hex_5a.hex_18.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IndepSpanRankTransferLargeFieldComplexStatement
import Definitions.hex_9c.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ShareRhoROfAnFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps GlobalTheory.Shares
open GlobalTheory GlobalTheory.Shares

theorem GlobalTheory.Shares.finite_sum_le (D a : ℕ) : {α : Fin D → ℕ | ∑ i, α i ≤ a}.Finite := by sorry
