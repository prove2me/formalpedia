-- Prove2me | Theorems.hex_2b.hex_e9.Thm_P2M_GlobalTheory_T_exists_subfield_valuation_closure__ffbbe5f6a25a
-- name    : P2M_GlobalTheory_T_exists_subfield_valuation_closure__ffbbe5f6a25a
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:14:16.27358+00:00
-- url     : https://prove2.me/theorems/2be9b3e9-27cd-5b12-8dd1-8c9881da68f3
-- title:
--   P2 M Global Theory T exists subfield valuation closure  ffbbe5f6a25a: P2 M Global Theory T exists subfield valuation closure  ffbbe5f6a25a
-- statement:
--   The P2 M Global Theory T exists subfield valuation closure  ffbbe5f6a25a construction uses the P2 M Global Theory T exists subfield valuation closure  ffbbe5f6a25a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/ExistsSubfieldValuationClosureStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/ExistsSubfieldValuationClosureStatement.lean#L9-L10

import Mathlib
import Definitions.hex_5f.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsSubfieldValuationClosure
import Definitions.hex_d5.hex_a9.Def_Formalism_LocalToGlobal_ProjectiveLattices_LocRingPf
import Definitions.hex_6a.hex_23.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveLoc
import Definitions.hex_10.hex_09.Def_ReciprocityTheory_SemistableReduction_AlgAll
import Definitions.hex_2a.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ValuationLifting_RApprox
import Definitions.hex_5f.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsSubfieldValuationClosureStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_exists_subfield_valuation_closure__ffbbe5f6a25a : ∀ (U : Type) [Field U] (v : Valuation U (WithZero (Multiplicative ℤ))) (S : Subfield U), ∃ S' : Subfield U, ∀ u, u ∈ S' ↔ ∀ γ : WithZero (Multiplicative ℤ), γ ≠ 0 → ∃ s ∈ S, v (u - s) < γ := by sorry

alias «GlobalTheory».«T».«exists_subfield_valuation_closure'» := P2M_GlobalTheory_T_exists_subfield_valuation_closure__ffbbe5f6a25a
