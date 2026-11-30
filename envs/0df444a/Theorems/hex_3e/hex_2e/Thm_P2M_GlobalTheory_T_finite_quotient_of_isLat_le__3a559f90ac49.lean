-- Prove2me | Theorems.hex_3e.hex_2e.Thm_P2M_GlobalTheory_T_finite_quotient_of_isLat_le__3a559f90ac49
-- name    : P2M_GlobalTheory_T_finite_quotient_of_isLat_le__3a559f90ac49
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:55:49.862425+00:00
-- url     : https://prove2.me/theorems/3e2e614c-864c-5d80-9083-51dd70c15c18
-- title:
--   P2 M Global Theory T finite quotient of is Lat le  3a559f90ac49: P2 M Global Theory T finite quotient of is Lat le  3a559f90ac49
-- statement:
--   The P2 M Global Theory T finite quotient of is Lat le  3a559f90ac49 construction uses the P2 M Global Theory T finite quotient of is Lat le  3a559f90ac49 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteQuotientOfIsLatLeStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteQuotientOfIsLatLeStatement.lean#L10-L11

import Mathlib
import Definitions.hex_db.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteQuotientOfIsLatLe
import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_ab.hex_be.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAddFundamentalDomainLatticeDomain
import Definitions.hex_e7.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteQuotientOfIsLatLeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped Real ContDiff
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_finite_quotient_of_isLat_le__3a559f90ac49 : ∀ {g : ℕ} (M M' : Submodule ℤ (Fl g)), IsLat M → IsLat M' → M ≤ M' → Finite (↥M' ⧸ M.submoduleOf M') := by sorry

alias «GlobalTheory».«T».«finite_quotient_of_isLat_le'» := P2M_GlobalTheory_T_finite_quotient_of_isLat_le__3a559f90ac49
