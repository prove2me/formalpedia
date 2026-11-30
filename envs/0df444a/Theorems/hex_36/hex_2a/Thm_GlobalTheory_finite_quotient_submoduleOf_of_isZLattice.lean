-- Prove2me | Theorems.hex_36.hex_2a.Thm_GlobalTheory_finite_quotient_submoduleOf_of_isZLattice
-- name    : GlobalTheory.finite_quotient_submoduleOf_of_isZLattice
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:28:44.48195+00:00
-- url     : https://prove2.me/theorems/362ac142-c79a-5764-8918-d38a22997929
-- title:
--   Global Theory: finite quotient submodule Of of is ZLattice
-- statement:
--   The Global Theory construction uses the finite quotient submodule Of of is ZLattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteQuotientOfIsLatLe.lean#L23-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteQuotientOfIsLatLe.lean#L23-L41

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_ab.hex_be.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAddFundamentalDomainLatticeDomain
import Definitions.hex_db.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteQuotientOfIsLatLe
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
open GlobalTheory

theorem GlobalTheory.finite_quotient_submoduleOf_of_isZLattice {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (M M' : Submodule ℤ E) [DiscreteTopology M]
    [IsZLattice ℝ M] [DiscreteTopology M'] (h : M ≤ M') :
    Finite (↥M' ⧸ M.submoduleOf M') := by sorry
