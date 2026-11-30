-- Prove2me | Theorems.hex_35.hex_c1.Thm_GlobalTheory_trace_lsmul_free_eq_finrank_mul_trace
-- name    : GlobalTheory.trace_lsmul_free_eq_finrank_mul_trace
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:42:21.819597+00:00
-- url     : https://prove2.me/theorems/35c1729c-8e14-532e-9de2-70cb0bc95cd7
-- title:
--   Global Theory: trace lsmul free eq finrank mul trace
-- statement:
--   The Global Theory construction uses the trace lsmul free eq finrank mul trace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceLsmulEqFinrankMulTrace.lean#L7-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceLsmulEqFinrankMulTrace.lean#L7-L21

import Mathlib
import Definitions.hex_84.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SandwichMaps
import Definitions.hex_28.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceLsmulEqFinrankMulTrace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps
open GlobalTheory

theorem GlobalTheory.trace_lsmul_free_eq_finrank_mul_trace (R Λ M : Type) [CommRing R] [Nontrivial R] [CommRing Λ] [Nontrivial Λ] [Algebra R Λ] [Module.Free R Λ] [Module.Finite R Λ] [AddCommGroup M] [Module R M] [Module Λ M] [IsScalarTower R Λ M] [Module.Free Λ M] [Module.Finite Λ M] (a : Λ) :
    LinearMap.trace R M (Algebra.lsmul R R M a) = (Module.finrank Λ M : R) * Algebra.trace R Λ a := by sorry
