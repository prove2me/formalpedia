-- Prove2me | Theorems.hex_15.hex_b7.Thm_GlobalTheory_T_trace_lsmul_eq_finrank_mul_trace
-- name    : GlobalTheory.T.trace_lsmul_eq_finrank_mul_trace
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:31:12.451498+00:00
-- url     : https://prove2.me/theorems/15b750f0-a2ad-465d-b08e-f836221eead1
-- title:
--   T: trace lsmul eq finrank mul trace
-- statement:
--   The T construction uses the trace lsmul eq finrank mul trace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceLsmulEqFinrankMulTraceStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceLsmulEqFinrankMulTraceStatement.lean#L7-L8

import Mathlib
import Definitions.hex_28.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceLsmulEqFinrankMulTrace
import Mathlib
import Definitions.hex_84.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SandwichMaps
import Definitions.hex_c5.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceLsmulEqFinrankMulTraceStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.trace_lsmul_eq_finrank_mul_trace : ∀ (R Λ M : Type) [CommRing R] [Nontrivial R] [CommRing Λ] [Nontrivial Λ] [Algebra R Λ] [Module.Free R Λ] [Module.Finite R Λ] [AddCommGroup M] [Module R M] [Module Λ M] [IsScalarTower R Λ M] [Module.Free Λ M] [Module.Finite Λ M] (a : Λ), LinearMap.trace R M (Algebra.lsmul R R M a) = (Module.finrank Λ M : R) * Algebra.trace R Λ a := by sorry
