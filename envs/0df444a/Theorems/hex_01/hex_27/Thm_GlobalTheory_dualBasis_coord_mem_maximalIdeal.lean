-- Prove2me | Theorems.hex_01.hex_27.Thm_GlobalTheory_dualBasis_coord_mem_maximalIdeal
-- name    : GlobalTheory.dualBasis_coord_mem_maximalIdeal
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T21:45:00.760151+00:00
-- url     : https://prove2.me/theorems/01275355-56ce-56f2-83b5-c873e98d6f33
-- title:
--   Global Theory: dual Basis coord mem maximal Ideal
-- statement:
--   The Global Theory construction uses the dual Basis coord mem maximal Ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualBasisCoordMemMaximalIdealOfForallApply.lean#L7-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualBasisCoordMemMaximalIdealOfForallApply.lean#L7-L16

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_56.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualBasisCoordMemMaximalIdealOfForallApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup
open GlobalTheory

theorem GlobalTheory.dualBasis_coord_mem_maximalIdeal : ∀ (O : Type) [CommRing O] [IsLocalRing O] (M : Type) [AddCommGroup M] [Module O M] [Module.Finite O M] [Module.Projective O M] (k : ℕ) (lb : Module.Basis (Fin k) O (Module.Dual O M)) (l : Module.Dual O M), (∀ w, l w ∈ IsLocalRing.maximalIdeal O) → ∀ j, lb.repr l j ∈ IsLocalRing.maximalIdeal O := by sorry
