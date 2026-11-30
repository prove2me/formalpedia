-- Prove2me | Theorems.hex_42.hex_1a.Thm_GlobalTheory_LKInv_exists_unit_conj_of_minpoly_eq
-- name    : GlobalTheory.LKInv.exists_unit_conj_of_minpoly_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:51:39.126517+00:00
-- url     : https://prove2.me/theorems/421a4829-3fc8-4e90-b896-a245878cb041
-- title:
--   LKInv: exists unit conj of minpoly eq
-- statement:
--   The LKInv construction uses the exists unit conj of minpoly eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsUnitMemOfSpanBaseChange.lean#L182-L227
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsUnitMemOfSpanBaseChange.lean#L182-L227

import Mathlib
import Definitions.hex_42.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_StarMulOfMulStar
import Definitions.hex_01.hex_86.Def_GroundTheory_AutomorphicForms_StableConjCyclic
import Definitions.hex_6a.hex_57.Def_GroundTheory_Brauer_Degree
import Definitions.hex_20.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankIInfKerEqOfIsBaseChangeFamily
import Definitions.hex_49.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NatDegreeMinpolyLeBaseChange
import Definitions.hex_d9.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsUnitMemOfSpanBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.LKInv
open Module Polynomial TensorProduct

theorem GlobalTheory.LKInv.exists_unit_conj_of_minpoly_eq (F B : Type) [Field F] [Infinite F] [Ring B] [Algebra F B]
    [Algebra.IsCentral F B] [IsSimpleRing B] [FiniteDimensional F B] (n : ℕ)
    (hn : Module.finrank F B = n ^ 2) (x₀ x : B) (hsep : (minpoly F x₀).Separable)
    (hdeg : (minpoly F x₀).natDegree = n) (hmin : minpoly F x = minpoly F x₀) :
    ∃ g : Bˣ, (g : B) * x₀ = x * g := by sorry
