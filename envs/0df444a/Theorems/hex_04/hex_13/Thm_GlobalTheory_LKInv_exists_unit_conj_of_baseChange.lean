-- Prove2me | Theorems.hex_04.hex_13.Thm_GlobalTheory_LKInv_exists_unit_conj_of_baseChange
-- name    : GlobalTheory.LKInv.exists_unit_conj_of_baseChange
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:46:59.112582+00:00
-- url     : https://prove2.me/theorems/0413fc7c-4197-5b9e-bfa0-e901f8d25bf2
-- title:
--   LKInv: exists unit conj of base Change
-- statement:
--   The LKInv construction uses the exists unit conj of base Change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsUnitMemOfSpanBaseChange.lean#L129-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsUnitMemOfSpanBaseChange.lean#L129-L148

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

theorem GlobalTheory.LKInv.exists_unit_conj_of_baseChange {k A K : Type} [Field k] [Infinite k] [Ring A] [Algebra k A]
    [FiniteDimensional k A] [Field K] [Algebra k K] (x₀ x : A) (w : (K ⊗[k] A)ˣ)
    (hw : (w : K ⊗[k] A) * ((1 : K) ⊗ₜ[k] x₀) = ((1 : K) ⊗ₜ[k] x) * w) :
    ∃ g : Aˣ, (g : A) * x₀ = x * g := by sorry
