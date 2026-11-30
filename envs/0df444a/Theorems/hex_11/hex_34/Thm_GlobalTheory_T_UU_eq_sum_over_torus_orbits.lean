-- Prove2me | Theorems.hex_11.hex_34.Thm_GlobalTheory_T_UU_eq_sum_over_torus_orbits
-- name    : GlobalTheory.T.UU_eq_sum_over_torus_orbits
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-24T20:26:43.319098+00:00
-- url     : https://prove2.me/theorems/11340ad6-3dcb-4929-b0ab-24cc4c74d041
-- title:
--   T: UU eq sum over torus orbits
-- statement:
--   The T construction uses the UU eq sum over torus orbits property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UUEqSumOverTorusOrbitsStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UUEqSumOverTorusOrbitsStatement.lean#L7-L8

import Mathlib
import Definitions.hex_98.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UUEqSumOverTorusOrbits
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_05.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LinearDescent
import Definitions.hex_f2.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UUEqSumOverTorusOrbitsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.UnitLemma Polynomial
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.UU_eq_sum_over_torus_orbits : ∀ (K : UQ) (B : InvAlg K) (x w : B.A), Finite (Orb K.O B.T (B.X x)) → (∀ o : Orb K.O B.T (B.X x), Finite {M : Submodule K.O B.A // (∃ t ∈ B.T, M = mulLat K.O (t : B.A) (Quot.out o).1) ∧ w ∈ M}) → B.UU x w = ∑ᶠ o : Orb K.O B.T (B.X x), Nat.card {M : Submodule K.O B.A // (∃ t ∈ B.T, M = mulLat K.O (t : B.A) (Quot.out o).1) ∧ w ∈ M} := by sorry
