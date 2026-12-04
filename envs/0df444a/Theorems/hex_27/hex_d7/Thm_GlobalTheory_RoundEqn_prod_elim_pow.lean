-- Prove2me | Theorems.hex_27.hex_d7.Thm_GlobalTheory_RoundEqn_prod_elim_pow
-- name    : GlobalTheory.RoundEqn.prod_elim_pow
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T13:44:28.73012+00:00
-- url     : https://prove2.me/theorems/27d7dde4-fffe-578b-b1b2-088825772695
-- title:
--   Round Eqn: prod elim pow
-- statement:
--   The Round Eqn construction uses the prod elim pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RoundedTwistLocalEquationChart.lean#L42-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RoundedTwistLocalEquationChart.lean#L42-L61

import Mathlib
import Definitions.hex_34.hex_a8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLifted
import Definitions.hex_a7.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CechFam
import Definitions.hex_37.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RoundedTwistLocalEquationChart
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace GlobalTheory GlobalTheory.DI GlobalTheory.LogDR GlobalTheory.Cartier
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RoundEqn
open GlobalTheory.Cartier.CartierDiv
variable {X : Scheme.{0}} [IsIntegral X]

theorem GlobalTheory.RoundEqn.prod_elim_pow {C : Type} [Fintype C] {n : ℕ} {M : Type} [CommMonoid M] (x : Fin n → M)
    (J : Finset (Fin n)) (e : C → Option (Fin n)) (hJ : ∀ j, j ∈ J ↔ ∃ c, e c = some j)
    (r : C → ℕ) :
    ∏ c, ((e c).elim 1 x) ^ r c =
      ∏ j ∈ J, x j ^ (∑ c, if e c = some j then r c else 0) := by sorry
