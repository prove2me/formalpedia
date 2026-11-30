-- Prove2me | solution 1 for GlobalTheory.Harm.HighestUnique.eval_mul_prod_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T01:21:20.861964+00:00
-- url     : https://prove2.me/submissions/aafaf8ec-b33f-49fa-a2ad-0ab21b395903

import Mathlib
import Definitions.hex_eb.hex_41.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsMemRowHighestTotalDegreeEqTwo
import Definitions.hex_bc.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CommuteRowOpRightMixedOp
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_Sl2NonnegWeightOfHighestWeightVector
import Definitions.hex_be.hex_06.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_EqZeroOfPartialSumsNonneg
import Definitions.hex_0b.hex_16.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_RowAddGenericRowAddTerm
import Definitions.hex_5d.hex_32.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ColumnDegreeLe
import Definitions.hex_60.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ProdLeadMinorDiagonal
import Definitions.hex_95.hex_14.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsEqMulProdMinors
import Theorems.hex_31.hex_9e.Thm_GlobalTheory_Harm_HighestUnique_eval_congr_vars
import Theorems.hex_6c.hex_f3.Thm_GlobalTheory_Capelli_polar_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Capelli.polar_apply



set_option autoImplicit false
open MvPolynomial Matrix GlobalTheory.Capelli
open GlobalTheory GlobalTheory.Harm
open GlobalTheory.Harm.HighestUnique
variable {K σ : Type*} [Field K]
namespace GlobalTheory.Harm.HighestUnique
theorem _root_.solution {J : Type*} [Fintype J] (B : J → Set σ)
    (hB : ∀ i j, i ≠ j → ∀ s ∈ B i, s ∉ B j) (D : J → MvPolynomial σ K)
    (hD : ∀ j (x x' : σ → K), (∀ s ∈ B j, x s = x' s) → eval x (D j) = eval x' (D j))
    (P : MvPolynomial σ K) (hP : ∀ j, ∃ Q : MvPolynomial σ K, (∀ s ∈ B j, s ∉ Q.vars) ∧ P = Q * D j)
    (hv : ∀ s ∈ P.vars, ∃ j, s ∈ B j) (x₀ x : σ → K) :
    eval x P * ∏ j, eval x₀ (D j) = eval x₀ P * ∏ j, eval x (D j) := by
  classical
  have key : ∀ S : Finset J, eval x P * ∏ j ∈ S, eval x₀ (D j) =
      eval (fun s => if ∃ j ∈ S, s ∈ B j then x₀ s else x s) P * ∏ j ∈ S, eval x (D j) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert j S hj ih =>
      obtain ⟨Q, hQ, e⟩ := hP j
      rw [Finset.prod_insert hj, Finset.prod_insert hj, mul_left_comm, ih]
      set x' : σ → K := fun s => if ∃ j ∈ S, s ∈ B j then x₀ s else x s with hx'
      set x'' : σ → K := fun s => if ∃ i ∈ insert j S, s ∈ B i then x₀ s else x s with hx''
      have h₁ : eval x' (D j) = eval x (D j) := hD j _ _ fun s hs => by
        rw [hx']
        exact if_neg fun ⟨i, hi, hs'⟩ => hB i j (fun e => hj (e ▸ hi)) s hs' hs
      have h₂ : eval x'' (D j) = eval x₀ (D j) := hD j _ _ fun s hs => by
        rw [hx'']
        exact if_pos ⟨j, Finset.mem_insert_self _ _, hs⟩
      have h₃ : eval x'' Q = eval x' Q := eval_congr_vars fun s hs => by
        have : s ∉ B j := fun h => hQ s h hs
        simp [hx', hx'', this]
      rw [e, map_mul, map_mul, h₁, h₂, h₃]
      ring
  rw [key]
  congr 1
  exact eval_congr_vars fun s hs => if_pos (by simpa using hv s hs)
end GlobalTheory.Harm.HighestUnique
