-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.contraction_remainder_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-01T05:26:18.603808+00:00
-- url     : https://prove2.me/submissions/dff15326-6287-44cf-a028-5bd40bcc463e

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Theorems.hex_a2.hex_67.Thm_Formalism_CohomologicalDescent_Symmetrization_contract_zero_swap_succ_apply
import Theorems.hex_1b.hex_e6.Thm_Formalism_CohomologicalDescent_Symmetrization_contract_zero_apply_cons
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open Polynomial
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
variable {k V P R : Type*} [CommRing k] [AddCommGroup V] [Module k V] [DecidableEq P] [DecidableEq R]
  [Fintype P] [Fintype R] (S : HidaSetting k V P R)
theorem om0_cons_aux {k V P R : Type*} [CommRing k] [AddCommGroup V] [Module k V] [DecidableEq P] [DecidableEq R]
  [Fintype P] [Fintype R] (S : HidaSetting k V P R) {n : ℕ} (z : Tens R P S.W (n + 1)) (b0 : R) (a0 : P)
    (g : Fin n → R × P) :
    Om k S.EW 0 z (Fin.cons (b0, a0) g) = ∑ b, S.EW b b0 (z (Fin.cons (b, a0) g)) := by
  simp only [Om, LinearMap.sum_apply, Finset.sum_apply, Module.End.mul_apply, unitY, LinearMap.pi_apply, onM]
  simp [Fin.update_cons_zero, LinearMap.compLeft, ite_apply]
  rw [Finset.sum_eq_single b0 (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
  simp only [if_pos rfl]
  rfl

theorem diagX_sum_aux {k V P R : Type*} [CommRing k] [AddCommGroup V] [Module k V] [DecidableEq P] [DecidableEq R]
  [Fintype P] [Fintype R] (S : HidaSetting k V P R) {n : ℕ} (z : Tens R P S.W (n + 1)) (b0 : R) (a0 : P)
    (g : Fin n → R × P) :
    (∑ β, diagX k S.w a0 β (contr k 0 (b0, β) z)) g = S.w • z (Fin.cons (b0, a0) g) -
      ∑ t, z (Fin.cons (b0, (g t).2) (Function.update g t ((g t).1, a0))) := by
  simp only [diagX, Finset.sum_apply, LinearMap.sub_apply, LinearMap.sum_apply, unitX, LinearMap.pi_apply, Pi.sub_apply]
  rw [Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_eq_single a0 (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
    simp [contract_zero_apply_cons]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [Finset.sum_eq_single (g t).2 (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
    simp [contract_zero_apply_cons]

theorem diagY_sum_aux {k V P R : Type*} [CommRing k] [AddCommGroup V] [Module k V] [DecidableEq P] [DecidableEq R]
  [Fintype P] [Fintype R] (S : HidaSetting k V P R) {n : ℕ} (z : Tens R P S.W (n + 1)) (b0 : R) (a0 : P)
    (g : Fin n → R × P) :
    (∑ b, diagY k S.EW b b0 (contr k 0 (b, a0) z)) g = (∑ b, S.EW b b0 (z (Fin.cons (b, a0) g))) +
      ∑ t, z (Fin.cons ((g t).1, a0) (Function.update g t (b0, (g t).2))) := by
  simp only [diagY, Finset.sum_apply, LinearMap.add_apply, LinearMap.sum_apply, unitY, LinearMap.pi_apply, Pi.add_apply]
  rw [Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl (fun b _ => ?_)
    simp only [onM, LinearMap.compLeft]
    show S.EW b b0 ((contr k 0 (b, a0)) z g) = _
    rw [contract_zero_apply_cons]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [Finset.sum_eq_single (g t).1 (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
    simp [contract_zero_apply_cons]
theorem solution (n : ℕ) (v0 : R × P) (z : Tens R P S.W (n + 1)) :
    leviRemainder S n v0 z = contr k 0 v0 (S.w • z - Om k S.EW 0 z) - ∑ t : Fin n, flippedLetterTerm S n v0 z t -
      ∑ t : Fin n, contr k 0 v0 (permY k (Equiv.swap 0 t.succ) z) := by
  obtain ⟨b0, a0⟩ := v0
  funext g
  show (∑ β, diagX k S.w a0 β (contr k 0 (b0, β) z)) g - (∑ b, diagY k S.EW b b0 (contr k 0 (b, a0) z)) g = _
  rw [diagX_sum_aux, diagY_sum_aux]
  simp only [Pi.sub_apply, Finset.sum_apply]
  simp only [contract_zero_swap_succ_apply]
  simp only [contract_zero_apply_cons, Pi.sub_apply, Pi.smul_apply, om0_cons_aux, flippedLetterTerm]
  abel

