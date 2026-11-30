-- Prove2me | solution 1 for MoserTardos.Inst.expected_totalCount_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:48:25.011054+00:00
-- url     : https://prove2.me/submissions/34014b3e-e3ab-4159-babf-1ff92cc6f949

module
public import Definitions.hex_c6.hex_57.Def_MoserTardos_LogTree
public import Definitions.hex_62.hex_12.Def_MoserTardos_Main
public import Theorems.hex_0d.hex_ab.Thm_MoserTardos_Inst_expected_count_le
public import Theorems.hex_da.hex_5d.Thm_MoserTardos_Inst_totalCount_eq_sum
public import Theorems.hex_5d.hex_c2.Thm_MoserTardos_Pseudorandom_pE_sum


set_option autoImplicit true
@[expose] public section
public section
open MoserTardos
open Finset Pseudorandom
open MoserTardos.Inst
variable {ι α : Type*} [DecidableEq ι] {n : ℕ} (I : Inst ι α n)
variable [Fintype ι] [Fintype α] {P : ι → α → ℝ} {x : Fin n → ℝ}
namespace MoserTardos.Inst
theorem _root_.solution (hP : IsPMF P) (a₀ : α) (hx0 : ∀ j, 0 ≤ x j)
    (hx1 : ∀ j, x j < 1) (hlll : ∀ j, pProb P (I.ev j) ≤ x j * ∏ k ∈ I.nbr j, (1 - x k))
    (t : ℕ) :
    pE (tableLaw P t) (fun T => (I.totalCount (extend a₀ T) t : ℝ)) ≤
      ∑ j, x j / (1 - x j) := by
  simp_rw [totalCount_eq_sum, Nat.cast_sum]
  rw [_root_.Pseudorandom.pE_sum]
  exact sum_le_sum fun j _ => I.expected_count_le hP a₀ hx0 hx1 hlll j t
end MoserTardos.Inst
