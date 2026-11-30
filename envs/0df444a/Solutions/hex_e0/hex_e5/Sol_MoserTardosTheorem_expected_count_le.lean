-- Prove2me | solution 1 for MoserTardosTheorem.expected_count_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:49:19.219072+00:00
-- url     : https://prove2.me/submissions/089ce503-fb85-4f06-83ff-88687c1665d9

module
public import Definitions.hex_62.hex_12.Def_MoserTardos_Main
public import Definitions.hex_fa.hex_29.Def_MoserTardosTheorem_Solution
public import Theorems.hex_a8.hex_13.Thm_P2M_MoserTardosTheorem_count_eq__28b7bb3b3da7
public import Theorems.hex_a7.hex_ff.Thm_MoserTardosTheorem_pE_eq
public import Theorems.hex_0d.hex_ab.Thm_MoserTardos_Inst_expected_count_le


set_option autoImplicit true
@[expose] public section
public section
open MoserTardosTheorem
open Finset
variable {ι α : Type*} {n : ℕ}
variable [Fintype ι] [DecidableEq ι] [Fintype α]
namespace MoserTardosTheorem
theorem _root_.solution (vbl : Fin n → Finset ι) (ev : Fin n → (ι → α) → Prop)
    (hdep : ∀ j (ω ω' : ι → α), (∀ i ∈ vbl j, ω i = ω' i) → (ev j ω ↔ ev j ω'))
    {P : ι → α → ℝ} (hP : IsPMF P) (a₀ : α) {x : Fin n → ℝ} (hx0 : ∀ j, 0 ≤ x j)
    (hx1 : ∀ j, x j < 1) (hlll : ∀ j, pProb P (ev j) ≤ x j * ∏ k ∈ nbr vbl j, (1 - x k)) (j : Fin n) (t : ℕ) :
    pE (tableLaw P t) (fun T => (count vbl ev (extend a₀ T) j t : ℝ)) ≤ x j / (1 - x j) := by
  rw [pE_eq, count_eq' vbl ev hdep]
  exact (inst vbl ev hdep).expected_count_le hP a₀ hx0 hx1 hlll j t
end MoserTardosTheorem
