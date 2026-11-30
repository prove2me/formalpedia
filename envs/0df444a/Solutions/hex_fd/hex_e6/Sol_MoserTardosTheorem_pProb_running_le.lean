-- Prove2me | solution 1 for MoserTardosTheorem.pProb_running_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:52:43.595535+00:00
-- url     : https://prove2.me/submissions/4766005d-7cac-40b1-890c-8c77e30e0554

module
public import Definitions.hex_62.hex_12.Def_MoserTardos_Main
public import Definitions.hex_fa.hex_29.Def_MoserTardosTheorem_Solution
public import Theorems.hex_f7.hex_82.Thm_P2M_MoserTardosTheorem_logAt_eq__2c016ac57541
public import Theorems.hex_9e.hex_bb.Thm_MoserTardosTheorem_pProb_eq
public import Theorems.hex_35.hex_64.Thm_MoserTardos_Inst_pProb_running_le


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
    (hx1 : ∀ j, x j < 1) (hlll : ∀ j, pProb P (ev j) ≤ x j * ∏ k ∈ nbr vbl j, (1 - x k)) {t : ℕ} (ht : 0 < t) :
    pProb (tableLaw P t) (fun T => ∀ s < t, (logAt vbl ev (extend a₀ T) s).isSome) ≤
      (∑ j, x j / (1 - x j)) / t := by
  rw [pProb_eq, logAt_eq' vbl ev hdep]
  exact (inst vbl ev hdep).pProb_running_le hP a₀ hx0 hx1 hlll ht
end MoserTardosTheorem
