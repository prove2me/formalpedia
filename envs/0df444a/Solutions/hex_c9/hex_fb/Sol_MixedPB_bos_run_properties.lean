-- Prove2me | solution 1 for MixedPB.bos_run_properties
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T01:11:30.961558+00:00
-- url     : https://prove2.me/submissions/440d4c55-6eb6-4f4e-8993-6872e7232c6d

import Definitions.hex_67.hex_e2.Def_MixedPB_BOS
import Theorems.hex_16.hex_90.Thm_MixedPB_bos_total_charge_between_alpha_cost_and_cost
set_option autoImplicit false
open MixedPB

namespace BOSRunAux
variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

lemma update_sum (I : Instance n P) (b : Fin n → ℝ) (p : P) (ρ : ℝ) :
    ∑ i, b i - ∑ i, bosUpdate I b p ρ i
      = ∑ i ∈ supporters I p, (b i - max 0 (b i - ρ * I.cost p)) := by
  rw [← Finset.sum_sub_distrib]
  have hterm : ∀ i, b i - bosUpdate I b p ρ i
      = if i ∈ supporters I p then b i - max 0 (b i - ρ * I.cost p) else 0 := by
    intro i; unfold bosUpdate; split_ifs <;> ring
  rw [Finset.sum_congr rfl (fun i _ => hterm i), ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.univ_inter]

end BOSRunAux

open BOSRunAux in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (B : ℝ) (b bf : Fin n → ℝ) (S T : Finset P)
    (h : BOSRun I B b S bf T) (hb : ∀ i, 0 ≤ b i) :
    S ⊆ T ∧ (costSet I S ≤ B → costSet I T ≤ B) ∧
    (∀ i, 0 ≤ bf i ∧ bf i ≤ b i) ∧
    ∑ i, b i - ∑ i, bf i ≤ costSet I T - costSet I S := by
  induction h with
  | stop b S hstop =>
    exact ⟨subset_rfl, id, fun i => ⟨hb i, le_rfl⟩, by simp⟩
  | step b S bf T p α ρ haff hbos hmin hrest ih =>
    obtain ⟨hα0, hα1, hρ, heq⟩ := hbos
    have hb' : ∀ i, 0 ≤ bosUpdate I b p ρ i := by
      intro i; unfold bosUpdate; split_ifs
      · exact le_max_left _ _
      · exact hb i
    have hdec : ∀ i, bosUpdate I b p ρ i ≤ b i := by
      intro i; unfold bosUpdate; split_ifs
      · have := I.cost_pos p
        exact max_le (hb i) (by nlinarith)
      · exact le_rfl
    obtain ⟨hsub, hfeas, hbf, hsum⟩ := ih hb'
    have hins : costSet I (insert p S) = costSet I S + I.cost p := by
      unfold costSet; rw [Finset.sum_insert haff.1]; ring
    have hcharge := (bos_total_charge_between_alpha_cost_and_cost I b hb p α ρ hα0 hα1 hρ heq).2
    refine ⟨(Finset.subset_insert p S).trans hsub, fun _ => hfeas (by rw [hins]; exact haff.2),
      fun i => ⟨(hbf i).1, (hbf i).2.trans (hdec i)⟩, ?_⟩
    have hu := update_sum I b p ρ
    rw [hins] at hsum
    linarith
