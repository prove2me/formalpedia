-- Prove2me | solution 1 for MixedPB.proposition_1_pjr_plus_no_rule_beats_available_share
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T04:56:01.936913+00:00
-- url     : https://prove2.me/submissions/7819f514-db9a-48b9-b337-717a6c9dc6bf

import Definitions.hex_83.hex_31.Def_MixedPB_Instance
set_option autoImplicit false
open MixedPB

namespace Prop1PJRAux

/-- `n ≥ 2` voters, budget `1`; project `0` (cost `1-α`) approved by voter `0` only,
project `1` (cost `c`) approved by all other voters. -/
noncomputable def inst (n : ℕ) (hn : 2 ≤ n) (α c : ℝ) (hα : α < 1) (hc : 0 < c) :
    Instance n (Fin 2) where
  budget := 1
  approvals := fun i => if i.val = 0 then {0} else {1}
  cost := ![1 - α, c]
  n_pos := by omega
  budget_pos := by norm_num
  cost_pos := fun p => by fin_cases p <;> simp <;> linarith
  support_nonempty := fun p => by
    fin_cases p
    · exact ⟨⟨0, by omega⟩, by simp⟩
    · exact ⟨⟨1, by omega⟩, by simp⟩

end Prop1PJRAux

open Prop1PJRAux in
theorem solution (α α' : ℝ) (hα0 : 0 ≤ α) (hα1 : α < 1) (hαα : α < α') :
    ∃ (n m : ℕ) (I : Instance n (Fin m)) (P₀ : Finset (Fin m)),
      costSet I P₀ = (1 - α) * I.budget ∧
      ∀ Q : Finset (Fin m), P₀ ⊆ Q → costSet I Q ≤ I.budget →
        ∃ N' : Finset (Fin n), N'.Nonempty ∧ ∃ p ∈ commonApproved I N' \ Q,
          costSet I (Q.filter fun q => ∃ i ∈ N', q ∈ I.approvals i) + I.cost p
            ≤ α' * (N'.card : ℝ) * I.budget / (n : ℝ) := by
  -- choose `n` with `α' (n-1)/n > α`
  obtain ⟨n, hn2, hnlarge⟩ : ∃ n : ℕ, 2 ≤ n ∧ α' / (α' - α) < n := by
    obtain ⟨n, hn⟩ := exists_nat_gt (α' / (α' - α))
    exact ⟨n + 2, by omega, by push_cast; linarith⟩
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hd : 0 < α' - α := by linarith
  set c := α' * ((n : ℝ) - 1) / n with hcdef
  have hαc : α < c := by
    rw [hcdef, lt_div_iff₀ hnpos]
    rw [div_lt_iff₀ hd] at hnlarge
    nlinarith
  have hc : 0 < c := by linarith
  refine ⟨n, 2, inst n hn2 α c hα1 hc, {0}, ?_, ?_⟩
  · simp [costSet, inst]
  · intro Q hP hQ
    have h1 : (1 : Fin 2) ∉ Q := by
      intro h1
      have hsub : ({0, 1} : Finset (Fin 2)) ⊆ Q := by
        intro x hx; fin_cases x
        · exact hP (by simp)
        · exact h1
      have : costSet (inst n hn2 α c hα1 hc) {0, 1} ≤ costSet (inst n hn2 α c hα1 hc) Q :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => ((inst n hn2 α c hα1 hc).cost_pos p).le
      have e : costSet (inst n hn2 α c hα1 hc) {0, 1} = 1 - α + c := by
        simp [costSet, inst]
      have hb : (inst n hn2 α c hα1 hc).budget = 1 := rfl
      linarith
    have hQ0 : Q = {0} := by
      ext x; fin_cases x
      · simp only [Fin.zero_eta, Finset.mem_singleton, iff_true]; exact hP (by simp)
      · simp only [Fin.mk_one, Finset.mem_singleton]; exact ⟨fun h => absurd h h1, fun h => absurd h (by decide)⟩
    subst hQ0
    set N' : Finset (Fin n) := Finset.univ.filter fun i => i.val ≠ 0 with hN'
    have hcard : N'.card = n - 1 := by
      have : N' = Finset.univ.erase ⟨0, by omega⟩ := by
        ext i; simp [hN', Fin.ext_iff]
      rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    refine ⟨N', ⟨⟨1, by omega⟩, by simp [hN']⟩, 1, ?_, ?_⟩
    · rw [Finset.mem_sdiff]
      refine ⟨?_, by decide⟩
      unfold commonApproved; rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      intro i hi
      have : i.val ≠ 0 := (Finset.mem_filter.mp hi).2
      simp [inst, this]
    · have hf : (({0} : Finset (Fin 2)).filter fun q => ∃ i ∈ N', q ∈ (inst n hn2 α c hα1 hc).approvals i) = ∅ := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
        rintro rfl ⟨i, hi, hqi⟩
        have : i.val ≠ 0 := (Finset.mem_filter.mp hi).2
        simp [inst, this] at hqi
      rw [hf, hcard]
      have hc1 : (inst n hn2 α c hα1 hc).cost 1 = c := rfl
      have hb : (inst n hn2 α c hα1 hc).budget = 1 := rfl
      rw [hc1, hb]
      simp only [costSet, Finset.sum_empty, zero_add, mul_one]
      rw [Nat.cast_sub (by omega), hcdef]
      push_cast
      exact le_refl _
