-- Prove2me | solution 1 for KColoringFaster.ListBootstrap.theorem_5_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T19:02:57.850902+00:00
-- url     : https://prove2.me/submissions/a45c56fe-3e7d-4208-b50c-a6e3f777ee6f

import Theorems.hex_0f.hex_72.Thm_KColoringFaster_ListBootstrap_theorem_5_1
import Theorems.hex_dd.hex_7c.Thm_KColoringFaster_ListBootstrap_two_list_coloring_poly
import Theorems.hex_8a.hex_3f.Thm_KColoringFaster_ListBootstrap_graph_of_list
import Definitions.hex_64.hex_75.Def_KCF_Sim_E

open Classical

open KColoringFaster.ListBootstrap CongruencyTU KColoringFaster.RAM

/-- With budget `0` the output is the input itself. -/
theorem outputAfter_zero (P : Program) (c : ℕ → Bool) (x : List ℤ) :
    outputAfter P noOracle c x 0 = x := by
  unfold outputAfter outputOf
  simp only [run, initState, if_true, Int.toNat_natCast, readBlock]
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range]
  rw [if_neg (by omega), List.getD_eq_getElem _ _ (by simpa using h2)]
  congr 1; omega

/-- A one-vertex instance with list `{0}`. -/
def I1 : ListInstance := ⟨1, ⊥, fun _ => {0}⟩

theorem I1_col : ListColorable I1 := ⟨fun _ => 0, fun _ => by simp [I1], fun u v h => by simp [I1] at h; exact h.elim⟩

theorem encList_I1_ne : encList I1 ≠ [1] := by
  intro h
  have := congrArg List.length h
  simp [encList, I1, adjBits, encFinset] at this

/-- Normalize `ε` to `(0, 1]`. -/
theorem norm_eps (k : ℕ) (hk : 1 ≤ k) (ε : ℝ) (hε : 0 < ε)
    (h : RandDecides encList ListInstance.n (MaxListLE k) ListColorable
      (fun I => (2 - ε) ^ I.n) (expErr 1) zeroErr) :
    ∃ ε' : ℝ, 0 < ε' ∧ ε' ≤ 1 ∧ RandDecides encList ListInstance.n (MaxListLE k) ListColorable
      (fun I => (2 - ε') ^ I.n) (expErr 1) zeroErr := by
  by_cases h1 : ε ≤ 1
  · exact ⟨ε, hε, h1, h⟩
  by_cases h3 : ε ≤ 3
  · refine ⟨1, one_pos, le_rfl, h.mono (fun _ h => h) (fun I _ => ?_) (fun _ => le_rfl) (fun _ => le_rfl)⟩
    rw [show (2 : ℝ) - 1 = 1 by norm_num, one_pow]
    calc (2 - ε) ^ I.n ≤ |(2 - ε) ^ I.n| := le_abs_self _
      _ = |2 - ε| ^ I.n := abs_pow _ _
      _ ≤ 1 := pow_le_one₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩)
  · exfalso
    obtain ⟨P, p, q, hP⟩ := h
    have hI : MaxListLE k I1 := fun v => by simp [I1]; omega
    obtain ⟨_, hY, _⟩ := hP I1 hI
    have hb : budget p (encList I1) ((2 - ε) ^ I1.n) = 0 := by
      unfold budget; apply Nat.ceil_eq_zero.mpr
      have : (2 - ε) ^ I1.n < 0 := by simp [I1]; linarith
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) this.le
    have := hY I1_col
    rw [hb] at this
    have e0 : coinFrac P (encList I1) 0 (· = [1]) = 0 := by
      unfold coinFrac
      simp [outputAfter_zero, encList_I1_ne]
    rw [e0] at this
    have : expErr 1 I1.n < 1 := by
      simp only [expErr, I1]
      have := Real.exp_lt_exp.mpr (show -((1 : ℝ) * ((1 : ℕ) : ℝ)) < 0 by norm_num)
      rwa [Real.exp_zero] at this
    linarith

theorem solution (k : ℕ) (hk : 1 ≤ k) :
    ∃ ε : ℝ, 0 < ε ∧
      RandDecides encGraph GraphInstance.n (fun _ => True) (GraphInstance.KColorable k)
        (fun g => (2 - ε) ^ g.n) (expErr 1) zeroErr ∧
      RandDecides encList ListInstance.n (MaxListLE k) ListColorable
        (fun I => (2 - ε) ^ I.n) (expErr 1) zeroErr := by
  have hexp : ∀ n, 0 ≤ expErr 1 n := fun n => (Real.exp_pos _).le
  have claim : ∀ k, 1 ≤ k → ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      RandDecides encList ListInstance.n (MaxListLE k) ListColorable
        (fun I => (2 - ε) ^ I.n) (expErr 1) zeroErr := by
    intro k
    induction k with
    | zero => intro h; omega
    | succ k ih =>
      intro hk1
      by_cases hk2 : k + 1 ≤ 2
      · refine ⟨1, one_pos, le_rfl, ?_⟩
        have h2 := randDecides_of_detPoly encList ListInstance.n (MaxListLE 2) ListColorable
          (fun I => (2 - 1 : ℝ) ^ I.n) (expErr 1) zeroErr two_list_coloring_poly
          (fun I => by norm_num) hexp (fun _ => le_rfl)
        exact h2.mono (fun I h v => (h v).trans hk2) (fun _ _ => le_rfl) (fun _ => le_rfl)
          (fun _ => le_rfl)
      · obtain ⟨ε0, he0, he1, h0⟩ := ih (by omega)
        obtain ⟨ε, hε, himp⟩ := theorem_5_1 (k + 1) (by omega) (2 - ε0) (by linarith)
        have hk' : k + 1 - 1 = k := by omega
        have hyp : ∃ c : ℝ, 0 < c ∧ RandDecides encList ListInstance.n (MaxListLE (k + 1 - 1))
            ListColorable (fun I => (2 - ε0) ^ I.n) (expErr c) (expErr c) := by
          refine ⟨1, one_pos, ?_⟩
          rw [hk']
          exact h0.mono (fun _ h => h) (fun _ _ => le_rfl) (fun _ => le_rfl) hexp
        exact norm_eps (k + 1) hk1 ε hε (himp hyp)
  obtain ⟨ε, hε, hε1, hL⟩ := claim k hk
  refine ⟨ε, hε, ?_, hL⟩
  exact graph_of_list k (fun n => (2 - ε) ^ n) (expErr 1) zeroErr
    (fun n => one_le_pow₀ (by linarith)) hL
