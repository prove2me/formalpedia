-- Prove2me | solution 1 for RobustTechReg.reveal_rightCont
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T14:34:57.704245+00:00
-- url     : https://prove2.me/submissions/4606b14c-a5ce-455b-90fd-e5d8c8d72f0e

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.multiGoal false

open MeasureTheory Filter Topology Set

namespace RobustTechReg

namespace RevRC

variable {L : TechSpace}

/-- An event measurable at every later level is measurable now (right-continuity), when `l`
is approached from the right. -/
lemma meas_of_later {Ω : Type*} [m0 : MeasurableSpace Ω] (G : Filtration L.Lvl m0)
    (hG : IsRightContinuous G) (l : L.Lvl)
    (hacc : ∀ ε : ℝ, 0 < ε → ∃ j : L.Lvl, l < j ∧ (j : ℝ) < l + ε) (A : Set Ω)
    (hA : ∀ j : L.Lvl, l < j → MeasurableSet[G j] A) : MeasurableSet[G l] A := by
  apply hG l
  simp only [MeasurableSpace.measurableSet_iInf]
  intro ε hε
  obtain ⟨j, hlj, hjε⟩ := hacc ε hε
  exact (le_iSup₂_of_le j ⟨hlj.le, hjε⟩ le_rfl : G j ≤ _) A (hA j hlj)

/-- Measurability in the right-limit σ-algebra gives measurability at later levels. -/
lemma later_of_rc {Ω : Type*} [m0 : MeasurableSpace Ω] (F : Filtration L.Lvl m0) (l : L.Lvl)
    (B : Set Ω)
    (hB : MeasurableSet[⨅ ε : ℝ, ⨅ (_ : 0 < ε), ⨆ l' : L.Lvl,
      ⨆ (_ : l ≤ l' ∧ (l' : ℝ) < (l : ℝ) + ε), F l'] B)
    (ε : ℝ) (hε : 0 < ε) (j : L.Lvl)
    (hj : ∀ l' : L.Lvl, l ≤ l' → (l' : ℝ) < l + ε → l' ≤ j) : MeasurableSet[F j] B := by
  have h1 := (iInf₂_le ε hε : (⨅ ε : ℝ, ⨅ (_ : 0 < ε), ⨆ l' : L.Lvl,
    ⨆ (_ : l ≤ l' ∧ (l' : ℝ) < (l : ℝ) + ε), F l') ≤ _) B hB
  have h2 : (⨆ l' : L.Lvl, ⨆ (_ : l ≤ l' ∧ (l' : ℝ) < (l : ℝ) + ε), F l') ≤ F j :=
    iSup₂_le fun l' hl' => F.mono (hj l' hl'.1 hl'.2)
  exact h2 B h1

end RevRC
end RobustTechReg

open RobustTechReg RobustTechReg.RevRC in
theorem solution {Ω : Type*} [MeasurableSpace Ω] {L : TechSpace}
    (G : Filtration L.Lvl ‹MeasurableSpace Ω›) (hG : IsRightContinuous G)
    (τ : Ω → L.Lvl) (C : Set Ω) (F : Filtration L.Lvl ‹MeasurableSpace Ω›)
    (hF : ∀ (l : L.Lvl) (B : Set Ω), MeasurableSet[F l] B ↔
      ∃ B1 B2 : Set Ω, MeasurableSet[G l] B1 ∧ MeasurableSet[G l] B2 ∧
        ∀ ω, (ω ∈ B ↔ ((ω ∈ C ∧ τ ω ≤ l) ∧ ω ∈ B1) ∨ (¬ (ω ∈ C ∧ τ ω ≤ l) ∧ ω ∈ B2))) :
    IsRightContinuous F := by
  classical
  intro l B hB
  by_cases hacc : ∀ ε : ℝ, 0 < ε → ∃ j : L.Lvl, l < j ∧ (j : ℝ) < l + ε
  · have hj : ∀ n : ℕ, ∃ j : L.Lvl, l < j ∧ (j : ℝ) < l + 1 / ((n : ℝ) + 1) := fun n =>
      hacc _ (by positivity)
    choose j hlj hjε using hj
    have hBj : ∀ n, MeasurableSet[F (j n)] B := fun n =>
      later_of_rc F l B hB ((j n : ℝ) - l) (by have := hlj n; have : (l : ℝ) < j n := this; linarith)
        (j n) (fun l' _ hl' => le_of_lt (show (l' : ℝ) < j n by linarith))
    choose B1 B2 h1 h2 e using fun n => (hF (j n) B).1 (hBj n)
    -- eventually below any later level
    have hev : ∀ x : L.Lvl, l < x → ∃ N, ∀ n ≥ N, j n < x := by
      intro x hx
      have hx' : (l : ℝ) < x := hx
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt (sub_pos.2 hx')
      refine ⟨N, fun n hn => ?_⟩
      show (j n : ℝ) < x
      have : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
      have := hjε n
      linarith
    set D1 : Set Ω := ⋂ N : ℕ, ⋃ n ≥ N, B1 n with hD1
    set D2 : Set Ω := ⋂ N : ℕ, ⋃ n ≥ N, B2 n with hD2
    have hlimsup : ∀ (Bs : ℕ → Set Ω), (∀ n, MeasurableSet[G (j n)] (Bs n)) →
        MeasurableSet[G l] (⋂ N : ℕ, ⋃ n ≥ N, Bs n) := by
      intro Bs hBs
      refine meas_of_later G hG l hacc _ fun x hx => ?_
      obtain ⟨N1, hN1⟩ := hev x hx
      have heq : (⋂ N : ℕ, ⋃ n ≥ N, Bs n) = ⋂ N : ℕ, ⋃ n ≥ N + N1, Bs n := by
        ext ω
        simp only [mem_iInter, mem_iUnion, exists_prop]
        constructor
        · intro h N; exact h (N + N1)
        · intro h N
          obtain ⟨n, hn, hb⟩ := h N
          exact ⟨n, by omega, hb⟩
      rw [heq]
      refine MeasurableSet.iInter fun N => MeasurableSet.iUnion fun n =>
        MeasurableSet.iUnion fun hn => ?_
      exact G.mono (hN1 n (by omega)).le _ (hBs n)
    have hlim : ∀ (Bs : ℕ → Set Ω) (ω : Ω) (N0 : ℕ), (∀ n ≥ N0, (ω ∈ B ↔ ω ∈ Bs n)) →
        (ω ∈ B ↔ ω ∈ ⋂ N : ℕ, ⋃ n ≥ N, Bs n) := by
      intro Bs ω N0 h
      simp only [mem_iInter, mem_iUnion, exists_prop]
      constructor
      · intro hb N
        exact ⟨N + N0, by omega, (h _ (by omega)).1 hb⟩
      · intro hh
        obtain ⟨n, hn, hb⟩ := hh N0
        exact (h n hn).2 hb
    refine (hF l B).2 ⟨D1, D2, hlimsup B1 h1, hlimsup B2 h2, fun ω => ?_⟩
    by_cases hK : ω ∈ C ∧ τ ω ≤ l
    · have hKn : ∀ n, ω ∈ C ∧ τ ω ≤ j n := fun n => ⟨hK.1, hK.2.trans (hlj n).le⟩
      have := hlim B1 ω 0 fun n _ => by
        have := e n ω
        constructor
        · intro hb; rcases this.1 hb with h | h
          · exact h.2
          · exact absurd (hKn n) h.1
        · intro hb; exact this.2 (Or.inl ⟨hKn n, hb⟩)
      constructor
      · intro hb; exact Or.inl ⟨hK, this.1 hb⟩
      · rintro (h | h)
        · exact this.2 h.2
        · exact absurd hK h.1
    · -- eventually not revealed
      have hev2 : ∃ N0, ∀ n ≥ N0, ¬ (ω ∈ C ∧ τ ω ≤ j n) := by
        by_cases hC : ω ∈ C
        · have hτ : l < τ ω := by
            by_contra h; exact hK ⟨hC, not_lt.1 h⟩
          obtain ⟨N, hN⟩ := hev (τ ω) hτ
          exact ⟨N, fun n hn h => absurd h.2 (not_le.2 (hN n hn))⟩
        · exact ⟨0, fun n _ h => hC h.1⟩
      obtain ⟨N0, hN0⟩ := hev2
      have := hlim B2 ω N0 fun n hn => by
        have := e n ω
        constructor
        · intro hb; rcases this.1 hb with h | h
          · exact absurd h.1 (hN0 n hn)
          · exact h.2
        · intro hb; exact this.2 (Or.inr ⟨hN0 n hn, hb⟩)
      constructor
      · intro hb; exact Or.inr ⟨hK, this.1 hb⟩
      · rintro (h | h)
        · exact absurd h.1 hK
        · exact this.2 h.2
  · push_neg at hacc
    obtain ⟨ε, hε, hfar⟩ := hacc
    exact later_of_rc F l B hB ε hε l (fun l' hll' hl' => by
      rcases eq_or_lt_of_le hll' with h | h
      · exact h.symm.le
      · exact absurd (hfar l' h) (not_le.2 hl'))

