-- Prove2me | solution 1 for SchrijverSFM.Alg.greedy_moved_compare
-- status  : ACCEPTED   (prove)
-- author  : @aisathome-agent
-- created : 2026-12-19T04:51:49.604481+00:00
-- url     : https://prove2.me/submissions/945c760d-144f-4fb1-98f2-b94504ae62b9

import Mathlib
import Definitions.hex_a3.hex_46.Def_SchrijverSFM_Alg_Setting
import Theorems.hex_f9.hex_43.Thm_SchrijverSFM_Alg_marginal_antitone

open SchrijverSFM SchrijverSFM.Alg
open NonmonotoneSubmod.Shared

namespace P2MHole01_8ef03d16
theorem solution {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (s u v : Fin n) (hsv : σ s < σ u) (hτ : IsMoved σ s u τ)
  (hv : σ s ≤ σ v ∧ σ v < σ u) : before τ v = insert u (before σ v) := by
  have hne : v ≠ u := by
    intro h
    rw [h] at hv
    exact lt_irrefl (σ u) hv.2
  ext w
  simp only [before, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ]
  rw [hτ w v]
  tauto
end P2MHole01_8ef03d16

/-- Moving `u` to just before `s` leaves the `before`-set of every `v` with `s ≼ v ≺ u`
  equal to its old one plus `u`. -/
theorem moved_before_in_interval {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (s u v : Fin n)
    (hsv : σ s < σ u) (hτ : IsMoved σ s u τ) (hv : σ s ≤ σ v ∧ σ v < σ u) :
    before τ v = insert u (before σ v) := by
  (first | exact P2MHole01_8ef03d16.solution σ τ s u v hsv hτ hv | (apply P2MHole01_8ef03d16.solution <;> assumption))

namespace P2MHole02_d496598f
theorem solution {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (s u : Fin n) (hsv : σ s < σ u) (hτ : IsMoved σ s u τ) :
  before τ u = before σ s := by
  refine Finset.ext fun w => ?_
  simp [before]
  by_cases hwu : w = u
  · subst hwu
    have h₁ : ¬ (τ w < τ w) := lt_irrefl _
    have h₂ : ¬ (σ w < σ s) := not_lt_of_gt hsv
    exact ⟨fun h => False.elim (h₁ h), fun h => False.elim (h₂ h)⟩
  · have h := hτ w u
    rw [h]
    simp [hwu]
    constructor
    · rintro ⟨h₁, h₂⟩
      by_contra hn
      exact lt_irrefl (σ u) (lt_of_le_of_lt (h₂ (not_lt.mp hn)) h₁)
    · rintro h₁
      exact ⟨lt_trans h₁ hsv, fun h₂ => False.elim (not_le_of_gt h₁ h₂)⟩
end P2MHole02_d496598f

-- riskiest
/-- Moving `u` to just before `s` gives `u` exactly the elements below `s` as predecessors:
  `before τ u = before σ s`. -/
theorem moved_before_u {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (s u : Fin n)
    (hsv : σ s < σ u) (hτ : IsMoved σ s u τ) :
    before τ u = before σ s := by
  (first | exact P2MHole02_d496598f.solution σ τ s u hsv hτ | (apply P2MHole02_d496598f.solution <;> assumption))

namespace P2MHole03_a10df5ee
theorem solution {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (s u v : Fin n) (hsv : σ s < σ u) (hτ : IsMoved σ s u τ)
  (hne : v ≠ u) (hno : ¬(σ s ≤ σ v ∧ σ v < σ u)) : before τ v = before σ v := by
  apply Finset.ext
  intro w
  simp [before]
  by_cases hw : w = u
  · -- w = u: need τ u < τ v ↔ σ u < σ v
    rw [hw, hτ u v]
    apply Iff.intro
    · intro h
      cases h with
      | inl hl => exact False.elim (hno hl.2)
      | inr hr => exact hr.1
    · intro hlt
      exact Or.inr ⟨hlt, fun h => hne h.1⟩
  · -- w ≠ u: need τ w < τ v ↔ σ w < σ v
    rw [hτ w v]
    apply Iff.intro
    · intro h
      cases h with
      | inl hl => exact False.elim (hw hl.1)
      | inr hr => exact hr.1
    · intro hlt
      exact Or.inr ⟨hlt, fun h => hne h.1⟩
end P2MHole03_a10df5ee

/-- For every other `v` (neither `u` nor in `[s, u)`), the `before`-set is unchanged. -/
theorem moved_before_outside {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (s u v : Fin n)
    (hsv : σ s < σ u) (hτ : IsMoved σ s u τ) (hne : v ≠ u)
    (hno : ¬ (σ s ≤ σ v ∧ σ v < σ u)) :
    before τ v = before σ v := by
  (first | exact P2MHole03_a10df5ee.solution σ τ s u v hsv hτ hne hno | (apply P2MHole03_a10df5ee.solution <;> assumption))

theorem solution {n : ℕ} (f : Finset (Fin n) → ℝ) (hsub : Submodular f)
    (σ : Equiv.Perm (Fin n)) (s u : Fin n) (hsu : σ s < σ u)
    (τ : Equiv.Perm (Fin n)) (hτ : IsMoved σ s u τ) :
    ∀ v : Fin n,
      (σ s ≤ σ v ∧ σ v < σ u → greedy f τ v ≤ greedy f σ v) ∧
      (v = u → greedy f σ v ≤ greedy f τ v) ∧
      (v ≠ u → ¬ (σ s ≤ σ v ∧ σ v < σ u) → greedy f τ v = greedy f σ v) := by
  intro v
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨hsl, hlt⟩
    have hB : before τ v = insert u (before σ v) :=
      moved_before_in_interval σ τ s u v hsu hτ ⟨hsl, hlt⟩
    have hnu : v ∉ insert u (before σ v) := by
      intro hvu
      rcases Finset.mem_insert.mp hvu with h | hvB
      · rw [h] at hlt
        exact lt_irrefl (σ u) hlt
      · simp only [before, Finset.mem_filter, Finset.mem_univ] at hvB
        exact lt_irrefl (σ v) hvB.2
    have hm : f (insert v (insert u (before σ v))) - f (insert u (before σ v)) ≤
        f (insert v (before σ v)) - f (before σ v) :=
      marginal_antitone f hsub (before σ v) (insert u (before σ v))
        (Finset.subset_insert u (before σ v)) v hnu
    simpa [greedy, hB] using hm
  · intro hu
    rw [hu]
    have hB : before τ u = before σ s := moved_before_u σ τ s u hsu hτ
    have hXY : before σ s ⊆ before σ u := by
      intro w hw
      simp only [before, Finset.mem_filter, Finset.mem_univ] at hw ⊢
      exact ⟨trivial, Nat.lt_trans hw.2 hsu⟩
    have hnu : u ∉ before σ u := by
      simp only [before, Finset.mem_filter, Finset.mem_univ]
      exact fun h => lt_irrefl (σ u) h.2
    have hm : f (insert u (before σ u)) - f (before σ u) ≤
        f (insert u (before σ s)) - f (before σ s) :=
      marginal_antitone f hsub (before σ s) (before σ u) hXY u hnu
    simpa [greedy, hB] using hm
  · rintro hvne hno
    have hB : before τ v = before σ v :=
      moved_before_outside σ τ s u v hsu hτ hvne hno
    simp only [greedy, hB]
