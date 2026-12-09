-- Prove2me | solution 1 for BB5.S4_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-09T16:34:55.598653+00:00
-- url     : https://prove2.me/submissions/47706ebb-27b7-4ec2-b195-923860fd6489

import Mathlib
import Definitions.hex_06.hex_a4.Def_FCP_BusyBeaver

open FCP.BusyBeaver


/-- Brady's 4-state champion `1RB1LB_1LA0LC_---1LD_1RD0RA` (states A–D are 0–3,
`true` = 1 / move right, `none` = halt). -/
def champ4 : TM 4 where
  trans
    | 0, false => (true, true, some 1)
    | 0, true => (true, false, some 1)
    | 1, false => (true, false, some 0)
    | 1, true => (false, false, some 2)
    | 2, false => (true, true, none)
    | 2, true => (true, false, some 3)
    | 3, false => (true, true, some 3)
    | 3, true => (false, true, some 0)

/-- The champion is still running after each of the first 106 steps. -/
theorem champ4_alive : ∀ s < 107, (run champ4 (init (by omega)) s).isSome = true := by
  decide +kernel

/-- The champion has halted after 107 steps. -/
theorem champ4_dead : (run champ4 (init (by omega)) 107).isNone = true := by
  decide +kernel

theorem champ4_halts : HaltsIn champ4 (init (by omega)) 107 := by
  refine ⟨Option.isNone_iff_eq_none.mp champ4_dead, fun s hs h => ?_⟩
  have := champ4_alive s hs
  rw [h] at this
  exact Bool.false_ne_true this

/-- A machine started from a fixed configuration has at most one halting time. -/
private lemma haltsIn_unique {n : ℕ} {M : TM n} {c : Config n} {t₁ t₂ : ℕ}
    (h₁ : HaltsIn M c t₁) (h₂ : HaltsIn M c t₂) : t₁ = t₂ := by
  rcases lt_trichotomy t₁ t₂ with hlt | heq | hgt
  · exact (h₂.2 t₁ hlt h₁.1).elim
  · exact heq
  · exact (h₁.2 t₂ hgt h₂.1).elim

/-- The starting configuration does not depend on the proof that `0 < n`. -/
private lemma init_proof_irrel {n : ℕ} (h₁ h₂ : 0 < n) : init h₁ = init h₂ := by
  simp [init]

/-- The halting time of a machine, or 0 if it never halts. -/
private noncomputable def haltTime (M : TM 4) : ℕ := by
  classical
  exact if h : ∃ (hp : 0 < 4) (t : ℕ), HaltsIn M (init hp) t then
    Classical.choose (Classical.choose_spec h)
  else 0

theorem solution : 107 ≤ FCP.BusyBeaver.BB 4 := by
  let S : Set ℕ := {t : ℕ | ∃ (M : TM 4) (hp : 0 < 4), HaltsIn M (init hp) t}
  let _ : Finite (TM 4) :=
    Finite.of_injective (fun M : TM 4 => M.trans) (by
      intro a b h
      cases a
      cases b
      simp_all)
  have hsub : S ⊆ Set.range haltTime := by
    intro t ht
    rcases ht with ⟨M, hp, hhal⟩
    refine ⟨M, ?_⟩
    have hM : ∃ (hp : 0 < 4) (t : ℕ), HaltsIn M (init hp) t := ⟨hp, t, hhal⟩
    rw [haltTime, dif_pos hM]
    have hfhal : HaltsIn M (init (Classical.choose hM))
        (Classical.choose (Classical.choose_spec hM)) :=
      Classical.choose_spec (Classical.choose_spec hM)
    apply haltsIn_unique hfhal
    simpa [init_proof_irrel] using hhal
  have hfin : S.Finite := (Set.finite_range haltTime).subset hsub
  have hbdd : BddAbove S := hfin.bddAbove
  have hmem : 107 ∈ S := by
    exact ⟨champ4, by omega, champ4_halts⟩
  simpa [S, FCP.BusyBeaver.BB] using (le_csSup hbdd hmem)

