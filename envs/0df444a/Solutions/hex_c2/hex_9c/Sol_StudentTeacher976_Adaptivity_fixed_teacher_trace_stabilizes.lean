-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.fixed_teacher_trace_stabilizes
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:08:06.688723+00:00
-- url     : https://prove2.me/submissions/f0f3caca-f47d-4bf6-af60-86f97902936d

import Theorems.hex_30.hex_6a.Thm_StudentTeacher976_Adaptivity_fixed_teacher_trace_short
set_option autoImplicit false
open StudentTeacher976.Adaptivity

private theorem trace_length_le {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (f : TupleStudent) (q : ℕ) (X : List Word) (t : ℕ) :
    (fixedTrace W f q X t).length ≤ t := by
  induction t with
  | zero => simp [fixedTrace]
  | succ t ih =>
    simp only [fixedTrace]
    split
    · omega
    · split <;> simp_all <;> omega

private theorem terminal_before {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (f : TupleStudent) (q : ℕ) (X : List Word) (k : ℕ)
    (hshort : (fixedTrace W f q X k).length < k) :
    ∃ t < k, (fixedTrace W f q X t).length = t ∧
      teacher W X (normalize W f X t
        ((fixedTrace W f q X t).map fun z => List.replicate q z)) = none := by
  induction k with
  | zero => simp at hshort
  | succ k ih =>
    by_cases hs : (fixedTrace W f q X k).length < k
    · obtain ⟨t,ht,hlen,hterm⟩ := ih hs
      exact ⟨t,by omega,hlen,hterm⟩
    · have hlen : (fixedTrace W f q X k).length = k := by
        have := trace_length_le W f q X k
        omega
      refine ⟨k,by omega,hlen,?_⟩
      rw [fixedTrace, if_neg hs] at hshort
      cases ht : teacher W X (normalize W f X k
          ((fixedTrace W f q X k).map fun z => List.replicate q z)) with
      | none => rfl
      | some z => simp [ht,hlen] at hshort

/-- The fixed teacher reaches a terminal round and no later budget adds a reply. -/
theorem solution {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (f : TupleStudent) (n k q : ℕ) (X : List Word) (hX : TupleShape n k X)
    (hshape : TupleStudentShape W n k q f)
    (hwin : TupleStudentWins W n k q (normalize W f)) :
    ∃ t < k, (fixedTrace W f q X t).length = t ∧
      teacher W X (normalize W f X t
        ((fixedTrace W f q X t).map fun z => List.replicate q z)) = none ∧
      ∀ s : ℕ, t ≤ s → fixedTrace W f q X s = fixedTrace W f q X t := by
  obtain ⟨t,ht,hlen,hterm⟩ := terminal_before W f q X k
    (fixed_teacher_trace_short W f n k q X hX hshape hwin)
  refine ⟨t,ht,hlen,hterm,?_⟩
  have stable : ∀ d : ℕ, fixedTrace W f q X (t+d) = fixedTrace W f q X t := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Nat.add_succ, fixedTrace, ih]
      cases d with
      | zero => simp only [Nat.add_zero, hlen, lt_self_iff_false, if_false, hterm]
      | succ d => rw [if_pos (by omega)]
  intro s hs
  simpa only [Nat.add_sub_of_le hs] using stable (s-t)
