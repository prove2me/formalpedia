-- Prove2me | solution 4 for StudentTeacher976.Adaptivity.good_pair_exists_without_uniformity
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T04:02:46.406974+00:00
-- url     : https://prove2.me/submissions/d821e303-d616-4e84-b731-74b2442b93f1

import Theorems.hex_19.hex_ce.Thm_StudentTeacher976_Adaptivity_fixed_teacher_good_pair_count
import Theorems.hex_30.hex_6a.Thm_StudentTeacher976_Adaptivity_fixed_teacher_trace_short

set_option autoImplicit false

section
open StudentTeacher976.Adaptivity
attribute [local instance] Classical.propDecidable
theorem solution (i : ℕ) (L : Language) (W : WitnessPresentation i L)
    (r q : ℕ → ℕ) (hr : AdmissibleRounds r) (hq : AdmissibleQueries q)
    (n k : ℕ) (hsize : k = resource r (n * k))
    (f : TupleStudent)
    (hshape : TupleStudentShape W n k (resource q (n * k)) f)
    (hsolve : TupleStudentWins W n k (resource q (n * k)) (normalize W f))
    (V : Finset Word) (hV : ∀ x ∈ V, x ∈ positiveInputs W n) (hcard : V.card = k) :
    ∃ x ∈ V, GoodPair W n k (resource q (n * k)) f (V.erase x) x := by
  let X := V.sort (·≤·)
  classical
  have hX : TupleShape n k X := by
    refine ⟨by simp [X,hcard],?_⟩
    intro x hx
    exact (hV x (by simpa [X] using hx)).1
  have hqpos : 0<resource q (n*k) := by
    have h := hq.2.1 (max 1 (n*k)) (by omega)
    change 0<q (max 1 (n*k))
    omega
  have hshort := fixed_teacher_trace_short W f n k (resource q (n*k)) X hX hshape hsolve
  have hcount := (fixed_teacher_good_pair_count W f n k (resource q (n*k)) hqpos hshape V hV hcard).2
  have hpos : 0<(V.filter fun x=>GoodPair W n k (resource q (n*k)) f (V.erase x) x).card := by
    rw [hcount]
    simpa only [X] using Nat.sub_pos_of_lt hshort
  obtain ⟨x,hx⟩ := Finset.card_pos.mp hpos
  exact ⟨x,(Finset.mem_filter.mp hx).1,(Finset.mem_filter.mp hx).2⟩
end
