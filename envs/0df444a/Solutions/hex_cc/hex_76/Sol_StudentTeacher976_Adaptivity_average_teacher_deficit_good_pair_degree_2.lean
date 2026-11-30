-- Prove2me | solution 2 for StudentTeacher976.Adaptivity.average_teacher_deficit_good_pair_degree
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T07:48:21.467071+00:00
-- url     : https://prove2.me/submissions/6ba89efe-f5e7-446e-8341-f82faa5aba80

import Theorems.hex_09.hex_a0.Thm_StudentTeacher976_Adaptivity_scaled_average_teacher_deficit_good_pair_degree

set_option autoImplicit false

section
set_option autoImplicit false
open StudentTeacher976.Adaptivity
open scoped BigOperators Classical
theorem solution {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (f : TupleStudent) (n k q d : ℕ) (hk : 0<k) (hq : 0<q)
    (hs : TupleStudentShape W n k q f) (U : Finset Word)
    (hU : ∀x∈U,x∈positiveInputs W n) (hku : k≤U.card)
    (haverage : U.card.choose k*d ≤
      ∑ V ∈ U.powersetCard k, (k-(fixedTrace W f q (V.sort (·≤·)) k).length)) :
    ∃S⊆U,S.card=k-1 ∧
      d*(U.card-k+1)≤k*(U.filter fun x=>x∉S ∧ GoodPair W n k q f S x).card := by
  have hscaled : U.card.choose k*d ≤ 1 *
      (∑ V ∈ U.powersetCard k, (k-(fixedTrace W f q (V.sort (·≤·)) k).length)) := by
    simpa only [Nat.one_mul] using haverage
  simpa only [Nat.one_mul] using
    scaled_average_teacher_deficit_good_pair_degree W f n k q d 1 hk hq hs U hU hku hscaled
end
