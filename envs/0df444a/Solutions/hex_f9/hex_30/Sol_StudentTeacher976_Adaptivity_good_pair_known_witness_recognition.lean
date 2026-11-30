-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.good_pair_known_witness_recognition
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T07:35:50.327168+00:00
-- url     : https://prove2.me/submissions/f8e8d408-60c4-4b51-a684-0b1ec7931d3a

import Theorems.hex_19.hex_ce.Thm_StudentTeacher976_Adaptivity_fixed_teacher_good_pair_count
import Theorems.hex_2d.hex_a2.Thm_StudentTeacher976_Adaptivity_known_witness_simulation_complete_of_short_trace

set_option autoImplicit false

section
set_option autoImplicit false
open scoped Classical
namespace StudentTeacher976.Adaptivity.GoodPairRecognition
open AdviceRecognizer

/-- A good pair itself supplies the shortness needed by Algorithm 1's simulation. -/
theorem complete {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (f : TupleStudent) (n k q : ℕ) (hk : 0 < k) (hq : 0 < q)
    (hs : TupleStudentShape W n k q f) (S : Finset Word) (x : Word)
    (hg : GoodPair W n k q f S x) (wit : Word → Word)
    (hknown : ∀ a ∈ S, leastWitness W a = some (wit a)) :
    recognizes W f q (orderedInput S x) x wit k 0 [] = true := by
  classical
  have hnot : x ∉ S := hg.2.2.2.1
  let V := insert x S
  have hVpos : ∀ a ∈ V, a ∈ positiveInputs W n := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact hg.2.2.1
    · exact hg.2.1 a ha
  have hVcard : V.card = k := by
    rw [Finset.card_insert_of_notMem hnot,hg.1]
    omega
  have he := (fixed_teacher_good_pair_count W f n k q hq hs V hVpos hVcard).2
  have hgood : 0 < (V.filter fun a => GoodPair W n k q f (V.erase a) a).card := by
    apply Finset.card_pos.mpr
    refine ⟨x,Finset.mem_filter.mpr ⟨by simp [V],?_⟩⟩
    simpa [V,Finset.erase_insert hnot] using hg
  rw [he] at hgood
  have hshort : (fixedTrace W f q (orderedInput S x) k).length < k := by
    change (fixedTrace W f q (V.sort (·≤·)) k).length < k
    convert (Nat.sub_pos_iff_lt.mp hgood) using 1 <;> congr 6
  apply known_witness_simulation_complete_of_short_trace W f q (orderedInput S x) x wit k
    (by simp [orderedInput]) hg.2.2.1.2 hshort hg.2.2.2.2
  intro a ha hax
  have hSa : a ∈ S := by
    have hh : a = x ∨ a ∈ S := by simpa [orderedInput] using ha
    exact hh.resolve_left hax
  exact hknown a hSa
end StudentTeacher976.Adaptivity.GoodPairRecognition
end

section
open StudentTeacher976.Adaptivity StudentTeacher976.Adaptivity.AdviceRecognizer
theorem solution {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (f : TupleStudent) (n k q : ℕ) (hk : 0 < k) (hq : 0 < q)
    (hs : TupleStudentShape W n k q f) (S : Finset Word) (x : Word)
    (hg : GoodPair W n k q f S x) (wit : Word → Word)
    (hknown : ∀ a ∈ S, leastWitness W a = some (wit a)) :
    recognizes W f q (orderedInput S x) x wit k 0 [] = true := GoodPairRecognition.complete W f n k q hk hq hs S x hg wit hknown
end
