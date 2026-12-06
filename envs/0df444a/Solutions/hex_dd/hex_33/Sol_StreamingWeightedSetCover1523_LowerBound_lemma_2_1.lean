-- Prove2me | solution 1 for StreamingWeightedSetCover1523.LowerBound.lemma_2_1
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T05:57:30.306078+00:00
-- url     : https://prove2.me/submissions/53dbafff-5f6a-4b82-af10-e7cc472b5dab

import Definitions.hex_eb.hex_57.Def_StreamingWeightedSetCover1523_LowerBound_HardInstance

open MeasureTheory Filter Topology
open scoped BigOperators ENNReal

namespace StreamingWeightedSetCover1523.LowerBound

namespace L21

theorem hfun_zero (k : ℕ) : hfun k 0 = 1 := by
  simp [hfun]

theorem zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

theorem lemma_2_1' (v M k : ℕ) (A : Mat v M) (i j : Fin M) (hij : i ≠ j)
    (K : Finset (Fin M)) (hK : K.card = k) (Z : Vec v) (hZ : maskProb k A K Z ≠ 0)
    (W : Fin M → Vec v) :
    let I := inst k A (Function.update W j (1 + W i + Z))
    let F : Finset (Ident M) := K.map Function.Embedding.inl ∪ {Sum.inr i, Sum.inr j}
    I.IsCover F ∧ I.cost F ≤ 3 * (k : ℝ) := by
  intro I F
  have hcov : ∀ e : Fin v, Z e = 1 → ∃ j' ∈ K, A e j' = true := by
    intro e he
    have hf := (Finset.prod_ne_zero_iff.1 hZ) e (Finset.mem_univ _)
    rw [if_pos he] at hf
    by_contra hno
    push Not at hno
    have h0 : coverCount A K e = 0 := by
      unfold coverCount
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x hx; simp [hno x hx]
    rw [h0, hfun_zero] at hf
    exact hf (by norm_num)
  refine ⟨fun u => ?_, ?_⟩
  · obtain ⟨e, c⟩ := u
    by_cases h1 : c = W i e
    · refine ⟨Sum.inr i, by simp [F], ?_⟩
      show (e, c) ∈ transversal (Function.update W j (1 + W i + Z) i)
      rw [Function.update_of_ne hij]
      simp [transversal, h1]
    · by_cases h2 : c = (1 + W i + Z) e
      · refine ⟨Sum.inr j, by simp [F], ?_⟩
        show (e, c) ∈ transversal (Function.update W j (1 + W i + Z) j)
        rw [Function.update_self]
        simp [transversal, h2]
      · have hZe : Z e = 1 := by
          rcases zmod2_cases c with hc | hc <;> rcases zmod2_cases (W i e) with hw | hw <;>
            rcases zmod2_cases (Z e) with hz | hz <;>
            simp_all [Pi.add_apply] <;> (revert h2; decide)
        obtain ⟨j', hj', hA⟩ := hcov e hZe
        refine ⟨Sum.inl j', by simp [F, hj'], ?_⟩
        show (e, c) ∈ cheapSet A j'
        simp [cheapSet, hA]
  · have hdisj : Disjoint (K.map Function.Embedding.inl) ({Sum.inr i, Sum.inr j} : Finset (Ident M)) := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      simp only [Finset.mem_map, Function.Embedding.inl_apply] at hx
      obtain ⟨y, -, rfl⟩ := hx
      simp at hx'
    show ∑ x ∈ F, I.weight x ≤ 3 * (k : ℝ)
    rw [Finset.sum_union hdisj, Finset.sum_pair (by simpa using hij), Finset.sum_map]
    simp only [I, inst, Function.Embedding.inl_apply, Finset.sum_const, hK, nsmul_eq_mul, mul_one]
    linarith

end L21

end StreamingWeightedSetCover1523.LowerBound

open StreamingWeightedSetCover1523.LowerBound in
theorem solution (v M k : ℕ) (A : Mat v M) (i j : Fin M) (hij : i ≠ j)
    (K : Finset (Fin M)) (hK : K.card = k) (Z : Vec v) (hZ : maskProb k A K Z ≠ 0)
    (W : Fin M → Vec v) :
    let I := inst k A (Function.update W j (1 + W i + Z))
    let F : Finset (Ident M) := K.map Function.Embedding.inl ∪ {Sum.inr i, Sum.inr j}
    I.IsCover F ∧ I.cost F ≤ 3 * (k : ℝ) :=
  L21.lemma_2_1' v M k A i j hij K hK Z hZ W

#print axioms solution
