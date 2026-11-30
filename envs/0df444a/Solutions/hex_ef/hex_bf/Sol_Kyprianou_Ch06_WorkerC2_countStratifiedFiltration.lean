-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC2.countStratifiedFiltration
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T07:17:30.963256+00:00
-- url     : https://prove2.me/submissions/3b242020-f170-499a-b00b-f18eb3b86354

import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06

/-- Count-stratified filtration revealing only the mark prefix at each time. -/
theorem solution {Omega : Type} [m : MeasurableSpace Omega]
    (P : Measure Omega) (H : NNReal → Nat → MeasurableSpace Omega)
    (N : NNReal → Omega → Nat) (M : Nat → Omega → NNReal)
    (hH : ∀ j, Monotone (fun t => H t j))
    (hJ : ∀ t, Monotone (H t)) (hHm : ∀ t j, H t j ≤ m)
    (hNull : ∀ t j A, P A = 0 → MeasurableSet[H t j] A)
    (hN : ∀ t j, Measurable[H t j] (N t))
    (hMono : ∀ w, Monotone (fun t => N t w))
    (hM : ∀ t j i, i ≤ j → Measurable[H t j] (M i)) :
    ∃ G : NNReal → MeasurableSpace Omega,
      IsFiltration G ∧
      (∀ t A, P A = 0 → MeasurableSet[G t] A) ∧
      (∀ t, H t 0 ≤ G t) ∧
      (∀ t i A, MeasurableSet A →
        MeasurableSet[G t] {w | i ≤ N t w ∧ M i w ∈ A}) ∧
      (∀ t, Measurable[G t]
        (fun w => ∑ i ∈ Finset.range (N t w+1), M i w)) ∧
      (∀ t B, MeasurableSet[G t] B → ∀ j,
        MeasurableSet[H t j] (B ∩ {w | N t w = j})) := by
  classical
  let C (t : NNReal) (j : Nat) : Set Omega := {w | N t w = j}
  have hC (t : NNReal) (j k : Nat) : MeasurableSet[H t j] (C t k) :=
    measurableSet_eq_fun (hN t j) measurable_const
  let G (t : NNReal) : MeasurableSpace Omega :=
    { MeasurableSet' := fun A => ∀ j, MeasurableSet[H t j] (A ∩ C t j)
      measurableSet_empty := by intro j; simp
      measurableSet_compl := by
        intro A hA j
        rw [show Aᶜ ∩ C t j = C t j \ (A ∩ C t j) from by ext w; simp; tauto]
        exact (hC t j j).diff (hA j)
      measurableSet_iUnion := by
        intro A hA j
        rw [show (⋃ n, A n) ∩ C t j = ⋃ n, A n ∩ C t j from by
          ext w; simp]
        exact MeasurableSet.iUnion fun n => hA n j }
  have hGm (t : NNReal) : G t ≤ m := by
    intro A hA
    change ∀ j, MeasurableSet[H t j] (A ∩ C t j) at hA
    rw [show A = ⋃ j, A ∩ C t j from by
      ext w; simp [C]]
    exact MeasurableSet.iUnion fun j => hHm t j _ (hA j)
  have hGmono : Monotone G := by
    intro s t hst A hA
    change ∀ j, MeasurableSet[H s j] (A ∩ C s j) at hA
    change ∀ j, MeasurableSet[H t j] (A ∩ C t j)
    intro j
    have he : A ∩ C t j = ⋃ k : Fin (j+1), (A ∩ C s k.val) ∩ C t j := by
      ext w
      constructor
      · intro hw
        have hle : N s w ≤ j := (hMono w hst).trans_eq hw.2
        refine mem_iUnion.mpr ⟨⟨N s w,Nat.lt_succ_of_le hle⟩,?_⟩
        exact ⟨⟨hw.1,rfl⟩,hw.2⟩
      · intro hw
        obtain ⟨k,hk⟩ := mem_iUnion.mp hw
        exact ⟨hk.1.1,hk.2⟩
    rw [he]
    exact MeasurableSet.iUnion fun k =>
      ((hJ t (Nat.le_of_lt_succ k.isLt)) _ (hH k.val hst _ (hA k.val))).inter (hC t j j)
  refine ⟨G,⟨hGmono,hGm⟩,?_,?_,?_,?_,?_⟩
  · intro t A hA j
    exact hNull t j _ (measure_mono_null inter_subset_left hA)
  · intro t A hA j
    exact (hJ t (Nat.zero_le j) _ hA).inter (hC t j j)
  · intro t i A hA j
    by_cases hij : i ≤ j
    · have he : {w | i ≤ N t w ∧ M i w ∈ A} ∩ C t j =
          (M i ⁻¹' A) ∩ C t j := by
        ext w
        change (i ≤ N t w ∧ M i w ∈ A) ∧ N t w = j ↔
          M i w ∈ A ∧ N t w = j
        constructor
        · exact fun h => ⟨h.1.2,h.2⟩
        · exact fun h => ⟨⟨h.2.symm ▸ hij,h.1⟩,h.2⟩
      rw [he]
      exact ((hM t j i hij) hA).inter (hC t j j)
    · have he : {w | i ≤ N t w ∧ M i w ∈ A} ∩ C t j = ∅ := by
        ext w
        change (i ≤ N t w ∧ M i w ∈ A) ∧ N t w = j ↔ False
        exact ⟨fun h => hij (h.2 ▸ h.1.1),False.elim⟩
      rw [he]
      exact @MeasurableSet.empty Omega (H t j)
  · intro t A hA j
    let S : Omega → NNReal := fun w => ∑ i ∈ Finset.range (j+1), M i w
    have hS : Measurable[H t j] S := by
      apply Finset.measurable_sum
      intro i hi
      exact hM t j i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    have he : (fun w => ∑ i ∈ Finset.range (N t w+1), M i w) ⁻¹' A ∩ C t j =
        S ⁻¹' A ∩ C t j := by
      ext w
      change ((∑ i ∈ Finset.range (N t w+1), M i w) ∈ A ∧ N t w = j) ↔
        (S w ∈ A ∧ N t w = j)
      constructor <;> intro h <;> exact ⟨by simpa [S,h.2] using h.1,h.2⟩
    rw [he]
    exact (hS hA).inter (hC t j j)
  · intro t B hB
    exact hB
