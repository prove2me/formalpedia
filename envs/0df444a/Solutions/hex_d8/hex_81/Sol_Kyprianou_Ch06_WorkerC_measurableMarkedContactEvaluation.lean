-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.measurableMarkedContactEvaluation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T20:06:16.878904+00:00
-- url     : https://prove2.me/submissions/ccb5c6ef-c49f-4a33-a885-d0b232b02eb5

import Theorems.hex_a7.hex_c8.Thm_Kyprianou_Ch06_WorkerC_markedClockSampleCountThreshold
import Theorems.hex_c5.hex_ee.Thm_Kyprianou_Ch06_WorkerC_measurableInverseEvaluation
import Theorems.hex_1e.hex_b6.Thm_Kyprianou_Ch06_WorkerC_locallyFiniteContactClockPaths
import Theorems.hex_b7.hex_61.Thm_AvramDividend_Classical_avram_p4_f15_continuousWithin_positive_rational_witness
open MeasureTheory Set Filter Function
open scoped NNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

/-- Recover the nth contact time and its process value measurably from
a marked clock's coordinate observations, regardless of the mark sizes. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (A : NNReal → Omega → Real) (L : NNReal → Omega → NNReal)
    (hA : ∀ t, Measurable (A t)) (hL : ∀ t, Measurable (L t))
    (n : Nat) :
    ∃ G : Omega → WithTop NNReal × Real, Measurable G ∧
      ∀ (w : Omega) (C : Set NNReal) (M : Nat → NNReal),
        (∀ t : NNReal, (C ∩ Ioc 0 t).Finite) →
        (∀ i, 0 < M i) →
        (∀ t, L t w = ∑ i ∈ Finset.range ((C ∩ Ioc 0 t).ncard+1), M i) →
        (∀ t, ContinuousWithinAt (fun u => A u w) (Ici t) t) →
        let T := sInf ((fun t : NNReal => (t : WithTop NNReal)) ''
          {t | n ≤ (C ∩ Ioc 0 t).ncard})
        (G w).1 = T ∧ (∀ u : NNReal, T = (u : WithTop NNReal) → (G w).2 = A u w) := by
  classical
  obtain ⟨r,hr⟩ := exists_surjective_nat ℚ≥0
  let q (T : NNReal) (j : Nat) : NNReal := match j with
    | 0 => T
    | k+1 => min T (r k : NNReal)
  have hq (T : NNReal) (j : Nat) : q T j ≤ T := by
    cases j with
    | zero => exact le_rfl
    | succ k => exact min_le_left _ _
  have hden (T a b : NNReal) (hab : a < b) (hb : b ≤ T) :
      ∃ j : Nat, a < q T j ∧ q T j < b := by
    obtain ⟨d,had,hdb,_⟩ :=
      AvramDividend.Classical.avram_p4_f15_continuousWithin_positive_rational_witness
        (fun _ : NNReal => (1 : Real)) a b hab zero_lt_one continuousWithinAt_const
    obtain ⟨j,hj⟩ := hr d
    refine ⟨j+1,?_⟩
    change a < min T (r j : NNReal) ∧ min T (r j : NNReal) < b
    rw [hj,min_eq_right (hdb.le.trans hb)]
    exact ⟨had,hdb⟩
  let E (T : NNReal) : Set Omega := {w | ∃ z : Fin (n+1) → Nat,
    Injective (fun i => L (q T (z i)) w)}
  have hE (T : NNReal) : MeasurableSet (E T) := by
    rw [show E T = ⋃ z : Fin (n+1) → Nat, ⋂ i : Fin (n+1), ⋂ j : Fin (n+1),
        {w | L (q T (z i)) w = L (q T (z j)) w → i = j} from by
      ext w; simp [E,Function.Injective]]
    apply MeasurableSet.iUnion
    intro z
    apply MeasurableSet.iInter
    intro i
    apply MeasurableSet.iInter
    intro j
    by_cases hij : i = j
    · simp [hij]
    · simpa only [hij,imp_false,Set.compl_setOf] using
        (measurableSet_eq_fun (hL (q T (z i))) (hL (q T (z j)))).compl
  let K (T : NNReal) (w : Omega) : NNReal := if w ∈ E T then 1 else 0
  have hK (T : NNReal) : Measurable (K T) :=
    measurable_const.ite (hE T) measurable_const
  obtain ⟨G,hG,hval⟩ := Kyprianou.Ch06.WorkerC.measurableInverseEvaluation A K hA hK 0
  refine ⟨G,hG,?_⟩
  intro w C M hfin hpos hclock hrc
  dsimp only
  have he (t : NNReal) : w ∈ E t ↔ n ≤ (C ∩ Ioc 0 t).ncard := by
    change (∃ z : Fin (n+1) → Nat, Injective (fun i => L (q t (z i)) w)) ↔ _
    simp only [hclock]
    exact (Kyprianou.Ch06.WorkerC.markedClockSampleCountThreshold C hfin M hpos
      t (q t) (hq t) rfl (hden t) n).symm
  have hm : Monotone (fun t => K t w) := by
    intro s t hst
    by_cases h : w ∈ E s
    · have h' : w ∈ E t := (he t).mpr ((he s).mp h |>.trans
        ((Kyprianou.Ch06.WorkerC.locallyFiniteContactClockPaths C hfin M).1 hst))
      simp [K,h,h']
    · simp [K,h]
  have hT : inverseLocalTime K 0 w =
      sInf ((fun t : NNReal => (t : WithTop NNReal)) ''
        {t | n ≤ (C ∩ Ioc 0 t).ncard}) := by
    unfold inverseLocalTime
    congr 1
    ext x
    simp only [mem_image,mem_setOf_eq]
    constructor
    · rintro ⟨t,ht,rfl⟩
      have hmem : w ∈ E t := by
        by_contra hn
        simpa [K,hn] using ht
      exact ⟨t,(he t).mp hmem,rfl⟩
    · rintro ⟨t,ht,rfl⟩
      exact ⟨t,by simp [K,(he t).mpr ht],rfl⟩
  obtain ⟨h1,h2⟩ := hval w hm hrc
  rw [hT] at h1 h2
  exact ⟨h1,h2⟩
