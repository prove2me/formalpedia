-- Prove2me | solution 1 for MetricMinTest.Supplement.theorem_7_3
-- status  : ACCEPTED   (prove)
-- author  : @pets
-- created : 2026-12-09T00:56:35.398495+00:00
-- url     : https://prove2.me/submissions/925febbd-c6b2-4907-a9f5-9a61c98ce97a

import Definitions.hex_dc.hex_a7.Def_MetricMinTest_IsPseudometric
import Definitions.hex_bc.hex_1c.Def_MetricMinTest_infoWorkload
import Definitions.hex_94.hex_cf.Def_MetricMinTest_certWorkload
import Definitions.hex_9d.hex_36.Def_MetricMinTest_Bstar
import Definitions.hex_03.hex_99.Def_MetricMinTest_Supplement_Cstar
import Definitions.hex_f2.hex_9d.Def_MetricMinTest_Supplement_mixedWorkload
import Definitions.hex_9e.hex_de.Def_MetricMinTest_Supplement_singleCoverInf
import Definitions.hex_89.hex_fc.Def_MetricMinTest_Tester_IsValid
import Definitions.hex_33.hex_5d.Def_MetricMinTest_Supplement_IsBallCover
import Definitions.hex_e4.hex_fa.Def_MetricMinTest_Supplement_ballCoverCost
import Theorems.hex_7b.hex_47.Thm_MetricMinTest_Supplement_theorem_D_2
import Definitions.hex_d2.hex_c6.Def_MetricMinTest_IsRCover
import Definitions.hex_b4.hex_be.Def_MetricMinTest_Supplement_twoPhase
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.Data.Real.Basic
import Mathlib.Data.ENat.Lattice
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Probability.ProductMeasure
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.Order.Monotone.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Data.Finset.Range
import Mathlib.Data.EReal.Basic
import Mathlib.Data.ENNReal.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Tactic.FieldSimp
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Definitions.hex_3d.hex_9a.Def_MetricMinTest_Supplement_randBall
import Mathlib.Probability.Independence.Integration
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Data.List.Sort
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.BigOperators
import Theorems.hex_3f.hex_d9.Thm_MetricMinTest_lemma_A_1
import Theorems.hex_04.hex_eb.Thm_MetricMinTest_lemma_B_1


/- RegionalReplay -/
section

 
section
namespace MetricMinTest.Supplement

abbrev Test (ι : Type) := ι × ℝ × ℝ × ℝ × ℕ
def testBudget {ι : Type} (tests : List (Test ι)) : ℕ :=
  (tests.map (fun q => q.2.2.2.2)).sum

theorem seqStatus_terminal_of_budget {ι : Type} (tests : List (Test ι)) (xs : List ℝ)
    (hlen : testBudget tests ≤ xs.length) :
    ∃ b, seqStatus tests xs = Sum.inr b := by
  induction tests generalizing xs with
  | nil => exact ⟨true, rfl⟩
  | cons q qs ih =>
    rcases q with ⟨j,a,eta,beta,N⟩
    change N + testBudget qs ≤ xs.length at hlen
    rw [seqStatus]
    split
    · rename_i n hn
      have hm := List.mem_of_find?_eq_some hn
      have hnN : n ≤ N := by
        have h := List.mem_range'_1.mp hm
        omega
      exact ih (xs.drop n) (by simp only [List.length_drop]; omega)
    · rw [if_pos (by omega : N ≤ xs.length)]
      exact ⟨false,rfl⟩

 
theorem hist_length_if_no_stop {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ)
    (ω : ι → ℕ → ℝ) (alive : ∀ n, T.next ξ (T.hist ξ ω n) ≠ none) (n : ℕ) :
    (T.hist ξ ω n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Tester.hist]
    split
    · rename_i h
      exact (alive n h).elim
    · simp [ih]

theorem hist_take_if_no_stop {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ)
    (ω : ι → ℕ → ℝ) (alive : ∀ n, T.next ξ (T.hist ξ ω n) ≠ none) (k b : ℕ) :
    (T.hist ξ ω (k+b)).take k = T.hist ξ ω k := by
  induction b with
  | zero => simp [hist_length_if_no_stop T ξ ω alive k]
  | succ b ih =>
    rw [Nat.add_succ, Tester.hist]
    split
    · exact ih
    · rw [List.take_append_of_le_length (by rw [hist_length_if_no_stop T ξ ω alive]; omega)]
      exact ih



theorem screening_then_cleanup_stops {ι : Type} [DecidableEq ι] (T : Tester ι)
    (T1 : ℕ) (tests : List (ι × ℝ) → List (Test ι))
    (rule : ∀ ξ h, T1 ≤ h.length →
      T.next ξ h =
        (seqStatus (tests (h.take T1)) ((h.drop T1).map Prod.snd)).elim some (fun _ => none))
    (ξ : T.Ξ) (ω : ι → ℕ → ℝ) :
    T.stopTime ξ ω ≠ ⊤ := by
  intro ht
  have alive (n : ℕ) : T.next ξ (T.hist ξ ω n) ≠ none := by
    intro hn
    have hh : T.stopTime ξ ω ≤ (n : ℕ∞) :=
      iInf_le_of_le n (iInf_le_of_le hn le_rfl)
    rw [ht] at hh
    exact (ENat.natCast_lt_top n).not_ge hh
  let B := testBudget (tests (T.hist ξ ω T1))
  let h := T.hist ξ ω (T1+B)
  have hlen : h.length = T1+B := hist_length_if_no_stop T ξ ω alive _
  have hp : h.take T1 = T.hist ξ ω T1 := hist_take_if_no_stop T ξ ω alive T1 B
  have hB : testBudget (tests (h.take T1)) ≤ ((h.drop T1).map Prod.snd).length := by
    rw [hp, List.length_map, List.length_drop, hlen]
    change B ≤ T1 + B - T1
    omega
  obtain ⟨b,hb⟩ := seqStatus_terminal_of_budget _ _ hB
  have hn := rule ξ h (by omega)
  rw [hb] at hn
  exact alive (T1+B) hn

end MetricMinTest.Supplement
end

 
section
open MeasureTheory ProbabilityTheory

namespace MetricMinTest.Supplement



theorem coordinate_blocks_event_product {Ω I : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) {Y : I → Type} [∀ i, MeasurableSpace (Y i)] (X : ∀ i, Ω → Y i)
    (hX : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (S R : Set I) (hd : Disjoint S R)
    (A : Set (∀ i : S, Y i.1)) (B : Set (∀ i : R, Y i.1)) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    let E := (fun o (i : S) => X i.1 o) ⁻¹' A
    let F := (fun o (i : R) => X i.1 o) ⁻¹' B
    μ (E ∩ F) = μ E * μ F := by
  let m (i : I) := MeasurableSpace.comap (X i) inferInstance
  have hm : ∀ i, m i ≤ (inferInstance : MeasurableSpace Ω) :=
    fun i => measurable_iff_comap_le.mp (hX i)
  have hind := indep_iSup_of_disjoint hm hi hd
  have hcoord (U : Set I) :
      @Measurable Ω (∀ i : U, Y i.1) (⨆ i ∈ U, m i) inferInstance (fun o i => X i.1 o) := by
    let : MeasurableSpace Ω := ⨆ i ∈ U, m i
    exact measurable_pi_lambda _ (fun i => measurable_iff_comap_le.mpr
      (le_iSup_of_le i.1 (le_iSup_of_le i.2 le_rfl)))
  exact (hind.indepSet_of_measurableSet ((hcoord S) hA) ((hcoord R) hB)).measure_inter_eq_mul

end MetricMinTest.Supplement
end

 
section
open MeasureTheory MeasurableEquiv

namespace MetricMinTest.Supplement



theorem iid_tail_map {E : Type} [MeasurableSpace E] (ν : Measure E) [IsProbabilityMeasure ν]
    (m : ℕ) :
    (Measure.infinitePi (fun _ : ℕ => ν)).map (fun xs (t : ℕ) => xs (m+t)) =
      Measure.infinitePi (fun _ : ℕ => ν) := by
  let f : ℕ → ℕ := fun t => m+t
  have hf : Function.Injective f := by
    intro x y he
    dsimp [f] at he
    omega
  let S := Set.range f
  let e : ℕ ≃ S := Equiv.ofInjective f hf
  let g : (S → E) → (ℕ → E) := piCongrLeft (fun _ : ℕ => E) e.symm
  have hfun : (fun (xs : ℕ → E) (t : ℕ) => xs (m+t)) = g ∘ (S.domRestrict : (ℕ → E) → (S → E)) := by
    funext xs t
    change xs (m+t) = piCongrLeft (fun _ : ℕ => E) e.symm (S.domRestrict xs) t
    have hh := piCongrLeft_apply_apply (β := fun _ : ℕ => E) e.symm (S.domRestrict xs) (e t)
    rw [e.symm_apply_apply] at hh
    exact hh.symm
  rw [hfun, ← Measure.map_map (piCongrLeft (fun _ : ℕ => E) e.symm).measurable (by fun_prop),
    Measure.infinitePi_map_restrict']
  exact Measure.infinitePi_map_piCongrLeft (fun _ : ℕ => ν) e.symm



theorem stream_crossing_measurable (η a β : ℝ) :
    MeasurableSet {xs : ℕ → ℝ | ∃ n : ℕ, 1 ≤ n ∧ β ≤ oneStreamStat η a xs n} := by
  classical
  have he : {xs : ℕ → ℝ | ∃ n : ℕ, 1 ≤ n ∧ β ≤ oneStreamStat η a xs n} =
      ⋃ n : ℕ, {xs : ℕ → ℝ | 1 ≤ n ∧ β ≤ oneStreamStat η a xs n} := by ext; simp
  rw [he]
  apply MeasurableSet.iUnion
  intro n
  by_cases hn : 1 ≤ n
  · have hm : Measurable (fun xs => oneStreamStat η a xs n) := by
      unfold oneStreamStat
      fun_prop
    simpa only [hn, true_and] using measurableSet_le measurable_const hm
  · simp [hn]



theorem iid_tail_crossing_measure (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (m : ℕ) (η a β : ℝ) :
    Measure.infinitePi (fun _ : ℕ => ν)
        {xs : ℕ → ℝ | ∃ n : ℕ, 1 ≤ n ∧ β ≤ oneStreamStat η a (fun t => xs (m+t)) n} =
      Measure.infinitePi (fun _ : ℕ => ν)
        {xs : ℕ → ℝ | ∃ n : ℕ, 1 ≤ n ∧ β ≤ oneStreamStat η a xs n} := by
  let f : (ℕ → ℝ) → (ℕ → ℝ) := fun xs t => xs (m+t)
  let A : Set (ℕ → ℝ) := {xs | ∃ n : ℕ, 1 ≤ n ∧ β ≤ oneStreamStat η a xs n}
  change Measure.infinitePi (fun _ : ℕ => ν) (f ⁻¹' A) = _
  rw [← Measure.map_apply (measurable_pi_lambda _ (fun t => measurable_pi_apply (m+t)))
    (stream_crossing_measurable η a β), iid_tail_map]

end MetricMinTest.Supplement
end

 
section
namespace MetricMinTest



theorem hist_coordinate {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ)
    (ω : ι → ℕ → ℝ) (n k : ℕ) (hk : k < (T.hist ξ ω n).length) :
    let h := T.hist ξ ω n
    let j := h[k].1
    h[k].2 = ω j ((h.take k).countP (fun p => decide (p.1 = j))) := by
  induction n with
  | zero => simp [Tester.hist] at hk
  | succ n ih =>
    generalize heq : T.hist ξ ω (n + 1) = hnext at hk ⊢
    cases hj : T.next ξ (T.hist ξ ω n) with
    | none =>
      rw [Tester.hist, hj] at heq
      subst hnext
      exact ih hk
    | some j =>
      rw [Tester.hist, hj] at heq
      subst hnext
      let h := T.hist ξ ω n
      let q := (j, ω j (h.countP (fun p => decide (p.1 = j))))
      change k < (h ++ [q]).length at hk
      by_cases hh : k < h.length
      · dsimp only
        rw [List.getElem_append_left hh, List.take_append_of_le_length hh.le]
        exact ih hh
      · have he : k = h.length := by
          simp [List.length_append] at hk
          omega
        subst k
        dsimp only
        rw [List.getElem_append_right (Nat.le_refl _), List.take_append_of_le_length (Nat.le_refl _)]
        simp
        rfl

end MetricMinTest
end

 
section
namespace MetricMinTest



theorem hist_eq_of_masked_stream {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ)
    (ω ω' : ι → ℕ → ℝ) (j : ι) (m n : ℕ)
    (agree : ∀ i c, i ≠ j ∨ c < m → ω i c = ω' i c)
    (hbudget : (T.hist ξ ω n).countP (fun p => decide (p.1 = j)) ≤ m) :
    T.hist ξ ω n = T.hist ξ ω' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases hq : T.next ξ (T.hist ξ ω n) with
    | none =>
      have hpre : (T.hist ξ ω n).countP (fun p => decide (p.1 = j)) ≤ m := by
        simpa only [Tester.hist, hq] using hbudget
      have hh := ih hpre
      simp only [Tester.hist, ← hh, hq]
    | some i =>
      have hcount :
          (T.hist ξ ω n).countP (fun p => decide (p.1 = j)) + (if i = j then 1 else 0) ≤ m := by
        simpa only [Tester.hist, hq, List.countP_append, List.countP_cons, List.countP_nil,
          zero_add, decide_eq_true_eq] using hbudget
      have hh := ih (by omega)
      have hi : i ≠ j ∨ (T.hist ξ ω n).countP (fun p => decide (p.1 = i)) < m := by
        by_cases hij : i = j
        · subst i
          right
          simpa using hcount
        · exact Or.inl hij
      simp only [Tester.hist, ← hh, hq, agree i _ hi]



theorem next_eq_of_masked_stream {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ)
    (ω ω' : ι → ℕ → ℝ) (j : ι) (m n : ℕ)
    (agree : ∀ i c, i ≠ j ∨ c < m → ω i c = ω' i c)
    (hbudget : (T.hist ξ ω n).countP (fun p => decide (p.1 = j)) ≤ m) :
    T.next ξ (T.hist ξ ω n) = T.next ξ (T.hist ξ ω' n) :=
  congrArg (T.next ξ) (hist_eq_of_masked_stream T ξ ω ω' j m n agree hbudget)

end MetricMinTest
end

 
section
namespace MetricMinTest

 
def streamCount {ι : Type} [DecidableEq ι] (j : ι) (h : List (ι × ℝ)) : ℕ :=
  h.countP (fun p => decide (p.1 = j))

theorem hist_streamCount_mono {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ)
    (ω : ι → ℕ → ℝ) (j : ι) :
    Monotone (fun n => streamCount j (T.hist ξ ω n)) := by
  apply monotone_nat_of_le_succ
  intro n
  cases hq : T.next ξ (T.hist ξ ω n) with
  | none => simp [Tester.hist, hq]
  | some i => simp [Tester.hist, hq, streamCount, List.countP_cons]



def cleanupGate {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ)
    (ω : ι → ℕ → ℝ) (j : ι) (start m : ℕ) : Prop :=
  ∃ n, start ≤ n ∧ T.next ξ (T.hist ξ ω n) = some j ∧
    streamCount j (T.hist ξ ω n) = m ∧
    ∀ k, start ≤ k → k < n → T.next ξ (T.hist ξ ω k) ≠ some j

theorem cleanupGate_offset_unique {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ)
    (ω : ι → ℕ → ℝ) (j : ι) (start m m' : ℕ)
    (h : cleanupGate T ξ ω j start m) (h' : cleanupGate T ξ ω j start m') :
    m = m' := by
  obtain ⟨n,hs,hq,hc,hfirst⟩ := h
  obtain ⟨n',hs',hq',hc',hfirst'⟩ := h'
  have hn : n = n' := by
    rcases lt_trichotomy n n' with hlt | he | hgt
    · exact (hfirst' _ hs hlt hq).elim
    · exact he
    · exact (hfirst _ hs' hgt hq').elim
  subst n'
  exact hc.symm.trans hc'

theorem cleanupGate_congr_mask {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ)
    (ω ω' : ι → ℕ → ℝ) (j : ι) (start m : ℕ)
    (hagree : ∀ i c, i ≠ j ∨ c < m → ω i c = ω' i c) :
    cleanupGate T ξ ω j start m ↔ cleanupGate T ξ ω' j start m := by
  have move (v v' : ι → ℕ → ℝ)
      (ha : ∀ i c, i ≠ j ∨ c < m → v i c = v' i c)
      (h : cleanupGate T ξ v j start m) : cleanupGate T ξ v' j start m := by
    obtain ⟨n,hs,hq,hc,hfirst⟩ := h
    have hh (k : ℕ) (hk : k ≤ n) : T.hist ξ v k = T.hist ξ v' k := by
      apply hist_eq_of_masked_stream T ξ v v' j m k ha
      change streamCount j (T.hist ξ v k) ≤ m
      rw [← hc]
      exact hist_streamCount_mono T ξ v j hk
    refine ⟨n,hs,?_,?_,?_⟩
    · rwa [← hh n le_rfl]
    · rwa [← hh n le_rfl]
    · intro k hsk hk
      rw [← hh k hk.le]
      exact hfirst k hsk hk
  exact ⟨move ω ω' hagree, move ω' ω (fun i c hc => (hagree i c hc).symm)⟩



theorem cleanupGate_erase_suffix {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ)
    (ω : ι → ℕ → ℝ) (j : ι) (start m : ℕ) :
    cleanupGate T ξ ω j start m ↔
      cleanupGate T ξ (fun i c => if i = j ∧ m ≤ c then 0 else ω i c) j start m := by
  apply cleanupGate_congr_mask
  intro i c hi
  rw [if_neg]
  rintro ⟨hij,hmc⟩
  rcases hi with hne | hlt
  · exact hne hij
  · omega

end MetricMinTest
end

 
section
namespace MetricMinTest



def fixedHistory {ι : Type} [DecidableEq ι] (ω : ι → ℕ → ℝ) :
    List (Option ι) → List (ι × ℝ)
  | [] => []
  | none :: qs => fixedHistory ω qs
  | some j :: qs =>
    let h := fixedHistory ω qs
    h ++ [(j, ω j (streamCount j h))]

def conforms {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ)
    (ω : ι → ℕ → ℝ) : List (Option ι) → Prop
  | [] => True
  | q :: qs => T.next ξ (fixedHistory ω qs) = q ∧ conforms T ξ ω qs

theorem hist_of_conforms {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ)
    (ω : ι → ℕ → ℝ) (qs : List (Option ι)) (hc : conforms T ξ ω qs) :
    T.hist ξ ω qs.length = fixedHistory ω qs := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    obtain ⟨hq,hr⟩ := hc
    rw [List.length_cons, Tester.hist, ih hr, hq]
    cases q <;> rfl

theorem conforms_exists {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ)
    (ω : ι → ℕ → ℝ) (n : ℕ) :
    ∃ qs : List (Option ι), qs.length = n ∧ conforms T ξ ω qs := by
  induction n with
  | zero => exact ⟨[],rfl,trivial⟩
  | succ n ih =>
    obtain ⟨qs,hq,hc⟩ := ih
    refine ⟨T.next ξ (fixedHistory ω qs) :: qs, by simp [hq], rfl,hc⟩

abbrev Tape (ι : Type) := ι → ℕ → ℝ



theorem hist_event_measurable_of_fixed_paths {ι : Type} [DecidableEq ι] [Countable ι]
    (T : Tester ι)
    (hnext : ∀ (qs : List (Option ι)) (q : Option ι),
      MeasurableSet {p : T.Ξ × Tape ι | T.next p.1 (fixedHistory p.2 qs) = q})
    (P : T.Ξ → Tape ι → List (ι × ℝ) → Prop)
    (hP : ∀ qs : List (Option ι),
      MeasurableSet {p : T.Ξ × Tape ι | P p.1 p.2 (fixedHistory p.2 qs)})
    (n : ℕ) : MeasurableSet {p : T.Ξ × Tape ι | P p.1 p.2 (T.hist p.1 p.2 n)} := by
  have hc : ∀ qs : List (Option ι), MeasurableSet {p : T.Ξ × Tape ι | conforms T p.1 p.2 qs} := by
    intro qs
    induction qs with
    | nil => simp [conforms]
    | cons q qs ih => exact (hnext qs q).inter ih
  have he : {p : T.Ξ × Tape ι | P p.1 p.2 (T.hist p.1 p.2 n)} =
      ⋃ qs : List (Option ι), {p : T.Ξ × Tape ι |
        qs.length = n ∧ conforms T p.1 p.2 qs ∧ P p.1 p.2 (fixedHistory p.2 qs)} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro hp
      obtain ⟨qs,hl,hc'⟩ := conforms_exists T p.1 p.2 n
      refine ⟨qs,hl,hc',?_⟩
      rwa [← hist_of_conforms T p.1 p.2 qs hc', hl]
    · rintro ⟨qs,hl,hc',hp⟩
      rwa [← hl, hist_of_conforms T p.1 p.2 qs hc']
  rw [he]
  refine MeasurableSet.iUnion (fun qs => ?_)
  exact ((MeasurableSet.const _)).inter ((hc qs).inter (hP qs))

theorem fixedHistory_labels {ι : Type} [DecidableEq ι] (ω ω' : Tape ι)
    (qs : List (Option ι)) :
    (fixedHistory ω qs).map Prod.fst = (fixedHistory ω' qs).map Prod.fst := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    cases q with
    | none => exact ih
    | some j => simpa [fixedHistory] using congrArg (· ++ [j]) ih

theorem fixedHistory_count_const {ι : Type} [DecidableEq ι] (j : ι)
    (ω ω' : Tape ι) (qs : List (Option ι)) :
    streamCount j (fixedHistory ω qs) = streamCount j (fixedHistory ω' qs) := by
  simpa [streamCount, List.countP_map, Function.comp_def] using
    congrArg (List.countP (fun i => decide (i = j))) (fixedHistory_labels ω ω' qs)

end MetricMinTest
end

 
section
namespace MetricMinTest

theorem cleanupGate_measurable_of_fixed_paths {ι : Type} [DecidableEq ι] [Countable ι]
    (T : Tester ι)
    (hnext : ∀ (qs : List (Option ι)) (q : Option ι),
      MeasurableSet {p : T.Ξ × Tape ι | T.next p.1 (fixedHistory p.2 qs) = q})
    (j : ι) (start m : ℕ) :
    MeasurableSet {p : T.Ξ × Tape ι | cleanupGate T p.1 p.2 j start m} := by
  have hn (k : ℕ) : MeasurableSet {p : T.Ξ × Tape ι |
      T.next p.1 (T.hist p.1 p.2 k) = some j} :=
    hist_event_measurable_of_fixed_paths T hnext (fun ξ _ h => T.next ξ h = some j)
      (fun qs => hnext qs (some j)) k
  have hc (k : ℕ) : MeasurableSet {p : T.Ξ × Tape ι |
      streamCount j (T.hist p.1 p.2 k) = m} := by
    apply hist_event_measurable_of_fixed_paths T hnext (fun _ _ h => streamCount j h = m) _ k
    intro qs
    have he : {p : T.Ξ × Tape ι | streamCount j (fixedHistory p.2 qs) = m} =
        { _p : T.Ξ × Tape ι | streamCount j (fixedHistory (fun _ _ => 0) qs) = m} := by
      ext p
      simp only [Set.mem_ofPred_eq]
      rw [fixedHistory_count_const j p.2 (fun _ _ => 0) qs]
    rw [he]
    exact (MeasurableSet.const _)
  have he : {p : T.Ξ × Tape ι | cleanupGate T p.1 p.2 j start m} =
      ⋃ n : ℕ, { _p : T.Ξ × Tape ι | start ≤ n} ∩
        {p | T.next p.1 (T.hist p.1 p.2 n) = some j} ∩
        {p | streamCount j (T.hist p.1 p.2 n) = m} ∩
        (⋂ k : ℕ, {p : T.Ξ × Tape ι |
          start ≤ k → k < n → T.next p.1 (T.hist p.1 p.2 k) ≠ some j}) := by
    ext p
    simp only [cleanupGate, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · rintro ⟨n,hs,hq,hc',hf⟩
      exact ⟨n,⟨⟨hs,hq⟩,hc'⟩,hf⟩
    · rintro ⟨n,⟨⟨hs,hq⟩,hc'⟩,hf⟩
      exact ⟨n,hs,hq,hc',hf⟩
  rw [he]
  refine MeasurableSet.iUnion (fun n => (((MeasurableSet.const _).inter (hn n)).inter (hc n)).inter ?_)
  apply MeasurableSet.iInter
  intro k
  by_cases hb : start ≤ k ∧ k < n
  · simp only [hb.1, hb.2, true_implies]
    exact (hn k).compl
  · have hh : {p : T.Ξ × Tape ι | start ≤ k → k < n →
        T.next p.1 (T.hist p.1 p.2 k) ≠ some j} = Set.univ := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact fun ha hb' => (hb ⟨ha,hb'⟩).elim
    rw [hh]
    exact MeasurableSet.univ

theorem measurable_terminal_decision_of_fixed_paths {ι : Type} [DecidableEq ι] [Countable ι]
    (T : Tester ι)
    (hnext : ∀ (qs : List (Option ι)) (q : Option ι),
      MeasurableSet {p : T.Ξ × Tape ι | T.next p.1 (fixedHistory p.2 qs) = q})
    (haccept : ∀ qs : List (Option ι),
      MeasurableSet {p : T.Ξ × Tape ι | T.accept p.1 (fixedHistory p.2 qs) = true}) :
    MeasurableSet {p : T.Ξ × Tape ι | ∃ n : ℕ, T.next p.1 (T.hist p.1 p.2 n) = none ∧
      T.accept p.1 (T.hist p.1 p.2 n) = true} := by
  have he : {p : T.Ξ × Tape ι | ∃ n : ℕ, T.next p.1 (T.hist p.1 p.2 n) = none ∧
      T.accept p.1 (T.hist p.1 p.2 n) = true} =
      ⋃ n : ℕ, {p : T.Ξ × Tape ι | T.next p.1 (T.hist p.1 p.2 n) = none ∧
         T.accept p.1 (T.hist p.1 p.2 n) = true} := by ext; simp
  rw [he]
  exact MeasurableSet.iUnion (fun n => hist_event_measurable_of_fixed_paths T hnext
    (fun ξ _ h => T.next ξ h = none ∧ T.accept ξ h = true)
    (fun qs => (hnext qs none).inter (haccept qs)) n)

end MetricMinTest
end

 
section
namespace MetricMinTest

 
def fixedSlots {ι : Type} [DecidableEq ι] : List (Option ι) → List (ι × ℕ)
  | [] => []
  | none :: qs => fixedSlots qs
  | some j :: qs =>
    fixedSlots qs ++ [(j, streamCount j (fixedHistory (fun _ _ => 0) qs))]

theorem fixedHistory_slots {ι : Type} [DecidableEq ι] (ω : Tape ι) (qs : List (Option ι)) :
    fixedHistory ω qs = (fixedSlots qs).map (fun p => (p.1, ω p.1 p.2)) := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    cases q with
    | none => exact ih
    | some j =>
      simp only [fixedHistory, fixedSlots, List.map_append, List.map_cons, List.map_nil]
      rw [fixedHistory_count_const j ω (fun _ _ => 0) qs]
      rw [← ih]

theorem fixedHistory_length {ι : Type} [DecidableEq ι] (ω : Tape ι) (qs : List (Option ι)) :
    (fixedHistory ω qs).length = (fixedSlots qs).length := by simp [fixedHistory_slots]

theorem measurable_slot {ι Ω : Type} [MeasurableSpace Ω] (ω : Ω → Tape ι)
    (hw : Measurable ω) (j : ι) (k : ℕ) :
    Measurable (fun x => ω x j k) := hw.eval.eval

theorem fixedHistory_tail_getD_measurable {ι Ω : Type} [DecidableEq ι] [MeasurableSpace Ω]
    (ω : Ω → Tape ι) (hw : Measurable ω) (qs : List (Option ι)) (start t : ℕ) :
    Measurable (fun x => (((fixedHistory (ω x) qs).drop start).map Prod.snd).getD t 0) := by
  simp only [fixedHistory_slots, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_drop, Option.map_map, Function.comp_def]
  cases h : (fixedSlots qs)[start+t]? with
  | none => simpa only [h, Option.map_none, Option.getD_none] using
      (measurable_const (a := (0 : ℝ)) : Measurable (fun _ : Ω => (0 : ℝ)))
  | some p => simpa only [h, Option.map_some, Option.getD_some] using measurable_slot ω hw p.1 p.2

theorem fixedSlot_sum_measurable {ι Ω : Type} [MeasurableSpace Ω]
    (ω : Ω → Tape ι) (hw : Measurable ω) (slots : List (ι × ℕ))
    (score : ι → ℝ → ℝ) (hscore : ∀ j, Measurable (score j)) :
    Measurable (fun x => (slots.map (fun p => score p.1 (ω x p.1 p.2))).sum) := by
  induction slots with
  | nil => exact measurable_const
  | cons p ps ih =>
    exact ((hscore p.1).comp (measurable_slot ω hw p.1 p.2)).add ih

theorem fixedHistory_score_measurable {ι Ω : Type} [DecidableEq ι] [MeasurableSpace Ω]
    (ω : Ω → Tape ι) (hw : Measurable ω) (qs : List (Option ι)) (t : ℕ)
    (score : ι → ℝ → ℝ) (hscore : ∀ j, Measurable (score j)) :
    Measurable (fun x => (((fixedHistory (ω x) qs).take t).map (fun p => score p.1 p.2)).sum) := by
  simpa only [fixedHistory_slots, ← List.map_take, List.map_map, Function.comp_def] using
    fixedSlot_sum_measurable ω hw ((fixedSlots qs).take t) score hscore

end MetricMinTest
end

 
section
open scoped BigOperators

namespace MetricMinTest.Supplement

 
theorem find_fibre_measurable {Ω : Type} [MeasurableSpace Ω] {α : Type}
    (xs : List α) (test : Ω → α → Bool)
    (ht : ∀ i, MeasurableSet {x | test x i = true}) (q : Option α) :
    MeasurableSet {x | xs.find? (test x) = q} := by
  induction xs with
  | nil =>
    change MeasurableSet { _x : Ω | none = q}
    exact (MeasurableSet.const _)
  | cons i xs ih =>
    have he : {x | (i :: xs).find? (test x) = q} =
        ({x | test x i = true} ∩ {_x : Ω | some i = q}) ∪
        ({x | test x i = true}ᶜ ∩ {x | xs.find? (test x) = q}) := by
      ext x
      cases h : test x i <;> simp [List.find?_cons,h]
    rw [he]
    exact ((ht i).inter (MeasurableSet.const _)).union ((ht i).compl.inter ih)



theorem seqStatus_fibre_measurable {Ω ι : Type} [MeasurableSpace Ω]
    (tests : List (ι × ℝ × ℝ × ℝ × ℕ)) (xs : Ω → List ℝ) (L : ℕ)
    (hlen : ∀ x, (xs x).length = L)
    (hxs : ∀ t, Measurable (fun x => (xs x).getD t 0)) (target : ι ⊕ Bool) :
    MeasurableSet {x | seqStatus tests (xs x) = target} := by
  classical
  induction tests generalizing xs L with
  | nil =>
    change MeasurableSet {_x : Ω | Sum.inr true = target}
    exact (MeasurableSet.const _)
  | cons q qs ih =>
    rcases q with ⟨j,a,η,β,N⟩
    let pass (x : Ω) (n : ℕ) :=
      decide (n ≤ (xs x).length ∧ β ≤ oneStreamStat η a (fun t => (xs x).getD t 0) n)
    let hit (x : Ω) := (List.range' 1 N).find? (pass x)
    have hhit (q : Option ℕ) : MeasurableSet {x | hit x = q} := by
      apply find_fibre_measurable _ pass
      intro n
      have hm : Measurable (fun x => oneStreamStat η a (fun t => (xs x).getD t 0) n) := by
        unfold oneStreamStat
        fun_prop
      simp only [pass, decide_eq_true_eq, hlen]
      exact (MeasurableSet.const (n ≤ L)).inter (measurableSet_le measurable_const hm)
    let event : Option ℕ → Set Ω := fun q =>
      {x | q = hit x} ∩
        match q with
        | some m => {x | seqStatus qs ((xs x).drop m) = target}
        | none => { _x | (if N ≤ L then Sum.inr false else Sum.inl j) = target}
    have he : {x | seqStatus ((j,a,η,β,N) :: qs) (xs x) = target} = ⋃ q, event q := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, event, Set.mem_inter_iff]
      constructor
      · intro hx
        refine ⟨hit x, rfl, ?_⟩
        change (match hit x with
          | some m => seqStatus qs ((xs x).drop m)
          | none => if N ≤ (xs x).length then Sum.inr false else Sum.inl j) = target at hx
        rw [hlen] at hx
        cases hh : hit x <;> simpa only [hh, Set.mem_ofPred_eq] using hx
      · rintro ⟨q,rfl,hq⟩
        change (match hit x with
          | some m => seqStatus qs ((xs x).drop m)
          | none => if N ≤ (xs x).length then Sum.inr false else Sum.inl j) = target
        rw [hlen]
        cases hh : hit x <;> simpa only [hh, Set.mem_ofPred_eq] using hq
    rw [he]
    refine MeasurableSet.iUnion (fun q => ?_)
    apply (show MeasurableSet {x | q = hit x} by simpa only [eq_comm] using hhit q).inter
    cases q with
    | none => exact (MeasurableSet.const _)
    | some m =>
      apply ih _ (L-m) (fun x => by simp [hlen])
      intro t
      simpa only [List.getD_eq_getElem?_getD, List.getElem?_drop] using hxs (m+t)

end MetricMinTest.Supplement
end

 
section
namespace MetricMinTest.Supplement

theorem filter_fibre_measurable {Ω α : Type} [MeasurableSpace Ω]
    (ord : List α) (test : Ω → α → Bool)
    (ht : ∀ i, MeasurableSet {x | test x i = true}) (ys : List α) :
    MeasurableSet {x | ord.filter (test x) = ys} := by
  induction ord generalizing ys with
  | nil =>
    change MeasurableSet {_x : Ω | [] = ys}
    exact (MeasurableSet.const _)
  | cons j js ih =>
    have hcons : MeasurableSet {x | j :: js.filter (test x) = ys} := by
      cases ys with
      | nil =>
        have he : {x | j :: js.filter (test x) = []} = (∅ : Set Ω) := by ext; simp
        rw [he]
        exact MeasurableSet.empty
      | cons i is =>
        have he : {x | j :: js.filter (test x) = i :: is} =
            { _x : Ω | j = i} ∩ {x | js.filter (test x) = is} := by ext; simp
        rw [he]
        exact (MeasurableSet.const _).inter (ih is)
    have he : {x | (j :: js).filter (test x) = ys} =
        ({x | test x j = true} ∩ {x | j :: js.filter (test x) = ys}) ∪
        ({x | test x j = true}ᶜ ∩ {x | js.filter (test x) = ys}) := by
      ext x
      cases hh : test x j <;> simp [List.filter_cons,hh]
    rw [he]
    exact ((ht j).inter hcons).union ((ht j).compl.inter (ih ys))



theorem fibre_measurable_bind {Ω I Y : Type} [MeasurableSpace Ω] [Countable I]
    (choice : Ω → I) (result : I → Ω → Y)
    (hchoice : ∀ i, MeasurableSet {x | choice x = i})
    (hresult : ∀ i y, MeasurableSet {x | result i x = y}) (y : Y) :
    MeasurableSet {x | result (choice x) x = y} := by
  have he : {x | result (choice x) x = y} =
      ⋃ i, {x | choice x = i} ∩ {x | result i x = y} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    exact ⟨fun h => ⟨choice x,rfl,h⟩, fun ⟨i,hi,h⟩ => hi.symm ▸ h⟩
  rw [he]
  exact MeasurableSet.iUnion (fun i => (hchoice i).inter (hresult i y))

theorem fibre_measurable_comp {Ω I Y : Type} [MeasurableSpace Ω] [Countable I]
    (choice : Ω → I) (f : I → Y)
    (hchoice : ∀ i, MeasurableSet {x | choice x = i}) (y : Y) :
    MeasurableSet {x | f (choice x) = y} :=
  fibre_measurable_bind choice (fun i _ => f i) hchoice (fun _ _ => (MeasurableSet.const _)) y

end MetricMinTest.Supplement
end

 
section
namespace MetricMinTest.Supplement



theorem twoPhase_fixed_path_fibres {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (d : ι → ι → ℝ) (γ δ : ℝ) (Z : Finset ι) (r : ℝ)
    (w : ι → ℝ) (ord : List ι) (qs : List (Option ι)) :
    let T := twoPhase d γ δ Z r w ord
    (∀ q : Option ι, MeasurableSet {p : T.Ξ × Tape ι |
       T.next p.1 (fixedHistory p.2 qs) = q}) ∧
    MeasurableSet {p : T.Ξ × Tape ι | T.accept p.1 (fixedHistory p.2 qs) = true} := by
  classical
  intro T
  let Ω := (ℕ → ι) × Tape ι
  let h (p : Ω) := fixedHistory p.2 qs
  let L' : ℝ := Real.log (2 / δ)
  let T1 : ℕ := ⌈(8 * L' + 16 * Real.log (regionRatio d γ Z r)) * regionWorkload d γ Z r⌉₊
  let H := (fixedSlots qs).length
  let score (z j : ι) (x : ℝ) :=
    max (γ - r - d z j) 0 * (x - r - d z j) - (max (γ - r - d z j) 0)^2 / 2
  let stat (z : ι) (h : List (ι × ℝ)) (t : ℕ) :=
    ((h.take t).map (fun p => score z p.1 p.2)).sum
  let pass (p : Ω) (z : ι) := decide (z ∈ Z ∧ ∀ t ≤ T1, stat z ((h p).take T1) t < L')
  let survivors (p : Ω) := ord.filter (pass p)
  let testsFor (xs : List ι) : List (ι × ℝ × ℝ × ℝ × ℕ) :=
    xs.map (fun z => (z, r, γ - r, L',
      ⌈32 * ((γ - r) ^ 2)⁻¹ * (L' + Real.log (xs.length : ℝ))⌉₊))
  let obs (p : Ω) := ((h p).drop T1).map Prod.snd
  have hh (p : Ω) : (h p).length = H := fixedHistory_length p.2 qs
  have ht (z : ι) : MeasurableSet {p : Ω | pass p z = true} := by
    have he : {p : Ω | pass p z = true} =
        {_p : Ω | z ∈ Z} ∩ (⋂ t : ℕ, {p : Ω |
          t ≤ T1 → stat z ((h p).take T1) t < L'}) := by
      ext p
      simp [pass]
    rw [he]
    refine (MeasurableSet.const _).inter (MeasurableSet.iInter (fun t => ?_))
    by_cases hT : t ≤ T1
    · have hM : Measurable (fun p : Ω => stat z ((h p).take T1) t) := by
        change Measurable (fun p : Ω => ((((h p).take T1).take t).map
          (fun p => score z p.1 p.2)).sum)
        simp only [List.take_take]
        exact fixedHistory_score_measurable Prod.snd measurable_snd qs (min t T1) (score z)
          (fun j => by unfold score; fun_prop)
      simpa only [hT, true_implies] using measurableSet_lt hM measurable_const
    · simp [hT]
  have hstatus (s : ι ⊕ Bool) : MeasurableSet {p : Ω |
      seqStatus (testsFor (survivors p)) (obs p) = s} := by
    apply fibre_measurable_bind survivors (fun xs p => seqStatus (testsFor xs) (obs p))
    · exact filter_fibre_measurable ord pass ht
    · intro xs v
      exact seqStatus_fibre_measurable (testsFor xs) obs (H-T1)
        (fun p => by simp only [obs, List.length_map, List.length_drop, hh])
        (fixedHistory_tail_getD_measurable Prod.snd measurable_snd qs T1) v
  constructor
  · intro q
    change MeasurableSet {p : Ω | (if (h p).length < T1 then some (p.1 (h p).length)
      else (seqStatus (testsFor (survivors p)) (obs p)).elim some (fun _ => none)) = q}
    simp only [hh]
    by_cases hshort : H < T1
    · simp only [hshort, if_true]
      apply fibre_measurable_comp (fun p : Ω => p.1 H) some _ q
      intro j
      have hm : Measurable (fun p : Ω => p.1 H) := measurable_fst.eval
      change MeasurableSet ((fun p : Ω => p.1 H) ⁻¹' {j})
      exact hm (measurableSet_singleton j)
    · simp only [hshort, if_false]
      exact fibre_measurable_comp _ (fun s : ι ⊕ Bool => s.elim some (fun _ => none))
        hstatus q
  · change MeasurableSet {p : Ω | (if (h p).length < T1 then false
       else (seqStatus (testsFor (survivors p)) (obs p)).elim (fun _ => false) id) = true}
    simp only [hh]
    by_cases hshort : H < T1
    · simp [hshort]
    · simp only [hshort, if_false]
      exact fibre_measurable_comp _ (fun s : ι ⊕ Bool => s.elim (fun _ => false) id)
        hstatus true

theorem twoPhase_cleanupGate_measurable {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (d : ι → ι → ℝ) (γ δ : ℝ) (Z : Finset ι) (r : ℝ)
    (w : ι → ℝ) (ord : List ι) (j : ι) (start m : ℕ) :
    let T := twoPhase d γ δ Z r w ord
    MeasurableSet {p : T.Ξ × Tape ι | cleanupGate T p.1 p.2 j start m} := by
  intro T
  exact cleanupGate_measurable_of_fixed_paths T
    (fun qs => (twoPhase_fixed_path_fibres d γ δ Z r w ord qs).1) j start m

theorem twoPhase_terminal_measurable {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (d : ι → ι → ℝ) (γ δ : ℝ) (Z : Finset ι) (r : ℝ)
    (w : ι → ℝ) (ord : List ι) :
    let T := twoPhase d γ δ Z r w ord
    MeasurableSet {p : T.Ξ × Tape ι | ∃ n : ℕ, T.next p.1 (T.hist p.1 p.2 n) = none ∧
      T.accept p.1 (T.hist p.1 p.2 n) = true} := by
  intro T
  exact measurable_terminal_decision_of_fixed_paths T
    (fun qs => (twoPhase_fixed_path_fibres d γ δ Z r w ord qs).1)
    (fun qs => (twoPhase_fixed_path_fibres d γ δ Z r w ord qs).2)

end MetricMinTest.Supplement
end

 
section
namespace MetricMinTest



theorem hist_replay_label {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ)
    (ω : ι → ℕ → ℝ) (n k : ℕ) (hk : k < (T.hist ξ ω n).length) :
    let h := T.hist ξ ω n
    T.next ξ (h.take k) = some h[k].1 := by
  induction n with
  | zero => simp [Tester.hist] at hk
  | succ n ih =>
    generalize heq : T.hist ξ ω (n + 1) = hnext at hk ⊢
    cases hj : T.next ξ (T.hist ξ ω n) with
    | none =>
      rw [Tester.hist, hj] at heq
      subst hnext
      exact ih hk
    | some j =>
      rw [Tester.hist, hj] at heq
      subst hnext
      let h := T.hist ξ ω n
      let q := (j, ω j (h.countP (fun p => decide (p.1 = j))))
      change k < (h ++ [q]).length at hk
      by_cases hh : k < h.length
      · dsimp only
        rw [List.getElem_append_left hh, List.take_append_of_le_length hh.le]
        exact ih hh
      · have he : k = h.length := by
          simp [List.length_append] at hk
          omega
        subst k
        dsimp only
        rw [List.getElem_append_right (Nat.le_refl _), List.take_append_of_le_length (Nat.le_refl _)]
        simpa using hj

end MetricMinTest
end

 
section
namespace MetricMinTest

theorem hist_length_le_or_stopped {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ)
    (ω : ι → ℕ → ℝ) (n : ℕ) :
    (T.hist ξ ω n).length ≤ n ∧
      ((T.hist ξ ω n).length < n → T.next ξ (T.hist ξ ω n) = none) := by
  induction n with
  | zero => simp [Tester.hist]
  | succ n ih =>
    cases hq : T.next ξ (T.hist ξ ω n) with
    | none => simpa [Tester.hist, hq] using ih.1.trans (Nat.le_succ n)
    | some j =>
      have hlen : (T.hist ξ ω n).length = n := by
        by_contra hn
        have hstop := ih.2 (by omega)
        rw [hq] at hstop
        cases hstop
      simp [Tester.hist, hq, hlen]



theorem hist_take_eq_hist {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ)
    (ω : ι → ℕ → ℝ) (N k : ℕ) (hk : k ≤ (T.hist ξ ω N).length) :
    (T.hist ξ ω N).take k = T.hist ξ ω k := by
  induction N with
  | zero =>
    have : k = 0 := by simpa [Tester.hist] using hk
    subst k
    rfl
  | succ n ih =>
    cases hq : T.next ξ (T.hist ξ ω n) with
    | none =>
      simp only [Tester.hist, hq] at hk ⊢
      exact ih hk
    | some j =>
      have hh := hist_length_le_or_stopped T ξ ω n
      have hlen : (T.hist ξ ω n).length = n := by
        by_contra hn
        have hstop := hh.2 (by omega)
        rw [hq] at hstop
        cases hstop
      by_cases hpre : k ≤ (T.hist ξ ω n).length
      · rw [Tester.hist, hq, List.take_append_of_le_length hpre]
        exact ih hpre
      · have : k = n+1 := by
          simp [Tester.hist, hq, hlen] at hk
          omega
        subst k
        exact List.take_of_length_le (hist_length_le_or_stopped T ξ ω (n+1)).1

end MetricMinTest
end

 
section
open MeasureTheory
open scoped ENNReal

namespace MetricMinTest.Supplement

theorem measurable_stopTime_of_fixed_paths {ι : Type} [DecidableEq ι] [Countable ι]
    (T : Tester ι)
    (hnext : ∀ (qs : List (Option ι)) (q : Option ι),
      MeasurableSet {p : T.Ξ × Tape ι | T.next p.1 (fixedHistory p.2 qs) = q}) :
    Measurable (fun p : T.Ξ × Tape ι => (T.stopTime p.1 p.2 : ℝ≥0∞)) := by
  classical
  simp only [Tester.stopTime, ENat.toENNReal_iInf]
  apply Measurable.iInf
  intro n
  let Ω := T.Ξ × Tape ι
  have he : (fun p : Ω => ⨅ (_ : T.next p.1 (T.hist p.1 p.2 n) = none),
      ((n : ℕ∞) : ℝ≥0∞)) =
      (fun p : Ω => if T.next p.1 (T.hist p.1 p.2 n) = none then
        ((n : ℕ∞) : ℝ≥0∞) else ⊤) := by
    funext p
    by_cases h : T.next p.1 (T.hist p.1 p.2 n) = none <;> simp [h]
  rw [he]
  apply Measurable.ite _ measurable_const measurable_const
  exact hist_event_measurable_of_fixed_paths T hnext (fun ξ _ h => T.next ξ h = none)
    (fun qs => hnext qs none) n

theorem twoPhase_stopTime_measurable {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (d : ι → ι → ℝ) (γ δ : ℝ) (Z : Finset ι) (r : ℝ)
    (w : ι → ℝ) (ord : List ι) :
    let T := twoPhase d γ δ Z r w ord
    Measurable (fun p : T.Ξ × Tape ι => (T.stopTime p.1 p.2 : ℝ≥0∞)) := by
  intro T
  exact measurable_stopTime_of_fixed_paths T
    (fun qs => (twoPhase_fixed_path_fibres d γ δ Z r w ord qs).1)

end MetricMinTest.Supplement
end

section
open MeasureTheory

namespace MetricMinTest



def slottedTrace {ι : Type} (ω : Tape ι) (slots : List (ι × ℕ)) : List (ι × ℝ) :=
  slots.map (fun p => (p.1,ω p.1 p.2))

theorem slottedTrace_length {ι : Type} (ω : Tape ι) (slots : List (ι × ℕ)) :
    (slottedTrace ω slots).length = slots.length := by simp [slottedTrace]

theorem slottedTrace_take {ι : Type} (ω : Tape ι) (slots : List (ι × ℕ)) (n : ℕ) :
    (slottedTrace ω slots).take n = slottedTrace ω (slots.take n) := by
  simp [slottedTrace, List.map_take]

theorem slottedTrace_drop {ι : Type} (ω : Tape ι) (slots : List (ι × ℕ)) (n : ℕ) :
    (slottedTrace ω slots).drop n = slottedTrace ω (slots.drop n) := by
  simp [slottedTrace, List.map_drop]



def Tester.HasBorelTrace {ι : Type} (T : Tester ι) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (ξ : Ω → T.Ξ) (ω : Ω → Tape ι),
    Measurable ξ → Measurable ω → ∀ slots : List (ι × ℕ),
      (∀ q, MeasurableSet {p | T.next (ξ p) (slottedTrace (ω p) slots) = q}) ∧
        MeasurableSet {p | T.accept (ξ p) (slottedTrace (ω p) slots) = true}

theorem slottedTrace_obs_measurable {ι Ω : Type} [MeasurableSpace Ω]
    (ω : Ω → Tape ι) (hw : Measurable ω) (slots : List (ι × ℕ)) (start t : ℕ) :
    Measurable (fun x => (((slottedTrace (ω x) slots).drop start).map Prod.snd).getD t 0) := by
  simp only [slottedTrace, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_drop, Option.map_map, Function.comp_def]
  cases h : slots[start+t]? with
  | none => simpa only [h, Option.map_none, Option.getD_none] using
      (measurable_const (a := (0 : ℝ)) : Measurable (fun _ : Ω => (0 : ℝ)))
  | some p => simpa only [h, Option.map_some, Option.getD_some] using measurable_slot ω hw p.1 p.2

theorem slottedTrace_score_measurable {ι Ω : Type} [MeasurableSpace Ω]
    (ω : Ω → Tape ι) (hw : Measurable ω) (slots : List (ι × ℕ)) (t : ℕ)
    (score : ι → ℝ → ℝ) (hscore : ∀ j, Measurable (score j)) :
    Measurable (fun x => (((slottedTrace (ω x) slots).take t).map (fun p => score p.1 p.2)).sum) := by
  simpa only [slottedTrace, ← List.map_take, List.map_map, Function.comp_def] using
    fixedSlot_sum_measurable ω hw (slots.take t) score hscore

end MetricMinTest
end

section
namespace MetricMinTest



def replayUntilStop {ι : Type} (T : Tester ι) (ξ : T.Ξ) (xs : List (ι × ℝ)) :
    List (ι × ℝ) :=
  xs.foldl (fun h x => if (T.next ξ h).isSome then h ++ [x] else h) []

theorem replayUntilStop_snoc {ι : Type} (T : Tester ι) (ξ : T.Ξ)
    (xs : List (ι × ℝ)) (x : ι × ℝ) :
    replayUntilStop T ξ (xs ++ [x]) =
      if (T.next ξ (replayUntilStop T ξ xs)).isSome then replayUntilStop T ξ xs ++ [x]
      else replayUntilStop T ξ xs := by
  simp only [replayUntilStop, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rfl


end MetricMinTest
end

section
open MeasureTheory

namespace MetricMinTest



def selectsPrefix {ι : Type} (T : Tester ι) (ξ : T.Ξ) (xs : List (ι × ℝ)) (k : ℕ) : Prop :=
  k ≤ xs.length ∧ (k = xs.length ∨ T.next ξ (xs.take k) = none) ∧
    ∀ j, j < k → T.next ξ (xs.take j) ≠ none

theorem replay_selected_prefix {ι : Type} (T : Tester ι) (ξ : T.Ξ)
    (xs : List (ι × ℝ)) :
    ∃ k, selectsPrefix T ξ xs k ∧ replayUntilStop T ξ xs = xs.take k := by
  induction xs using List.reverseRecOn with
  | nil => exact ⟨0,⟨by simp,Or.inl rfl,fun _ hj => by omega⟩,rfl⟩
  | append_singleton xs x ih =>
    obtain ⟨k,⟨hk,hs,hmin⟩,hr⟩ := ih
    have hlen : (xs ++ [x]).length = xs.length + 1 := by simp
    have htake (j : ℕ) (hj : j ≤ xs.length) : (xs ++ [x]).take j = xs.take j :=
      List.take_append_of_le_length hj
    have hshort (j : ℕ) (hj : j < k) : T.next ξ ((xs ++ [x]).take j) ≠ none := by
      rw [htake j (hj.le.trans hk)]
      exact hmin j hj
    rw [replayUntilStop_snoc,hr]
    cases hq : T.next ξ (xs.take k) with
    | none =>
      exact ⟨k,⟨by omega,Or.inr (by rwa [htake k hk]),hshort⟩,by simp [hq,htake k hk]⟩
    | some q =>
      have he : k = xs.length := hs.resolve_right (by simp [hq])
      have htt : xs.take k = xs := List.take_of_length_le (by omega)
      refine ⟨xs.length+1,⟨by omega,Or.inl hlen.symm,?_⟩,?_⟩
      · intro j hj
        by_cases hlt : j < k
        · exact hshort j hlt
        · have hjk : j = k := by omega
          rw [hjk,htake k hk,hq]
          simp
      · rw [← hlen,List.take_length]
        rw [htt]
        rfl

theorem selected_prefix_unique {ι : Type} (T : Tester ι) (ξ : T.Ξ)
    (xs : List (ι × ℝ)) (k j : ℕ) (hk : selectsPrefix T ξ xs k)
    (hj : selectsPrefix T ξ xs j) : k = j := by
  rcases lt_trichotomy k j with h | h | h
  · have hc : k ≠ xs.length := by have := hj.1; omega
    exact (hj.2.2 k h (hk.2.1.resolve_left hc)).elim
  · exact h
  · have hc : j ≠ xs.length := by have := hk.1; omega
    exact (hk.2.2 j h (hj.2.1.resolve_left hc)).elim

theorem replay_eq_selected {ι : Type} (T : Tester ι) (ξ : T.Ξ)
    (xs : List (ι × ℝ)) (k : ℕ) (hk : selectsPrefix T ξ xs k) :
    replayUntilStop T ξ xs = xs.take k := by
  obtain ⟨j,hj,he⟩ := replay_selected_prefix T ξ xs
  rwa [selected_prefix_unique T ξ xs j k hj hk] at he

theorem selectsPrefix_trace_measurable {ι Ω : Type} [MeasurableSpace Ω] (T : Tester ι)
    (hT : T.HasBorelTrace) (ξ : Ω → T.Ξ) (ω : Ω → Tape ι)
    (hξ : Measurable ξ) (hω : Measurable ω) (slots : List (ι × ℕ)) (k : ℕ) :
    MeasurableSet {p | selectsPrefix T (ξ p) (slottedTrace (ω p) slots) k} := by
  have hn (j : ℕ) : MeasurableSet {p | T.next (ξ p) ((slottedTrace (ω p) slots).take j) = none} := by
    simpa only [slottedTrace_take] using (hT Ω ξ ω hξ hω (slots.take j)).1 none
  have he : {p | selectsPrefix T (ξ p) (slottedTrace (ω p) slots) k} =
      {p : Ω | k ≤ slots.length} ∩ ({p : Ω | k = slots.length} ∪
        {p | T.next (ξ p) ((slottedTrace (ω p) slots).take k) = none}) ∩
        (⋂ j : ℕ, {p | j < k → T.next (ξ p) ((slottedTrace (ω p) slots).take j) ≠ none}) := by
    ext p
    simp only [Set.mem_ofPred_eq,selectsPrefix,slottedTrace_length,Set.mem_inter_iff,
      Set.mem_union,Set.mem_iInter, and_assoc]
  rw [he]
  refine ((MeasurableSet.const _).inter ((MeasurableSet.const _).union (hn k))).inter ?_
  refine MeasurableSet.iInter (fun j => ?_)
  by_cases hj : j < k
  · simp only [hj,true_implies]
    exact (hn j).compl
  · simp [hj]



theorem replayTrace_event_measurable {ι Ω : Type} [MeasurableSpace Ω] (T : Tester ι)
    (hT : T.HasBorelTrace) (ξ : Ω → T.Ξ) (ω : Ω → Tape ι)
    (hξ : Measurable ξ) (hω : Measurable ω) (slots : List (ι × ℕ))
    (Q : Ω → List (ι × ℝ) → Prop)
    (hQ : ∀ k, MeasurableSet {p | Q p ((slottedTrace (ω p) slots).take k)}) :
    MeasurableSet {p | Q p (replayUntilStop T (ξ p) (slottedTrace (ω p) slots))} := by
  have he : {p | Q p (replayUntilStop T (ξ p) (slottedTrace (ω p) slots))} =
      ⋃ k : ℕ, {p | selectsPrefix T (ξ p) (slottedTrace (ω p) slots) k} ∩
        {p | Q p ((slottedTrace (ω p) slots).take k)} := by
    ext p
    constructor
    · intro hp
      obtain ⟨k,hk,he⟩ := replay_selected_prefix T (ξ p) (slottedTrace (ω p) slots)
      refine Set.mem_iUnion.2 ⟨k,hk,?_⟩
      change Q p ((slottedTrace (ω p) slots).take k)
      rw [← he]
      exact hp
    · intro hp
      obtain ⟨k,hk,hp'⟩ := Set.mem_iUnion.mp hp
      change Q p (replayUntilStop T (ξ p) (slottedTrace (ω p) slots))
      rw [replay_eq_selected T (ξ p) (slottedTrace (ω p) slots) k hk]
      exact hp'
  rw [he]
  exact MeasurableSet.iUnion (fun k =>
    (selectsPrefix_trace_measurable T hT ξ ω hξ hω slots k).inter (hQ k))

end MetricMinTest
end

section
open MeasureTheory ProbabilityTheory

namespace MetricMinTest

 
def consumedVector {ι : Type} [DecidableEq ι] (h : List (ι × ℝ)) : ι → ℕ :=
  fun i => streamCount i h

 
def afterVector {ι : Type} (m : ι → ℕ) (ω : Tape ι) : Tape ι :=
  fun i t => ω i (m i + t)



theorem hist_eq_of_vector_prefix_agree {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ)
    (ω ω' : Tape ι) (m : ι → ℕ) (n : ℕ)
    (hag : ∀ i t, t < m i → ω i t = ω' i t)
    (hbudget : ∀ i, consumedVector (T.hist ξ ω n) i ≤ m i) :
    T.hist ξ ω n = T.hist ξ ω' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hp (i : ι) : consumedVector (T.hist ξ ω n) i ≤ m i :=
      (hist_streamCount_mono T ξ ω i (Nat.le_succ n)).trans (hbudget i)
    have hh := ih hp
    cases hq : T.next ξ (T.hist ξ ω n) with
    | none => simp only [Tester.hist, ← hh, hq]
    | some j =>
      have hj := hbudget j
      simp only [consumedVector, Tester.hist, hq, streamCount, List.countP_append,
        List.countP_cons, List.countP_nil, zero_add, decide_true, ↓reduceIte] at hj
      have hv : (T.hist ξ ω n).countP (fun p => decide (p.1 = j)) < m j := by omega
      simp only [Tester.hist, ← hh, hq, hag j _ hv]

theorem vector_gate_congr {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ)
    (ω ω' : Tape ι) (m : ι → ℕ) (n : ℕ) (Q : List (ι × ℝ) → Prop)
    (hag : ∀ i t, t < m i → ω i t = ω' i t) :
    (consumedVector (T.hist ξ ω n) = m ∧ Q (T.hist ξ ω n)) ↔
      (consumedVector (T.hist ξ ω' n) = m ∧ Q (T.hist ξ ω' n)) := by
  constructor
  · intro h
    have hh := hist_eq_of_vector_prefix_agree T ξ ω ω' m n hag (fun i => (congrFun h.1 i).le)
    simpa only [hh] using h
  · intro h
    have hh := hist_eq_of_vector_prefix_agree T ξ ω' ω m n
      (fun i t ht => (hag i t ht).symm) (fun i => (congrFun h.1 i).le)
    simpa only [hh] using h

theorem afterVector_measurable {ι : Type} (m : ι → ℕ) : Measurable (afterVector m) :=
  measurable_pi_lambda _ (fun j => measurable_pi_lambda _ (fun t =>
    (measurable_pi_apply (m j+t)).comp (measurable_pi_apply j)))

end MetricMinTest

namespace MetricMinTest.Supplement

 
theorem afterVector_map_streamLaw {ι : Type} (P : Instance ι) (m : ι → ℕ) :
    (streamLaw P).map (afterVector m) = streamLaw P := by
  change (Measure.infinitePi (fun j => Measure.infinitePi (fun _ : ℕ => P.law j))).map
    (fun ω j t => ω j (m j+t)) =
      Measure.infinitePi (fun j => Measure.infinitePi (fun _ : ℕ => P.law j))
  rw [Measure.infinitePi_map_pi _ (fun j => measurable_pi_lambda _
    (fun t => measurable_pi_apply (m j+t)))]
  congr 1
  funext j
  exact iid_tail_map (P.law j) (m j)



theorem vector_gate_factor_on_tape {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ)
    (μ : Measure (Tape ι))
    (hind : iIndepFun (fun (i : ι × ℕ) (ω : Tape ι) => ω i.1 i.2) μ)
    (m : ι → ℕ) (n : ℕ) (Q : List (ι × ℝ) → Prop) (E : Set (Tape ι))
    (hE : MeasurableSet E)
    (hG : MeasurableSet {ω : Tape ι | consumedVector (T.hist ξ ω n) = m ∧ Q (T.hist ξ ω n)}) :
    let G : Set (Tape ι) := {ω | consumedVector (T.hist ξ ω n) = m ∧ Q (T.hist ξ ω n)}
    let C : Set (Tape ι) := afterVector m ⁻¹' E
    μ (G ∩ C) = μ G * μ C := by
  classical
  intro G C
  let R : Set (ι × ℕ) := {i | m i.1 ≤ i.2}
  let S := Rᶜ
  let fill (v : S → ℝ) (i : ι) (t : ℕ) := if h : (i,t) ∈ S then v ⟨(i,t),h⟩ else 0
  let suffix (v : R → ℝ) (i : ι) (t : ℕ) := v ⟨(i,m i+t),Nat.le_add_right _ _⟩
  let A : Set (S → ℝ) := fill ⁻¹' G
  let B : Set (R → ℝ) := suffix ⁻¹' E
  have hf : Measurable fill := by
    apply measurable_pi_lambda
    intro i
    apply measurable_pi_lambda
    intro t
    by_cases h : (i,t) ∈ S
    · simpa only [fill,dif_pos h] using (measurable_pi_apply (⟨(i,t),h⟩ : S))
    · simp [fill,h]
  have hs : Measurable suffix := measurable_pi_lambda _ (fun _ =>
    measurable_pi_lambda _ (fun _ => measurable_pi_apply _))
  have heG : G = (fun (ω : Tape ι) (i : S) => ω i.1.1 i.1.2) ⁻¹' A := by
    ext ω
    apply vector_gate_congr
    intro i t ht
    have h : (i,t) ∈ S := by change ¬ m i ≤ t; omega
    simp [fill,h]
  have heC : C = (fun (ω : Tape ι) (i : R) => ω i.1.1 i.1.2) ⁻¹' B := rfl
  rw [heG,heC]
  exact coordinate_blocks_event_product μ (fun (p : ι × ℕ) (ω : Tape ι) => ω p.1 p.2)
    (fun p => (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)) hind
    S R disjoint_compl_left A B (hf hG) (hs hE)

end MetricMinTest.Supplement
end

section
open MeasureTheory ProbabilityTheory Function
open scoped ENNReal

namespace MetricMinTest.Supplement



theorem adaptive_suffix_event_factor {ι : Type} [Fintype ι] [DecidableEq ι]
    (T : Tester ι) (ξ : T.Ξ) (P : Instance ι) (n : ℕ)
    (Q : List (ι × ℝ) → Prop) (E : Set (Tape ι))
    (hE : MeasurableSet E)
    (hG : ∀ m : ι → ℕ, MeasurableSet {ω : Tape ι |
      consumedVector (T.hist ξ ω n) = m ∧ Q (T.hist ξ ω n)}) :
    let μ := streamLaw P
    μ {ω | Q (T.hist ξ ω n) ∧ afterVector (consumedVector (T.hist ξ ω n)) ω ∈ E} =
      μ {ω | Q (T.hist ξ ω n)} * μ E := by
  classical
  intro μ
  let G (m : ι → ℕ) : Set (Tape ι) :=
    {ω | consumedVector (T.hist ξ ω n) = m ∧ Q (T.hist ξ ω n)}
  let C (m : ι → ℕ) := afterVector m ⁻¹' E
  let D (m : ι → ℕ) := G m ∩ C m
  have heG : {ω : Tape ι | Q (T.hist ξ ω n)} = ⋃ m, G m := by
    ext ω
    constructor
    · intro h
      exact Set.mem_iUnion.2 ⟨consumedVector (T.hist ξ ω n),rfl,h⟩
    · intro h
      obtain ⟨m,hm⟩ := Set.mem_iUnion.mp h
      exact hm.2
  have heD : {ω : Tape ι |
      Q (T.hist ξ ω n) ∧ afterVector (consumedVector (T.hist ξ ω n)) ω ∈ E} = ⋃ m, D m := by
    ext ω
    constructor
    · rintro ⟨hQ,hE'⟩
      exact Set.mem_iUnion.2 ⟨consumedVector (T.hist ξ ω n),⟨rfl,hQ⟩,hE'⟩
    · intro h
      obtain ⟨m,hm,hc⟩ := Set.mem_iUnion.mp h
      exact ⟨hm.2,hm.1.symm ▸ hc⟩
  have hd : Pairwise (Disjoint on G) := by
    intro m k hne
    exact Set.disjoint_left.mpr (fun ω hm hk => hne (hm.1.symm.trans hk.1))
  have hdD : Pairwise (Disjoint on D) := by
    intro m k hne
    exact (hd hne).mono Set.inter_subset_left Set.inter_subset_left
  have hD (m : ι → ℕ) : MeasurableSet (D m) :=
    (hG m).inter (afterVector_measurable m hE)
  have hind : iIndepFun (fun (i : ι × ℕ) (ω : Tape ι) => ω i.1 i.2) μ :=
    iIndepFun_uncurry_infinitePi' (X := fun _ _ x => x) (fun j _ => P.law j)
      (fun _ _ => measurable_id)
  have hc (m : ι → ℕ) : μ (C m) = μ E := by
    change μ (afterVector m ⁻¹' E) = μ E
    rw [← Measure.map_apply (afterVector_measurable m) hE]
    exact congrArg (fun M : Measure (Tape ι) => M E) (afterVector_map_streamLaw P m)
  have hup (m : ι → ℕ) : μ (D m) = μ (G m) * μ E := by
    rw [← hc m]
    exact vector_gate_factor_on_tape T ξ μ hind m n Q E hE (hG m)
  rw [heG, heD, measure_iUnion hdD hD, measure_iUnion hd hG]
  simp_rw [hup]
  exact ENNReal.tsum_mul_right

end MetricMinTest.Supplement
end

section
open MeasureTheory ProbabilityTheory Function
open scoped ENNReal

namespace MetricMinTest.Supplement



theorem adaptive_stopped_suffix_event_factor {ι : Type} [Fintype ι] [DecidableEq ι]
    (T : Tester ι) (ξ : T.Ξ) (P : Instance ι)
    (Q : ℕ → List (ι × ℝ) → Prop) (E : Set (Tape ι))
    (hE : MeasurableSet E)
    (hQ : ∀ n : ℕ, MeasurableSet {ω : Tape ι | Q n (T.hist ξ ω n)})
    (hG : ∀ (n : ℕ) (m : ι → ℕ), MeasurableSet {ω : Tape ι |
      consumedVector (T.hist ξ ω n) = m ∧ Q n (T.hist ξ ω n)})
    (hdisj : Pairwise (Disjoint on (fun n : ℕ => {ω : Tape ι | Q n (T.hist ξ ω n)}))) :
    let μ := streamLaw P
    μ {ω | ∃ n, Q n (T.hist ξ ω n) ∧ afterVector (consumedVector (T.hist ξ ω n)) ω ∈ E} =
      μ {ω | ∃ n, Q n (T.hist ξ ω n)} * μ E := by
  classical
  intro μ
  let G (n : ℕ) : Set (Tape ι) := {ω | Q n (T.hist ξ ω n)}
  let D (n : ℕ) : Set (Tape ι) :=
    {ω | Q n (T.hist ξ ω n) ∧ afterVector (consumedVector (T.hist ξ ω n)) ω ∈ E}
  have hm (n : ℕ) : MeasurableSet (D n) := by
    have he : D n = ⋃ m : ι → ℕ,
        ({ω : Tape ι | consumedVector (T.hist ξ ω n) = m ∧ Q n (T.hist ξ ω n)} ∩
          afterVector m ⁻¹' E) := by
      ext ω
      constructor
      · rintro ⟨hq,he⟩
        exact Set.mem_iUnion.mpr ⟨consumedVector (T.hist ξ ω n), ⟨rfl,hq⟩,he⟩
      · intro hω
        obtain ⟨m,⟨he,hq⟩,hm⟩ := Set.mem_iUnion.mp hω
        exact ⟨hq,he.symm ▸ hm⟩
    rw [he]
    exact MeasurableSet.iUnion (fun m => (hG n m).inter (afterVector_measurable m hE))
  have hd : Pairwise (Disjoint on D) := by
    intro n k h
    exact (hdisj h).mono (fun _ hx => hx.1) (fun _ hx => hx.1)
  have heD : {ω : Tape ι | ∃ n, Q n (T.hist ξ ω n) ∧
      afterVector (consumedVector (T.hist ξ ω n)) ω ∈ E} = ⋃ n, D n := by
    ext ω
    change (∃ n, ω ∈ D n) ↔ ω ∈ ⋃ n, D n
    exact Set.mem_iUnion.symm
  have heG : {ω : Tape ι | ∃ n, Q n (T.hist ξ ω n)} = ⋃ n, G n := by
    ext ω
    change (∃ n, ω ∈ G n) ↔ ω ∈ ⋃ n, G n
    exact Set.mem_iUnion.symm
  have hf (n : ℕ) : μ (D n) = μ (G n) * μ E :=
    adaptive_suffix_event_factor T ξ P n (Q n) E hE (hG n)
  rw [heD,heG,measure_iUnion hd hm,measure_iUnion hdisj hQ]
  simp_rw [hf]
  exact ENNReal.tsum_mul_right

end MetricMinTest.Supplement
end

section
namespace MetricMinTest



abbrev Tester.rejectAtCap {ι : Type} (T : Tester ι) (N : ℕ) : Tester ι :=
  { Ξ := T.Ξ
    μξ := T.μξ
    next := fun ξ h => if N ≤ h.length then none else T.next ξ h
    accept := fun ξ h => if T.next ξ h = none then T.accept ξ h else false }

theorem hist_const_after_terminal {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ)
    (ω : Tape ι) (n k : ℕ) (hk : n ≤ k) (h : T.next ξ (T.hist ξ ω n) = none) :
    T.hist ξ ω k = T.hist ξ ω n := by
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k _ ih =>
    rw [Tester.hist, ih, h]

theorem rejectAtCap_hist_prefix {ι : Type} [DecidableEq ι] (T : Tester ι) (N : ℕ)
    (ξ : T.Ξ) (ω : Tape ι) (n : ℕ) (hn : n ≤ N) :
    (T.rejectAtCap N).hist ξ ω n = T.hist ξ ω n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hpre := ih (by omega)
    have hlen := (hist_length_le_or_stopped T ξ ω n).1
    simp only [Tester.hist, hpre]
    simp only [Tester.rejectAtCap, if_neg (by omega : ¬ N ≤ (T.hist ξ ω n).length)]

theorem rejectAtCap_stop_at_horizon {ι : Type} [DecidableEq ι] (T : Tester ι) (N : ℕ)
    (ξ : T.Ξ) (ω : Tape ι) :
    (T.rejectAtCap N).next ξ ((T.rejectAtCap N).hist ξ ω N) = none := by
  rw [rejectAtCap_hist_prefix T N ξ ω N le_rfl]
  change (if N ≤ (T.hist ξ ω N).length then none else T.next ξ (T.hist ξ ω N)) = none
  by_cases hn : N ≤ (T.hist ξ ω N).length
  · simp [hn]
  · rw [if_neg hn]
    exact (hist_length_le_or_stopped T ξ ω N).2 (lt_of_not_ge hn)

theorem rejectAtCap_stopTime_le {ι : Type} [DecidableEq ι] (T : Tester ι) (N : ℕ)
    (ξ : T.Ξ) (ω : Tape ι) :
    (T.rejectAtCap N).stopTime ξ ω ≤ (N : ℕ∞) :=
  iInf_le_of_le N (iInf_le _ (rejectAtCap_stop_at_horizon T N ξ ω))

theorem stopTime_le_iff_has_terminal_prefix {ι : Type} [DecidableEq ι] (T : Tester ι)
    (ξ : T.Ξ) (ω : Tape ι) (N : ℕ) :
    T.stopTime ξ ω ≤ (N : ℕ∞) ↔ ∃ n ≤ N, T.next ξ (T.hist ξ ω n) = none := by
  constructor
  · intro hn
    by_contra ht
    have hh : ((N+1 : ℕ) : ℕ∞) ≤ T.stopTime ξ ω := by
      unfold Tester.stopTime
      refine le_iInf (fun n => le_iInf (fun hn' => ?_))
      have hNn : N+1 ≤ n := by
        by_contra hf
        exact ht ⟨n,by omega,hn'⟩
      exact_mod_cast hNn
    have hl := hh.trans hn
    exact (by omega : ¬ N+1 ≤ N) (by exact_mod_cast hl)
  · rintro ⟨n,hn,ht⟩
    exact iInf_le_of_le n (iInf_le_of_le ht (by exact_mod_cast hn))



theorem rejectAtCap_accepts_iff {ι : Type} [DecidableEq ι] (T : Tester ι)
    (N : ℕ) (ξ : T.Ξ) (ω : Tape ι) :
    (T.rejectAtCap N).Accepts ξ ω ↔ T.Accepts ξ ω ∧ T.stopTime ξ ω ≤ (N : ℕ∞) := by
  constructor
  · rintro ⟨n,hn,ha⟩
    let k := min n N
    have htake : (T.rejectAtCap N).hist ξ ω n = T.hist ξ ω k := by
      by_cases hh : n ≤ N
      · exact (min_eq_left hh).symm ▸ rejectAtCap_hist_prefix T N ξ ω n hh
      · have hk : k = N := min_eq_right (le_of_not_ge hh)
        rw [hk, hist_const_after_terminal (T.rejectAtCap N) ξ ω N n (le_of_not_ge hh)
          (rejectAtCap_stop_at_horizon T N ξ ω), rejectAtCap_hist_prefix T N ξ ω N le_rfl]
    rw [htake] at ha
    change (if T.next ξ (T.hist ξ ω k) = none then T.accept ξ (T.hist ξ ω k) else false) = true at ha
    have hs : T.next ξ (T.hist ξ ω k) = none := by
      by_contra hu
      rw [if_neg hu] at ha
      cases ha
    rw [if_pos hs] at ha
    exact ⟨⟨k,hs,ha⟩,(stopTime_le_iff_has_terminal_prefix T ξ ω N).2 ⟨k,min_le_right _ _,hs⟩⟩
  · rintro ⟨⟨n,hn,ha⟩,ht⟩
    obtain ⟨k,hk,hkn⟩ := (stopTime_le_iff_has_terminal_prefix T ξ ω N).1 ht
    have he : T.hist ξ ω n = T.hist ξ ω k := by
      by_cases h : n ≤ k
      · exact (hist_const_after_terminal T ξ ω n k h hn).symm
      · exact hist_const_after_terminal T ξ ω k n (le_of_not_ge h) hkn
    have hak : T.accept ξ (T.hist ξ ω k) = true := he ▸ ha
    refine ⟨k,?_,?_⟩
    · rw [rejectAtCap_hist_prefix T N ξ ω k hk]
      change (if N ≤ (T.hist ξ ω k).length then none else T.next ξ (T.hist ξ ω k)) = none
      simp [hkn]
    · rw [rejectAtCap_hist_prefix T N ξ ω k hk]
      change (if T.next ξ (T.hist ξ ω k) = none then T.accept ξ (T.hist ξ ω k) else false) = true
      simpa only [hkn, if_true] using hak

theorem rejectAtCap_stopTime_eq_min {ι : Type} [DecidableEq ι] (T : Tester ι)
    (N : ℕ) (ξ : T.Ξ) (ω : Tape ι) :
    (T.rejectAtCap N).stopTime ξ ω = min (T.stopTime ξ ω) (N : ℕ∞) := by
  apply le_antisymm
  · apply le_min _ (rejectAtCap_stopTime_le T N ξ ω)
    unfold Tester.stopTime
    refine le_iInf (fun n => le_iInf (fun hn => ?_))
    by_cases h : n ≤ N
    · have hq : (T.rejectAtCap N).next ξ ((T.rejectAtCap N).hist ξ ω n) = none := by
        rw [rejectAtCap_hist_prefix T N ξ ω n h]
        change (if N ≤ (T.hist ξ ω n).length then none else T.next ξ (T.hist ξ ω n)) = none
        simp [hn]
      exact iInf_le_of_le n (iInf_le _ hq)
    · have hNn : (N : ℕ∞) ≤ (n : ℕ∞) := by exact_mod_cast (le_of_not_ge h)
      exact (rejectAtCap_stopTime_le T N ξ ω).trans hNn
  · conv_rhs => unfold Tester.stopTime
    refine le_iInf (fun n => le_iInf (fun hn => ?_))
    by_cases h : N ≤ n
    · exact (min_le_right _ _).trans (by exact_mod_cast h)
    · have hlen := (hist_length_le_or_stopped T ξ ω n).1
      rw [rejectAtCap_hist_prefix T N ξ ω n (by omega)] at hn
      change (if N ≤ (T.hist ξ ω n).length then none else T.next ξ (T.hist ξ ω n)) = none at hn
      rw [if_neg (by omega : ¬ N ≤ (T.hist ξ ω n).length)] at hn
      exact (min_le_left _ _).trans ((stopTime_le_iff_has_terminal_prefix T ξ ω n).2 ⟨n,le_rfl,hn⟩)

end MetricMinTest
end

section
open MeasureTheory
namespace MetricMinTest.Supplement
noncomputable def randBallBitLaw (π : ℝ) : Measure Bool :=
  Real.toNNReal π • Measure.dirac true + Real.toNNReal (1-π) • Measure.dirac false

theorem randBallBitLaw_probability {π : ℝ} (h : π ∈ Set.Icc (0:ℝ) 1) :
    IsProbabilityMeasure (randBallBitLaw π) := by
  constructor
  simp [randBallBitLaw, Measure.add_apply, Measure.smul_apply]
  change ENNReal.ofReal π + ENNReal.ofReal (1-π) = 1
  rw [
    ← ENNReal.ofReal_add h.1 (sub_nonneg.mpr h.2)]
  simp


end MetricMinTest.Supplement
end

section
open MeasureTheory
open scoped ENNReal BigOperators

namespace MetricMinTest.Supplement

theorem exp_four_ge_fortySix : (46 : ℝ) ≤ Real.exp 4 := by
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 4) 7)
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem exp_third_le_sevenFifths : Real.exp (1/3 : ℝ) ≤ 7/5 := by
  refine (Real.exp_bound' (x := (1/3 : ℝ)) (by norm_num) (by norm_num)
    (n := 4) (by norm_num)).trans ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem log_four_ge_fourThirds : (4/3 : ℝ) ≤ Real.log 4 := by
  apply (Real.exp_le_exp).mp
  rw [Real.exp_log (by norm_num : (0 : ℝ) < 4)]
  have he : Real.exp (4/3 : ℝ) = Real.exp (1/3 : ℝ)^4 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [he]
  have h := pow_le_pow_left₀ (Real.exp_pos (1/3 : ℝ)).le exp_third_le_sevenFifths 4
  exact h.trans (by norm_num)

theorem ballCoverCost_ge_one {ι : Type} [Fintype ι] [Nonempty ι]
    (d : ι → ι → ℝ) (hd : IsPseudometric d) (γ : ℝ)
    (hγ : γ ∈ Set.Ioc (0 : ℝ) (1/4)) (y : ι × ι → ℝ) (hy : IsBallCover d γ y) :
    1 ≤ ballCoverCost d γ y := by
  classical
  let i : ι := Classical.choice inferInstance
  let s := Finset.univ.filter (fun p : ι × ι => d p.1 p.2 < γ)
  let t := s.filter (fun p => d i p.1 ≤ d p.1 p.2)
  have he : t = Finset.univ.filter (fun p : ι × ι => d p.1 p.2 < γ ∧ d i p.1 ≤ d p.1 p.2) := by
    ext p
    simp [s,t,Finset.mem_filter]
  have hcov : 1 ≤ ∑ p ∈ t, y p := by rw [he]; exact hy.2 i
  have ht : t ⊆ s := Finset.filter_subset _ _
  have hweak : (∑ p ∈ t, y p) ≤ ∑ p ∈ s, y p :=
    Finset.sum_le_sum_of_subset_of_nonneg ht (fun p _ _ => hy.1 p)
  refine hcov.trans (hweak.trans ?_)
  apply Finset.sum_le_sum
  intro p hp
  have hr : d p.1 p.2 < γ := (Finset.mem_filter.mp hp).2
  have hn : 0 ≤ d p.1 p.2 := by
    have H := hd.2.2 p.1 p.2 p.1
    rw [hd.1 p.1, ← hd.2.1 p.1 p.2] at H
    linarith
  have h0 : 0 < γ - d p.1 p.2 := sub_pos.mpr hr
  have h1 : γ-d p.1 p.2 ≤ 1 := by linarith [hγ.2]
  have hi : 1 ≤ ((γ-d p.1 p.2)^2)⁻¹ := by
    rw [← one_div,le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul h1 h1 h0.le zero_le_one]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hi (hy.1 p)

theorem d3_base_error : 2*Real.exp (-4) ≤ 1/16 := by
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  nlinarith [exp_four_ge_fortySix]

theorem d3_capped_error : 2*Real.exp (-4) + (34:ℝ)/320 ≤ 3/20 := by
  have ht : 2*Real.exp (-4) ≤ (2:ℝ)/46 := by
    rw [Real.exp_neg, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) exp_four_ge_fortySix
  linarith

theorem d3_tilt_uncapped (q : ℝ) (hq : q ≤ 1/16) :
    (1-q)/4 + q*4 ≤ 1/2 := by linarith

theorem d3_tilt_capped (q : ℝ) (hq : q ≤ 3/20) :
    (1-q)/(12/5) + q*(12/5) ≤ 5/7 := by linarith

theorem d3_rounds_and_cost (C L : ℝ) (hC : 1 ≤ C) (hL : (4/3:ℝ) ≤ L) :
    let N := ⌈320*C⌉₊
    let m := ⌈3*L⌉₊
    (320*C ≤ (N:ℝ)) ∧ (3*L ≤ (m:ℝ)) ∧
    (N:ℝ)*(m:ℝ) ≤ 1300*C*L ∧ 34*C*(m:ℝ) ≤ 162*C*L := by
  intro N m
  have hN0 : 0 ≤ 320*C := by positivity
  have hm0 : 0 ≤ 3*L := by positivity
  have hN : (N:ℝ) ≤ 321*C := by
    have h := (Nat.ceil_lt_add_one hN0).le
    change (N:ℝ) ≤ 320*C+1 at h
    linarith
  have hm : (m:ℝ) ≤ (15/4)*L := by
    have h := (Nat.ceil_lt_add_one hm0).le
    change (m:ℝ) ≤ 3*L+1 at h
    linarith
  refine ⟨Nat.le_ceil _,Nat.le_ceil _,?_,?_⟩
  · have hh := mul_le_mul hN hm (by positivity : 0 ≤ (m:ℝ)) (by positivity : 0 ≤ 321*C)
    have hCL : 0 ≤ C*L := by positivity
    nlinarith
  · have hh := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 34*C)
    have hCL : 0 ≤ C*L := by positivity
    nlinarith

end MetricMinTest.Supplement
end

section
open scoped ENNReal BigOperators

namespace MetricMinTest.Supplement

theorem exp_half_le_two : Real.exp (1/2 : ℝ) ≤ 2 := by
  refine (Real.exp_bound' (x := (1/2 : ℝ)) (by norm_num) (by norm_num)
    (n := 4) (by norm_num)).trans ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem d3_probability_rounding (δ : ℝ) (hδ : δ ∈ Set.Ioc (0:ℝ) (1/4)) :
    let L := Real.log (1/δ)
    let m := ⌈2*L⌉₊
    let M := ⌈3*L⌉₊
    (1/2 : ℝ)^m ≤ δ ∧ (5/7 : ℝ)^M ≤ δ ∧ (4/3 : ℝ) ≤ L := by
  intro L m M
  have hL : (4/3:ℝ) ≤ L :=
    log_four_ge_fourThirds.trans (Real.log_le_log (by norm_num)
      ((le_div_iff₀ hδ.1).2 (by linarith [hδ.2])))
  have hδeq : Real.exp (-L) = δ := by
    dsimp [L]
    rw [Real.exp_neg, Real.exp_log (one_div_pos.mpr hδ.1), one_div, inv_inv]
  have hsmall : (1/2:ℝ) ≤ Real.exp (-(1/2:ℝ)) := by
    rw [Real.exp_neg,one_div]
    exact inv_le_inv₀ (by norm_num) (Real.exp_pos _) |>.2 (by simpa only [one_div] using exp_half_le_two)
  have hlarge : (5/7:ℝ) ≤ Real.exp (-(1/3:ℝ)) := by
    rw [Real.exp_neg,show (5/7:ℝ) = (7/5:ℝ)⁻¹ by norm_num]
    exact inv_le_inv₀ (by norm_num) (Real.exp_pos _) |>.2 exp_third_le_sevenFifths
  refine ⟨?_,?_,hL⟩
  · have hm : 2*L ≤ (m:ℝ) := Nat.le_ceil _
    calc
      _ ≤ Real.exp (-(1/2:ℝ))^m := pow_le_pow_left₀ (by norm_num) hsmall _
      _ = Real.exp ((m:ℝ)*(-(1/2:ℝ))) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (-L) := Real.exp_le_exp.mpr (by linarith)
      _ = δ := hδeq
  · have hm : 3*L ≤ (M:ℝ) := Nat.le_ceil _
    calc
      _ ≤ Real.exp (-(1/3:ℝ))^M := pow_le_pow_left₀ (by norm_num) hlarge _
      _ = Real.exp ((M:ℝ)*(-(1/3:ℝ))) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (-L) := Real.exp_le_exp.mpr (by linarith)
      _ = δ := hδeq

theorem d3_uncapped_round_cost (C L : ℝ) (hC : 0 ≤ C) (hL : (4/3:ℝ) ≤ L) :
    34*C*(⌈2*L⌉₊ : ℝ) ≤ 100*C*L := by
  have hm := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 2*L)).le
  have hm' : (⌈2*L⌉₊ : ℝ) ≤ (11/4)*L := by linarith
  have h := mul_le_mul_of_nonneg_left hm' (by positivity : 0 ≤ 34*C)
  have hc : 0 ≤ C*L := by positivity
  nlinarith

end MetricMinTest.Supplement
end

section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace MetricMinTest.Supplement

open Classical in
theorem lintegral_indicator_tilt {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A : Set Ω) (hA : MeasurableSet A) (r : ℝ) (hr : 0 ≤ r) :
    ∫⁻ ω, (if ω ∈ A then ENNReal.ofReal r else ENNReal.ofReal r⁻¹) ∂μ =
      ENNReal.ofReal ((1-(μ A).toReal)/r + (μ A).toReal*r) := by
  classical
  let f := A.indicator (fun _ => ENNReal.ofReal r)
  let g := Aᶜ.indicator (fun _ => ENNReal.ofReal r⁻¹)
  have he : (fun ω => if ω ∈ A then ENNReal.ofReal r else ENNReal.ofReal r⁻¹) = fun ω => f ω + g ω := by
    funext ω
    by_cases h : ω ∈ A <;> simp [h,f,g,Set.indicator]
  rw [he,lintegral_add_left (measurable_const.indicator hA)]
  change (∫⁻ ω, f ω ∂μ) + (∫⁻ ω, g ω ∂μ) = _
  rw [show (∫⁻ ω, f ω ∂μ) = ENNReal.ofReal r * μ A from lintegral_indicator_const hA _,
    show (∫⁻ ω, g ω ∂μ) = ENNReal.ofReal r⁻¹ * μ Aᶜ from lintegral_indicator_const hA.compl _]
  have h1 : μ A ≤ 1 := by rw [← measure_univ (μ:=μ)]; exact measure_mono (subset_univ _)
  have ha : ENNReal.ofReal (μ A).toReal = μ A := ENNReal.ofReal_toReal (measure_ne_top μ _)
  have hc : ENNReal.ofReal (1-(μ A).toReal) = μ Aᶜ := by
    rw [measure_compl hA (measure_ne_top μ _),measure_univ]
    have h : (μ A).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono (by simp : (1:ℝ≥0∞) ≠ ⊤) h1
    rw [ENNReal.ofReal_sub 1 ENNReal.toReal_nonneg,ha,ENNReal.ofReal_one]
  rw [← ha, ← hc, ← ENNReal.ofReal_mul hr, ← ENNReal.ofReal_mul (inv_nonneg.mpr hr),
    ← ENNReal.ofReal_add (by positivity) (by
      have hh : 0 ≤ 1-(μ A).toReal := by
        have h : (μ A).toReal ≤ 1 := by
          simpa using ENNReal.toReal_mono (by simp : (1:ℝ≥0∞) ≠ ⊤) h1
        linarith
      positivity)]
  simp only [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
  congr 1
  rw [div_eq_mul_inv]
  ring

end MetricMinTest.Supplement
end

section
open MeasureTheory
open scoped ENNReal BigOperators

namespace MetricMinTest



noncomputable def scanRounds {ι : Type} (T : Tester ι) :
    ℕ → (ℕ → T.Ξ) → List (ι × ℝ) → List Bool × Option ι
  | 0, _, _ => ([], none)
  | k+1, ξ, h =>
    let h₀ := replayUntilStop T (ξ 0) h
    match T.next (ξ 0) h₀ with
    | some j => ([], some j)
    | none =>
      let r := scanRounds T k (fun j => ξ (j+1)) (h.drop h₀.length)
      (T.accept (ξ 0) h₀ :: r.1, r.2)

 
noncomputable abbrev Tester.repeatUnpadded {ι : Type} (T : Tester ι) (k : ℕ) : Tester ι :=
  { Ξ := ℕ → T.Ξ
    μξ := Measure.infinitePi (fun _ : ℕ => T.μξ)
    next := fun ξ h => (scanRounds T k ξ h).2
    accept := fun ξ h => decide (k/2 < ((scanRounds T k ξ h).1.filter id).length) }

theorem replay_append_stopped {ι : Type} (T : Tester ι) (s : T.Ξ)
    (xs zs : List (ι × ℝ)) (ht : T.next s (replayUntilStop T s xs) = none) :
    replayUntilStop T s (xs ++ zs) = replayUntilStop T s xs := by
  induction zs using List.reverseRecOn with
  | nil => simp
  | append_singleton ys y ih =>
    rw [← List.append_assoc, replayUntilStop_snoc, ih, ht]
    rfl

theorem scanRounds_after_first {ι : Type} (T : Tester ι) (k : ℕ)
    (ξ : ℕ → T.Ξ) (xs zs : List (ι × ℝ))
    (hr : replayUntilStop T (ξ 0) xs = xs) (ht : T.next (ξ 0) xs = none) :
    scanRounds T (k+1) ξ (xs ++ zs) =
      let r := scanRounds T k (fun j => ξ (j+1)) zs
      (T.accept (ξ 0) xs :: r.1, r.2) := by
  have he := (replay_append_stopped T (ξ 0) xs zs (by simpa only [hr] using ht)).trans hr
  simp only [scanRounds, he, ht, List.drop_left]

theorem scanRounds_in_first {ι : Type} (T : Tester ι) (k : ℕ)
    (ξ : ℕ → T.Ξ) (xs : List (ι × ℝ)) (j : ι)
    (hr : replayUntilStop T (ξ 0) xs = xs) (ht : T.next (ξ 0) xs = some j) :
    scanRounds T (k+1) ξ xs = ([],some j) := by
  simp only [scanRounds,hr,ht]



noncomputable def firstStopIndex {ι : Type} [DecidableEq ι] (T : Tester ι)
    (s : T.Ξ) (ω : Tape ι) : ℕ := by
  classical
  exact if h : ∃ n, T.next s (T.hist s ω n) = none then Nat.find h else 0

theorem exists_stop_of_finite {ι : Type} [DecidableEq ι] (T : Tester ι) (s : T.Ξ)
    (ω : Tape ι) (h : T.stopTime s ω ≠ ⊤) :
    ∃ n, T.next s (T.hist s ω n) = none := by
  classical
  by_contra he
  apply h
  have hf (n : ℕ) : ¬ T.next s (T.hist s ω n) = none := fun hn => he ⟨n,hn⟩
  simp [Tester.stopTime,hf]

theorem firstStopIndex_terminal {ι : Type} [DecidableEq ι] (T : Tester ι) (s : T.Ξ)
    (ω : Tape ι) (h : T.stopTime s ω ≠ ⊤) :
    T.next s (T.hist s ω (firstStopIndex T s ω)) = none := by
  classical
  unfold firstStopIndex
  rw [dif_pos (exists_stop_of_finite T s ω h)]
  exact Nat.find_spec (exists_stop_of_finite T s ω h)

theorem firstStopIndex_before {ι : Type} [DecidableEq ι] (T : Tester ι) (s : T.Ξ)
    (ω : Tape ι) (h : T.stopTime s ω ≠ ⊤) (j : ℕ) (hj : j < firstStopIndex T s ω) :
    T.next s (T.hist s ω j) ≠ none := by
  classical
  unfold firstStopIndex at hj
  rw [dif_pos (exists_stop_of_finite T s ω h)] at hj
  exact Nat.find_min _ hj

theorem stopTime_eq_firstStopIndex {ι : Type} [DecidableEq ι] (T : Tester ι) (s : T.Ξ)
    (ω : Tape ι) (h : T.stopTime s ω ≠ ⊤) :
    T.stopTime s ω = (firstStopIndex T s ω : ℕ∞) := by
  apply le_antisymm
  · exact iInf_le_of_le _ (iInf_le _ (firstStopIndex_terminal T s ω h))
  · apply le_iInf
    intro n
    apply le_iInf
    intro hterm
    exact_mod_cast Nat.le_of_not_gt (fun hn => firstStopIndex_before T s ω h n hn hterm)

theorem hist_length_before_firstStop {ι : Type} [DecidableEq ι] (T : Tester ι) (s : T.Ξ)
    (ω : Tape ι) (h : T.stopTime s ω ≠ ⊤) (n : ℕ) (hn : n ≤ firstStopIndex T s ω) :
    (T.hist s ω n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hactive := firstStopIndex_before T s ω h n (Nat.lt_of_succ_le hn)
    rw [Tester.hist]
    split
    · rename_i hx
      exact (hactive hx).elim
    · simp [ih ((Nat.le_succ n).trans hn)]

theorem hist_replay_before_firstStop {ι : Type} [DecidableEq ι] (T : Tester ι) (s : T.Ξ)
    (ω : Tape ι) (h : T.stopTime s ω ≠ ⊤) (n : ℕ) (hn : n ≤ firstStopIndex T s ω) :
    replayUntilStop T s (T.hist s ω n) = T.hist s ω n := by
  have hlen := hist_length_before_firstStop T s ω h n hn
  have hs : selectsPrefix T s (T.hist s ω n) n := by
    refine ⟨hlen.ge,Or.inl hlen.symm,fun j hj => ?_⟩
    rw [hist_take_eq_hist T s ω n j (by omega)]
    exact firstStopIndex_before T s ω h j (hj.trans_le hn)
  rw [replay_eq_selected T s _ n hs]
  exact List.take_of_length_le hlen.le

end MetricMinTest
end

section
open MeasureTheory
open scoped ENNReal BigOperators

namespace MetricMinTest



noncomputable def abstractRounds {ι : Type} [DecidableEq ι] (T : Tester ι) :
    ℕ → (ℕ → T.Ξ) → Tape ι → List (ι × ℝ) × List Bool
  | 0, _, _ => ([],[])
  | k+1, ξ, ω =>
    let h := T.hist (ξ 0) ω (firstStopIndex T (ξ 0) ω)
    let r := abstractRounds T k (fun j => ξ (j+1)) (afterVector (consumedVector h) ω)
    (h ++ r.1, T.accept (ξ 0) h :: r.2)

theorem abstractRounds_votes_length {ι : Type} [DecidableEq ι] (T : Tester ι) (k : ℕ)
    (ξ : ℕ → T.Ξ) (ω : Tape ι) : (abstractRounds T k ξ ω).2.length = k := by
  induction k generalizing ξ ω with
  | zero => rfl
  | succ k ih => simp only [abstractRounds,List.length_cons,ih]

 
def TraceMatches {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ) (ω : Tape ι)
    (xs : List (ι × ℝ)) : Prop :=
  ∀ n : ℕ, ∀ h : n < xs.length,
    T.next ξ (xs.take n) = some xs[n].1 ∧
    xs[n].2 = ω xs[n].1 (streamCount xs[n].1 (xs.take n))

theorem traceMatches_hist {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ)
    (ω : Tape ι) (n : ℕ) : TraceMatches T ξ ω (T.hist ξ ω n) := by
  intro k hk
  exact ⟨hist_replay_label T ξ ω n k hk,hist_coordinate T ξ ω n k hk⟩

theorem hist_eq_take_of_traceMatches {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ)
    (ω : Tape ι) (xs : List (ι × ℝ)) (h : TraceMatches T ξ ω xs) (n : ℕ)
    (hn : n ≤ xs.length) : T.hist ξ ω n = xs.take n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hp := ih (by omega)
    have hlt : n < xs.length := by omega
    obtain ⟨hnx,hobs⟩ := h n hlt
    rw [Tester.hist,hp,hnx,List.take_succ_eq_append_getElem hlt]
    change xs.take n ++ [(xs[n].1,ω xs[n].1 (streamCount xs[n].1 (xs.take n)))] = _
    rw [show (xs[n].1,ω xs[n].1 (streamCount xs[n].1 (xs.take n))) = xs[n] from
      Prod.ext rfl hobs.symm]

theorem abstractRounds_traceMatches {ι : Type} [DecidableEq ι] (T : Tester ι)
    (hfin : ∀ s ω, T.stopTime s ω ≠ ⊤)
    (k : ℕ) (ξ : ℕ → T.Ξ) (ω : Tape ι) :
    TraceMatches (T.repeatUnpadded k) ξ ω (abstractRounds T k ξ ω).1 := by
  induction k generalizing ξ ω with
  | zero => intro n hn; simp [abstractRounds] at hn
  | succ k ih =>
    let n₀ := firstStopIndex T (ξ 0) ω
    let h := T.hist (ξ 0) ω n₀
    let ξ' : ℕ → T.Ξ := fun j => ξ (j+1)
    let ω' := afterVector (consumedVector h) ω
    let rest := (abstractRounds T k ξ' ω').1
    have hh : h.length = n₀ := hist_length_before_firstStop T (ξ 0) ω (hfin _ _) _ le_rfl
    have ht : T.next (ξ 0) h = none := firstStopIndex_terminal T (ξ 0) ω (hfin _ _)
    have hr : replayUntilStop T (ξ 0) h = h :=
      hist_replay_before_firstStop T (ξ 0) ω (hfin _ _) _ le_rfl
    change TraceMatches (T.repeatUnpadded (k+1)) ξ ω (h ++ rest)
    intro i hi
    by_cases hlt : i < h.length
    · have hp := traceMatches_hist T (ξ 0) ω n₀ i hlt
      change T.next (ξ 0) (h.take i) = some h[i].1 ∧
        h[i].2 = ω h[i].1 (streamCount h[i].1 (h.take i)) at hp
      rw [List.take_append_of_le_length hlt.le,List.getElem_append_left hlt]
      refine ⟨?_,hp.2⟩
      change (scanRounds T (k+1) ξ (h.take i)).2 = some h[i].1
      have hrep : replayUntilStop T (ξ 0) (h.take i) = h.take i := by
        rw [hist_take_eq_hist T (ξ 0) ω n₀ i hlt.le]
        apply hist_replay_before_firstStop T (ξ 0) ω (hfin _ _)
        omega
      rw [scanRounds_in_first T k ξ _ _ hrep hp.1]
    · have hge : h.length ≤ i := le_of_not_gt hlt
      have hshort : i-h.length < rest.length := by simp only [List.length_append] at hi; omega
      obtain ⟨hrnext,hrobs⟩ := ih ξ' ω' (i-h.length) hshort
      change (scanRounds T k ξ' (rest.take (i-h.length))).2 = some rest[i-h.length].1 at hrnext
      change rest[i-h.length].2 = ω' rest[i-h.length].1
        (streamCount rest[i-h.length].1 (rest.take (i-h.length))) at hrobs
      rw [List.getElem_append_right hge,List.take_append,List.take_of_length_le hge]
      constructor
      · change (scanRounds T (k+1) ξ (h ++ rest.take (i-h.length))).2 = _
        rw [scanRounds_after_first T k ξ h _ hr ht]
        exact hrnext
      · rw [hrobs]
        change ω _ (_+_) = ω _ _
        simp [ω',afterVector,consumedVector,streamCount,List.countP_append]

theorem scanRounds_abstract_final {ι : Type} [DecidableEq ι] (T : Tester ι)
    (hfin : ∀ s ω, T.stopTime s ω ≠ ⊤)
    (k : ℕ) (ξ : ℕ → T.Ξ) (ω : Tape ι) :
    let r := abstractRounds T k ξ ω
    scanRounds T k ξ r.1 = (r.2,none) := by
  intro r
  induction k generalizing ξ ω with
  | zero => rfl
  | succ k ih =>
    let h := T.hist (ξ 0) ω (firstStopIndex T (ξ 0) ω)
    let ξ' : ℕ → T.Ξ := fun j => ξ (j+1)
    let ω' := afterVector (consumedVector h) ω
    let rr := abstractRounds T k ξ' ω'
    have ht : T.next (ξ 0) h = none := firstStopIndex_terminal T (ξ 0) ω (hfin _ _)
    have hr : replayUntilStop T (ξ 0) h = h :=
      hist_replay_before_firstStop T (ξ 0) ω (hfin _ _) _ le_rfl
    change scanRounds T (k+1) ξ (h ++ rr.1) = ((T.accept (ξ 0) h)::rr.2,none)
    rw [scanRounds_after_first T k ξ h rr.1 hr ht]
    have he := ih ξ' ω'
    change scanRounds T k ξ' rr.1 = (rr.2,none) at he
    rw [he]

theorem repeatUnpadded_physical {ι : Type} [DecidableEq ι] (T : Tester ι)
    (hfin : ∀ s ω, T.stopTime s ω ≠ ⊤)
    (k : ℕ) (ξ : ℕ → T.Ξ) (ω : Tape ι) :
    let R := T.repeatUnpadded k
    let r := abstractRounds T k ξ ω
    R.hist ξ ω r.1.length = r.1 ∧
    R.stopTime ξ ω = (r.1.length : ℕ∞) ∧
    (R.Accepts ξ ω ↔ k/2 < (r.2.filter id).length) := by
  intro R r
  have hh := abstractRounds_traceMatches T hfin k ξ ω
  have hhist (n : ℕ) (hn : n ≤ r.1.length) : R.hist ξ ω n = r.1.take n :=
    hist_eq_take_of_traceMatches R ξ ω r.1 hh n hn
  have hf : R.hist ξ ω r.1.length = r.1 := by
    rw [hhist r.1.length le_rfl,List.take_length]
  have hscan : scanRounds T k ξ r.1 = (r.2,none) :=
    scanRounds_abstract_final T hfin k ξ ω
  have ht : R.next ξ (R.hist ξ ω r.1.length) = none := by
    rw [hf]
    exact congrArg Prod.snd hscan
  have hstop : R.stopTime ξ ω = (r.1.length : ℕ∞) := by
    apply le_antisymm
    · exact iInf_le_of_le _ (iInf_le _ ht)
    · apply le_iInf
      intro n
      apply le_iInf
      intro hno
      exact_mod_cast Nat.le_of_not_gt (fun hn => by
        rw [hhist n hn.le,(hh n hn).1] at hno
        cases hno)
  refine ⟨hf,hstop,?_⟩
  have hacc : R.accept ξ (R.hist ξ ω r.1.length) = decide (k/2 < (r.2.filter id).length) := by
    rw [hf]
    change decide (k/2 < ((scanRounds T k ξ r.1).1.filter id).length) = _
    rw [hscan]
  have hlater (m : ℕ) : R.hist ξ ω (r.1.length + m) = R.hist ξ ω r.1.length := by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.add_succ,Tester.hist,ih,ht]
  constructor
  · rintro ⟨n,hn,ha⟩
    have hp : r.1.length ≤ n := by
      have he : R.stopTime ξ ω ≤ (n : ℕ∞) := iInf_le_of_le _ (iInf_le _ hn)
      rw [hstop] at he
      exact_mod_cast he
    have he : R.hist ξ ω n = R.hist ξ ω r.1.length := by
      obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hp
      exact hlater m
    rw [he,hacc] at ha
    exact of_decide_eq_true ha
  · intro h
    exact ⟨_,ht,hacc.trans (decide_eq_true h)⟩

theorem abstractRounds_len_bound {ι : Type} [DecidableEq ι] (T : Tester ι) (N : ℕ)
    (hfin : ∀ s ω, T.stopTime s ω ≠ ⊤) (hN : ∀ s ω, T.stopTime s ω ≤ (N : ℕ∞))
    (k : ℕ) (ξ : ℕ → T.Ξ) (ω : Tape ι) : (abstractRounds T k ξ ω).1.length ≤ k*N := by
  induction k generalizing ξ ω with
  | zero => simp [abstractRounds]
  | succ k ih =>
    have hf := hfin (ξ 0) ω
    have hl := hist_length_before_firstStop T (ξ 0) ω hf (firstStopIndex T (ξ 0) ω) le_rfl
    have h0 := hN (ξ 0) ω
    rw [stopTime_eq_firstStopIndex T (ξ 0) ω hf] at h0
    have hle : firstStopIndex T (ξ 0) ω ≤ N := by exact_mod_cast h0
    simp only [abstractRounds,List.length_append,hl,Nat.succ_mul]
    exact (Nat.add_le_add hle (ih _ _)).trans_eq (Nat.add_comm _ _)

end MetricMinTest
end

section
open MeasureTheory MetricMinTest.Supplement
open scoped ENNReal BigOperators

namespace MetricMinTest

theorem scanRounds_fibre_measurable {ι Ω : Type} [Countable ι] [MeasurableSpace Ω]
    (T : Tester ι) (hT : T.HasBorelTrace) (k : ℕ)
    (ξ : Ω → ℕ → T.Ξ) (ω : Ω → Tape ι)
    (hξ : Measurable ξ) (hω : Measurable ω) (slots : List (ι × ℕ))
    (v : List Bool × Option ι) :
    MeasurableSet {p | scanRounds T k (ξ p) (slottedTrace (ω p) slots) = v} := by
  classical
  induction k generalizing ξ slots v with
  | zero =>
    change MeasurableSet {p : Ω | (([],none) : List Bool × Option ι) = v}
    exact MeasurableSet.const _
  | succ k ih =>
    let s (p : Ω) := ξ p 0
    have hs : Measurable s := hξ.eval
    let shift (p : Ω) (j : ℕ) := ξ p (j+1)
    have hshift : Measurable shift := measurable_pi_lambda _ (fun j => hξ.eval)
    let h (p : Ω) := slottedTrace (ω p) slots
    let len (p : Ω) := (replayUntilStop T (s p) (h p)).length
    have hlen (i : ℕ) : MeasurableSet {p : Ω | len p = i} := by
      have he : {p : Ω | len p = i} = {p : Ω | selectsPrefix T (s p) (h p) i} := by
        ext p
        obtain ⟨j,hj,hrep⟩ := replay_selected_prefix T (s p) (h p)
        have H : len p = j := by
          change (replayUntilStop T (s p) (h p)).length = j
          rw [hrep,List.length_take,min_eq_left hj.1]
        change len p = i ↔ selectsPrefix T (s p) (h p) i
        rw [H]
        exact ⟨fun h => h ▸ hj,fun hi => selected_prefix_unique T _ _ _ _ hj hi⟩
      rw [he]
      exact selectsPrefix_trace_measurable T hT s ω hs hω slots i
    have hrep (p : Ω) : replayUntilStop T (s p) (h p) = (h p).take (len p) := by
      obtain ⟨j,hj,he⟩ := replay_selected_prefix T (s p) (h p)
      have H : len p = j := by
        change (replayUntilStop T (s p) (h p)).length = j
        rw [he,List.length_take,min_eq_left hj.1]
      rwa [H]
    let nextAt (n : ℕ) (p : Ω) := T.next (s p) ((h p).take n)
    let voteAt (n : ℕ) (p : Ω) := T.accept (s p) ((h p).take n)
    let restAt (n : ℕ) (p : Ω) := scanRounds T k (shift p) ((h p).drop n)
    let result (n : ℕ) (p : Ω) : List Bool × Option ι :=
      match nextAt n p with
      | some j => ([],some j)
      | none => (voteAt n p :: (restAt n p).1, (restAt n p).2)
    have hv (p : Ω) : scanRounds T (k+1) (ξ p) (h p) = result (len p) p := by
      change scanRounds T (k+1) (ξ p) (h p) = _
      unfold scanRounds result nextAt voteAt restAt shift
      change (match T.next (s p) (replayUntilStop T (s p) (h p)) with
        | some j => ([],some j)
        | none =>
          let r := scanRounds T k (fun j => ξ p (j+1))
              ((h p).drop (replayUntilStop T (s p) (h p)).length)
          (T.accept (s p) (replayUntilStop T (s p) (h p)) :: r.1,r.2)) = _
      conv_lhs => rw [show (replayUntilStop T (s p) (h p)).length = len p from rfl, hrep p]
    have hn (n : ℕ) (q : Option ι) : MeasurableSet {p | nextAt n p = q} := by
      simpa only [nextAt,h,slottedTrace_take] using (hT Ω s ω hs hω (slots.take n)).1 q
    have hb (n : ℕ) (b : Bool) : MeasurableSet {p | voteAt n p = b} := by
      have H : MeasurableSet {p | voteAt n p = true} := by
        simpa only [voteAt,h,slottedTrace_take] using (hT Ω s ω hs hω (slots.take n)).2
      cases b
      · have he : {p | voteAt n p = false} = {p | voteAt n p = true}ᶜ := by
          ext p
          cases h' : voteAt n p <;> simp [h']
        rw [he]
        exact H.compl
      · exact H
    have ht (n : ℕ) (z : List Bool × Option ι) : MeasurableSet {p | restAt n p = z} := by
      simpa only [restAt,h,slottedTrace_drop] using ih shift hshift (slots.drop n) z
    have hr (n : ℕ) (z : List Bool × Option ι) : MeasurableSet {p | result n p = z} := by
      unfold result
      refine fibre_measurable_bind (nextAt n)
        (fun q p => match q with
          | some j => ([],some j)
          | none => (voteAt n p :: (restAt n p).1, (restAt n p).2)) (hn n) ?_ z
      intro q z'
      cases q with
      | some j =>
        change MeasurableSet {p : Ω | (([],some j) : List Bool × Option ι) = z'}
        exact MeasurableSet.const _
      | none =>
        exact fibre_measurable_bind (voteAt n)
          (fun b p => (b :: (restAt n p).1,(restAt n p).2)) (hb n)
          (fun b z'' => fibre_measurable_comp (restAt n) (fun r => (b::r.1,r.2)) (ht n) z'') z'

    change MeasurableSet {p | scanRounds T (k+1) (ξ p) (h p) = v}
    simp_rw [hv]
    exact fibre_measurable_bind len result hlen hr v

theorem repeatUnpadded_hasBorelTrace {ι : Type} [Countable ι]
    (T : Tester ι) (hT : T.HasBorelTrace) (k : ℕ) :
    (T.repeatUnpadded k).HasBorelTrace := by
  intro Ω _ ξ ω hξ hω slots
  let f (p : Ω) := scanRounds T k (ξ p) (slottedTrace (ω p) slots)
  have hf (v : List Bool × Option ι) : MeasurableSet {p | f p = v} :=
    scanRounds_fibre_measurable T hT k ξ ω hξ hω slots v
  constructor
  · intro q
    exact fibre_measurable_comp f Prod.snd hf q
  · exact fibre_measurable_comp f (fun r => decide (k/2 < (r.1.filter id).length)) hf true

theorem repeatUnpadded_StopMeasurable {ι : Type} [DecidableEq ι] [Countable ι]
    (T : Tester ι) (hT : T.HasBorelTrace) (k : ℕ) :
    let R := T.repeatUnpadded k
    Measurable (fun p : R.Ξ × Tape ι => (R.stopTime p.1 p.2 : ℝ≥0∞)) := by
  intro R
  apply measurable_stopTime_of_fixed_paths R
  intro qs q
  simpa only [fixedHistory_slots,slottedTrace] using
    (repeatUnpadded_hasBorelTrace T hT k (R.Ξ × Tape ι) Prod.fst Prod.snd
      measurable_fst measurable_snd (fixedSlots qs)).1 q

theorem repeatUnpadded_AcceptsMeasurable {ι : Type} [DecidableEq ι] [Countable ι]
    (T : Tester ι) (hT : T.HasBorelTrace) (k : ℕ) :
    let R := T.repeatUnpadded k
    MeasurableSet {p : R.Ξ × Tape ι | R.Accepts p.1 p.2} := by
  intro R
  have H (qs : List (Option ι)) :=
    repeatUnpadded_hasBorelTrace T hT k (R.Ξ × Tape ι) Prod.fst Prod.snd
      measurable_fst measurable_snd (fixedSlots qs)
  have hn : ∀ (qs : List (Option ι)) (q : Option ι),
      MeasurableSet {p : R.Ξ × Tape ι | R.next p.1 (fixedHistory p.2 qs) = q} := by
    intro qs q
    simpa only [fixedHistory_slots,slottedTrace] using (H qs).1 q
  have hp (qs : List (Option ι)) : MeasurableSet {p : R.Ξ × Tape ι |
      R.next p.1 (fixedHistory p.2 qs) = none ∧ R.accept p.1 (fixedHistory p.2 qs) = true} := by
    refine (hn qs none).inter ?_
    change MeasurableSet {p : R.Ξ × Tape ι | R.accept p.1 (fixedHistory p.2 qs) = true}
    simp only [fixedHistory_slots]
    exact (H qs).2
  have hs (n : ℕ) := hist_event_measurable_of_fixed_paths R hn
    (fun ξ _ h => R.next ξ h = none ∧ R.accept ξ h = true) hp n
  have he : {p : R.Ξ × Tape ι | R.Accepts p.1 p.2} =
      ⋃ n : ℕ, {p : R.Ξ × Tape ι |
        R.next p.1 (R.hist p.1 p.2 n) = none ∧ R.accept p.1 (R.hist p.1 p.2 n) = true} := by
    ext p
    simp [Tester.Accepts]
  rw [he]
  exact MeasurableSet.iUnion hs

end MetricMinTest
end

section
open MeasureTheory MetricMinTest.Supplement
open scoped ENNReal BigOperators

namespace MetricMinTest

theorem rejectAtCap_hasBorelTrace {ι : Type} (T : Tester ι) (hT : T.HasBorelTrace) (N : ℕ) :
    (T.rejectAtCap N).HasBorelTrace := by
  intro Ω _ ξ ω hξ hω slots
  have H := hT Ω ξ ω hξ hω slots
  constructor
  · intro j
    change MeasurableSet {p | (if N ≤ (slottedTrace (ω p) slots).length then none
      else T.next (ξ p) (slottedTrace (ω p) slots)) = j}
    simp only [slottedTrace_length]
    by_cases h : N ≤ slots.length
    · simp only [h,if_true]
      exact MeasurableSet.const _
    · simp only [h,if_false]
      exact H.1 j
  · change MeasurableSet {p | (if T.next (ξ p) (slottedTrace (ω p) slots) = none then
      T.accept (ξ p) (slottedTrace (ω p) slots) else false) = true}
    have he : {p | (if T.next (ξ p) (slottedTrace (ω p) slots) = none then
        T.accept (ξ p) (slottedTrace (ω p) slots) else false) = true} =
        {p | T.next (ξ p) (slottedTrace (ω p) slots) = none} ∩
        {p | T.accept (ξ p) (slottedTrace (ω p) slots) = true} := by
      ext p
      by_cases h : T.next (ξ p) (slottedTrace (ω p) slots) = none <;> simp [h]
    rw [he]
    exact (H.1 none).inter H.2

 
def finishedAt {ι : Type} (T : Tester ι) (s : T.Ξ) (n : ℕ) (h : List (ι × ℝ)) : Prop :=
  h.length = n ∧ T.next s h = none ∧
    ∀ j < n, T.next s (h.take j) ≠ none

theorem finishedAt_iff_firstStopIndex {ι : Type} [DecidableEq ι] (T : Tester ι)
    (s : T.Ξ) (ω : Tape ι) (hfin : T.stopTime s ω ≠ ⊤) (n : ℕ) :
    finishedAt T s n (T.hist s ω n) ↔ firstStopIndex T s ω = n := by
  constructor
  · intro h
    apply le_antisymm
    · exact Nat.le_of_not_gt (fun hn => firstStopIndex_before T s ω hfin n hn h.2.1)
    · apply Nat.le_of_not_gt
      intro hn
      have hh := hist_take_eq_hist T s ω n (firstStopIndex T s ω) (by rw [h.1]; exact hn.le)
      exact h.2.2 _ hn (by rw [hh]; exact firstStopIndex_terminal T s ω hfin)
  · intro e
    subst n
    have H := hist_length_before_firstStop T s ω hfin _ le_rfl
    refine ⟨H,firstStopIndex_terminal T s ω hfin,fun j hj => ?_⟩
    rw [hist_take_eq_hist T s ω _ j (by rw [H]; exact hj.le)]
    exact firstStopIndex_before T s ω hfin j hj

theorem finishedAt_fixed_trace_measurable {ι Ω : Type} [MeasurableSpace Ω]
    (T : Tester ι) (hT : T.HasBorelTrace) (s : Ω → T.Ξ) (ω : Ω → Tape ι)
    (hs : Measurable s) (hω : Measurable ω) (slots : List (ι × ℕ)) (n : ℕ) :
    MeasurableSet {p | finishedAt T (s p) n (slottedTrace (ω p) slots)} := by
  have H (j : ℕ) : MeasurableSet {p |
      T.next (s p) ((slottedTrace (ω p) slots).take j) = none} := by
    simpa only [slottedTrace_take] using (hT Ω s ω hs hω (slots.take j)).1 none
  let A : Set Ω := {p | (slottedTrace (ω p) slots).length = n}
  let B : Set Ω := {p | T.next (s p) (slottedTrace (ω p) slots) = none}
  have ha : MeasurableSet A := by
    unfold A
    simp only [slottedTrace_length]
    exact MeasurableSet.const _
  have hb : MeasurableSet B := (hT Ω s ω hs hω slots).1 none
  have he : {p | finishedAt T (s p) n (slottedTrace (ω p) slots)} =
      A ∩ (B ∩ ⋂ j : ℕ, {p | j < n → T.next (s p) ((slottedTrace (ω p) slots).take j) ≠ none}) := by
    ext p
    simp [finishedAt,A,B]
  rw [he]
  refine ha.inter (hb.inter (MeasurableSet.iInter fun j => ?_))
  by_cases hj : j < n
  · simp only [hj,true_implies]
    exact (H j).compl
  · simp [hj]



theorem terminal_gate_measurable {ι : Type} [DecidableEq ι] [Countable ι]
    (T : Tester ι) (hT : T.HasBorelTrace) (n : ℕ) (S : Set (ℕ × Bool))
    (v : Option (ι → ℕ)) :
    MeasurableSet {p : T.Ξ × Tape ι |
      let h := T.hist p.1 p.2 n
      (v.elim True (fun m => consumedVector h = m)) ∧ finishedAt T p.1 n h ∧ (n,T.accept p.1 h) ∈ S} := by
  classical
  have HB (qs : List (Option ι)) :=
    hT (T.Ξ × Tape ι) Prod.fst Prod.snd measurable_fst measurable_snd (fixedSlots qs)
  have hn : ∀ (qs : List (Option ι)) (q : Option ι),
      MeasurableSet {p : T.Ξ × Tape ι | T.next p.1 (fixedHistory p.2 qs) = q} := by
    intro qs q
    simpa only [fixedHistory_slots,slottedTrace] using (HB qs).1 q
  refine hist_event_measurable_of_fixed_paths T hn
    (fun s _ h => (v.elim True (fun m => consumedVector h = m)) ∧ finishedAt T s n h ∧ (n,T.accept s h) ∈ S)
      (fun qs => ?_) n
  have hc (p : T.Ξ × Tape ι) :
      consumedVector (fixedHistory p.2 qs) = consumedVector (fixedHistory (fun _ _ => 0) qs) := by
    funext j
    exact fixedHistory_count_const j p.2 _ qs
  simp_rw [hc]
  refine (MeasurableSet.const _).inter ?_
  have hstop : MeasurableSet {p : T.Ξ × Tape ι |
      finishedAt T p.1 n (fixedHistory p.2 qs)} := by
    simpa only [fixedHistory_slots,slottedTrace] using
      finishedAt_fixed_trace_measurable T hT (Prod.fst : T.Ξ × Tape ι → T.Ξ)
        Prod.snd measurable_fst measurable_snd (fixedSlots qs) n
  refine hstop.inter ?_
  let B : Set (T.Ξ × Tape ι) := {p | T.accept p.1 (fixedHistory p.2 qs) = true}
  have hb : MeasurableSet B := by
    simpa only [B,fixedHistory_slots,slottedTrace] using (HB qs).2
  have he : {p : T.Ξ × Tape ι | (n,T.accept p.1 (fixedHistory p.2 qs)) ∈ S} =
      (B ∩ {p | (n,true) ∈ S}) ∪ (Bᶜ ∩ {p | (n,false) ∈ S}) := by
    ext p
    cases hv : T.accept p.1 (fixedHistory p.2 qs) <;> simp [B,hv]
  change MeasurableSet {p : T.Ξ × Tape ι | (n,T.accept p.1 (fixedHistory p.2 qs)) ∈ S}
  rw [he]
  exact (hb.inter (MeasurableSet.const _)).union (hb.compl.inter (MeasurableSet.const _))

noncomputable def roundOutput {ι : Type} [DecidableEq ι] (T : Tester ι) (s : T.Ξ) (ω : Tape ι) :
    ℕ × Bool :=
  let n := firstStopIndex T s ω
  (n, T.accept s (T.hist s ω n))

noncomputable def roundUnread {ι : Type} [DecidableEq ι] (T : Tester ι) (s : T.Ξ) (ω : Tape ι) :
    Tape ι :=
  afterVector (consumedVector (T.hist s ω (firstStopIndex T s ω))) ω

theorem roundOutput_measurable {ι : Type} [DecidableEq ι] [Countable ι]
    (T : Tester ι) (hT : T.HasBorelTrace) (hfin : ∀ s ω, T.stopTime s ω ≠ ⊤) :
    Measurable (fun p : T.Ξ × Tape ι => roundOutput T p.1 p.2) := by
  intro S hS
  have he : (fun p : T.Ξ × Tape ι => roundOutput T p.1 p.2) ⁻¹' S =
      ⋃ n : ℕ, {p : T.Ξ × Tape ι |
        finishedAt T p.1 n (T.hist p.1 p.2 n) ∧ (n,T.accept p.1 (T.hist p.1 p.2 n)) ∈ S} := by
    ext p
    simp only [Set.mem_preimage,Set.mem_iUnion,Set.mem_ofPred_eq,
      finishedAt_iff_firstStopIndex T p.1 p.2 (hfin _ _)]
    constructor
    · intro h; exact ⟨_,rfl,h⟩
    · rintro ⟨n,rfl,h⟩; exact h
  rw [he]
  exact MeasurableSet.iUnion (fun n => by
    simpa only [Option.elim_none,true_and] using
      terminal_gate_measurable T hT n S none)

theorem roundUnread_measurable {ι : Type} [DecidableEq ι] [Fintype ι]
    (T : Tester ι) (hT : T.HasBorelTrace) (hfin : ∀ s ω, T.stopTime s ω ≠ ⊤) :
    Measurable (fun p : T.Ξ × Tape ι => roundUnread T p.1 p.2) := by
  intro A hA
  have he : (fun p : T.Ξ × Tape ι => roundUnread T p.1 p.2) ⁻¹' A =
      ⋃ n : ℕ, ⋃ m : ι → ℕ, {p : T.Ξ × Tape ι |
        consumedVector (T.hist p.1 p.2 n) = m ∧ finishedAt T p.1 n (T.hist p.1 p.2 n)}
          ∩ {p | afterVector m p.2 ∈ A} := by
    ext p
    simp only [Set.mem_preimage,Set.mem_iUnion,Set.mem_inter_iff,Set.mem_ofPred_eq,
      finishedAt_iff_firstStopIndex T p.1 p.2 (hfin _ _)]
    constructor
    · intro h; exact ⟨_,_,⟨rfl,rfl⟩,h⟩
    · rintro ⟨n,m,⟨h,rfl⟩,hs⟩
      change afterVector (consumedVector (T.hist p.1 p.2 (firstStopIndex T p.1 p.2))) p.2 ∈ A
      rwa [h]
  rw [he]
  exact MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun m => by
    refine (?_ : MeasurableSet {_p : T.Ξ × Tape ι | _}).inter
      ((afterVector_measurable m).comp measurable_snd hA)
    simpa only [Option.elim_some, Set.mem_univ, and_true] using
      terminal_gate_measurable T hT n Set.univ (some m)

end MetricMinTest
end

section
open MeasureTheory ProbabilityTheory Set Function MetricMinTest.Supplement
open scoped ENNReal BigOperators

namespace MetricMinTest

theorem roundOutput_vote_iff_accepts {ι : Type} [DecidableEq ι] (T : Tester ι)
    (s : T.Ξ) (ω : Tape ι) (hfin : T.stopTime s ω ≠ ⊤) :
    (roundOutput T s ω).2 = true ↔ T.Accepts s ω := by
  let n := firstStopIndex T s ω
  have ht := firstStopIndex_terminal T s ω hfin
  constructor
  · intro hn
    exact ⟨n,ht,hn⟩
  · rintro ⟨j,hj,hvote⟩
    have hge : n ≤ j := Nat.le_of_not_gt (fun hl => firstStopIndex_before T s ω hfin j hl hj)
    change T.accept s (T.hist s ω n) = true
    rw [← hist_const_after_terminal T s ω n j hge ht]
    exact hvote



theorem round_fixedSeed_law {ι : Type} [DecidableEq ι] [Fintype ι]
    (T : Tester ι) (hT : T.HasBorelTrace) (hfin : ∀ s ω, T.stopTime s ω ≠ ⊤)
    (P : Instance ι) (s : T.Ξ) :
    let μ := streamLaw P
    μ.map (fun ω => (roundOutput T s ω,roundUnread T s ω)) =
      (μ.map (roundOutput T s)).prod μ := by
  classical
  intro μ
  have hm : Measurable (fun ω : Tape ι => (s,ω)) := measurable_const.prodMk measurable_id
  have hmO : Measurable (roundOutput T s) := (roundOutput_measurable T hT hfin).comp hm
  have hmR : Measurable (roundUnread T s) := (roundUnread_measurable T hT hfin).comp hm
  haveI : IsFiniteMeasure (μ.map (roundOutput T s)) := by
    infer_instance
  symm
  apply Measure.prod_eq
  intro S E hS hE
  rw [Measure.map_apply (hmO.prodMk hmR) (hS.prod hE), Measure.map_apply hmO hS]
  let Q (n : ℕ) (h : List (ι × ℝ)) := finishedAt T s n h ∧ (n,T.accept s h) ∈ S
  have hQ (n : ℕ) : MeasurableSet {ω : Tape ι | Q n (T.hist s ω n)} := by
    have H : MeasurableSet {p : T.Ξ × Tape ι | finishedAt T p.1 n (T.hist p.1 p.2 n) ∧ (n,T.accept p.1 (T.hist p.1 p.2 n)) ∈ S} := by
      simpa only [Option.elim_none,true_and] using terminal_gate_measurable T hT n S none
    exact hm H
  have hG (n : ℕ) (m : ι → ℕ) :
      MeasurableSet {ω : Tape ι | consumedVector (T.hist s ω n) = m ∧ Q n (T.hist s ω n)} := by
    have H : MeasurableSet {p : T.Ξ × Tape ι |
        consumedVector (T.hist p.1 p.2 n) = m ∧ finishedAt T p.1 n (T.hist p.1 p.2 n) ∧ (n,T.accept p.1 (T.hist p.1 p.2 n)) ∈ S} := by
      simpa only [Option.elim_some] using terminal_gate_measurable T hT n S (some m)
    exact hm H
  have hd : Pairwise (Disjoint on (fun n : ℕ => {ω : Tape ι | Q n (T.hist s ω n)})) := by
    intro n j hj
    exact Set.disjoint_left.mpr fun ω hn h' =>
      hj (((finishedAt_iff_firstStopIndex T s ω (hfin s ω) n).1 hn.1).symm.trans
        ((finishedAt_iff_firstStopIndex T s ω (hfin s ω) j).1 h'.1))
  have h1 : (fun ω => (roundOutput T s ω,roundUnread T s ω)) ⁻¹' (S ×ˢ E) =
      {ω | ∃ n, Q n (T.hist s ω n) ∧ afterVector (consumedVector (T.hist s ω n)) ω ∈ E} := by
    ext ω
    have H (n : ℕ) := finishedAt_iff_firstStopIndex T s ω (hfin s ω) n
    change (roundOutput T s ω ∈ S ∧ roundUnread T s ω ∈ E) ↔ _
    simp only [Set.mem_ofPred_eq,Q,H]
    constructor
    · rintro ⟨hO,hR⟩; exact ⟨_,⟨rfl,hO⟩,hR⟩
    · rintro ⟨n,⟨rfl,hO⟩,hR⟩; exact ⟨hO,hR⟩
  have h2 : (roundOutput T s) ⁻¹' S = {ω | ∃ n, Q n (T.hist s ω n)} := by
    ext ω
    have H (n : ℕ) := finishedAt_iff_firstStopIndex T s ω (hfin s ω) n
    simp only [Set.mem_preimage,Set.mem_ofPred_eq,Q,H]
    constructor
    · intro h; exact ⟨_,rfl,h⟩
    · rintro ⟨n,rfl,h⟩; exact h
  rw [h1,h2]
  exact adaptive_stopped_suffix_event_factor T s P Q E hE hQ hG hd

theorem lintegral_fixedSeed_split {ι : Type} [DecidableEq ι] [Fintype ι]
    (T : Tester ι) (hT : T.HasBorelTrace) (hfin : ∀ s ω, T.stopTime s ω ≠ ⊤)
    (P : Instance ι) (s : T.Ξ) (f : ℕ × Bool → ℝ≥0∞) (g : Tape ι → ℝ≥0∞)
    (hf : Measurable f) (hg : Measurable g) :
    let μ := streamLaw P
    ∫⁻ ω, f (roundOutput T s ω) * g (roundUnread T s ω) ∂μ =
      (∫⁻ ω, f (roundOutput T s ω) ∂μ) * (∫⁻ ω, g ω ∂μ) := by
  intro μ
  have hm : Measurable (fun ω : Tape ι => (s,ω)) := measurable_const.prodMk measurable_id
  have hmO : Measurable (roundOutput T s) := (roundOutput_measurable T hT hfin).comp hm
  have hmR : Measurable (roundUnread T s) := (roundUnread_measurable T hT hfin).comp hm
  have hfg : Measurable (fun p : (ℕ × Bool) × Tape ι => f p.1 * g p.2) :=
    (hf.comp measurable_fst).mul (hg.comp measurable_snd)
  calc
    _ = ∫⁻ p, f p.1 * g p.2 ∂(μ.map (fun ω => (roundOutput T s ω,roundUnread T s ω))) :=
      (lintegral_map hfg (hmO.prodMk hmR)).symm
    _ = ∫⁻ p, f p.1 * g p.2 ∂((μ.map (roundOutput T s)).prod μ) := by
      rw [round_fixedSeed_law T hT hfin P s]
    _ = (∫⁻ o, f o ∂(μ.map (roundOutput T s))) * ∫⁻ ω, g ω ∂μ :=
      lintegral_prod_mul hf.aemeasurable hg.aemeasurable
    _ = _ := by rw [lintegral_map hf hmO]

theorem lintegral_fixedSeed_unread {ι : Type} [DecidableEq ι] [Fintype ι]
    (T : Tester ι) (hT : T.HasBorelTrace) (hfin : ∀ s ω, T.stopTime s ω ≠ ⊤)
    (P : Instance ι) (s : T.Ξ) (g : Tape ι → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ ω, g (roundUnread T s ω) ∂(streamLaw P) = ∫⁻ ω, g ω ∂(streamLaw P) := by
  simpa using lintegral_fixedSeed_split T hT hfin P s (fun _ => 1) g measurable_const hg

end MetricMinTest
end

section
open MeasureTheory ProbabilityTheory Set Function MetricMinTest.Supplement
open scoped ENNReal BigOperators

namespace MetricMinTest

theorem abstractRounds_length_measurable {ι Ω : Type} [DecidableEq ι] [Fintype ι] [MeasurableSpace Ω]
    (T : Tester ι) (hT : T.HasBorelTrace) (hfin : ∀ s ω, T.stopTime s ω ≠ ⊤)
    (k : ℕ) (ξ : Ω → ℕ → T.Ξ) (ω : Ω → Tape ι)
    (hξ : Measurable ξ) (hω : Measurable ω) :
    Measurable (fun p => ((abstractRounds T k (ξ p) (ω p)).1.length : ℝ≥0∞)) := by
  induction k generalizing ξ ω with
  | zero =>
    simp only [abstractRounds,List.length_nil,Nat.cast_zero]
    exact measurable_const
  | succ k ih =>
    let pair (p : Ω) : T.Ξ × Tape ι := (ξ p 0,ω p)
    have hpair : Measurable pair := hξ.eval.prodMk hω
    let shift (p : Ω) (j : ℕ) := ξ p (j+1)
    have hshift : Measurable shift := measurable_pi_lambda _ (fun j => hξ.eval)
    let w (p : Ω) := roundUnread T (ξ p 0) (ω p)
    have hw : Measurable w := (roundUnread_measurable T hT hfin).comp hpair
    have hc : Measurable (fun p => (firstStopIndex T (ξ p 0) (ω p) : ℝ≥0∞)) :=
      (Measurable.of_discrete (f := fun n : ℕ => (n : ℝ≥0∞))).comp
        ((roundOutput_measurable T hT hfin).comp hpair).fst
    have hr := ih shift w hshift hw
    have he (p : Ω) : (abstractRounds T (k+1) (ξ p) (ω p)).1.length =
        firstStopIndex T (ξ p 0) (ω p) + (abstractRounds T k (shift p) (w p)).1.length := by
      simp only [abstractRounds,List.length_append]
      rw [hist_length_before_firstStop T _ _ (hfin _ _) _ le_rfl]
      rfl
    simp_rw [he,Nat.cast_add]
    exact hc.add hr

theorem abstractRounds_product_measurable {ι Ω : Type} [DecidableEq ι] [Fintype ι] [MeasurableSpace Ω]
    (T : Tester ι) (hT : T.HasBorelTrace) (hfin : ∀ s ω, T.stopTime s ω ≠ ⊤)
    (g : Bool → ℝ≥0∞) (k : ℕ) (ξ : Ω → ℕ → T.Ξ) (ω : Ω → Tape ι)
    (hξ : Measurable ξ) (hω : Measurable ω) :
    Measurable (fun p => ((abstractRounds T k (ξ p) (ω p)).2.map g).prod) := by
  induction k generalizing ξ ω with
  | zero =>
    change Measurable (fun _ : Ω => (1 : ℝ≥0∞))
    exact measurable_const
  | succ k ih =>
    let pair (p : Ω) : T.Ξ × Tape ι := (ξ p 0,ω p)
    have hpair : Measurable pair := hξ.eval.prodMk hω
    let shift (p : Ω) (j : ℕ) := ξ p (j+1)
    have hshift : Measurable shift := measurable_pi_lambda _ (fun j => hξ.eval)
    let w (p : Ω) := roundUnread T (ξ p 0) (ω p)
    have hw : Measurable w := (roundUnread_measurable T hT hfin).comp hpair
    have hg : Measurable (fun p => g (roundOutput T (ξ p 0) (ω p)).2) :=
      (Measurable.of_discrete (f := g)).comp ((roundOutput_measurable T hT hfin).comp hpair).snd
    have hr := ih shift w hshift hw
    exact hg.mul hr

theorem lintegral_fixedSeeds_length {ι : Type} [DecidableEq ι] [Fintype ι]
    (T : Tester ι) (hT : T.HasBorelTrace) (hfin : ∀ s ω, T.stopTime s ω ≠ ⊤)
    (P : Instance ι) (k : ℕ) (ξ : ℕ → T.Ξ) :
    let μ := streamLaw P
    ∫⁻ ω, ((abstractRounds T k ξ ω).1.length : ℝ≥0∞) ∂μ =
      ∑ j ∈ Finset.range k, ∫⁻ ω, (T.stopTime (ξ j) ω : ℝ≥0∞) ∂μ := by
  intro μ
  induction k generalizing ξ with
  | zero => simp [abstractRounds]
  | succ k ih =>
    let s := ξ 0
    let shift (j : ℕ) := ξ (j+1)
    let g (ω : Tape ι) := ((abstractRounds T k shift ω).1.length : ℝ≥0∞)
    let f (ω : Tape ι) := (firstStopIndex T s ω : ℝ≥0∞)
    have hg : Measurable g :=
      abstractRounds_length_measurable T hT hfin k (fun _ => shift) id measurable_const measurable_id
    have hf : Measurable f :=
      (Measurable.of_discrete (f:=fun n : ℕ => (n : ℝ≥0∞))).comp
        (((roundOutput_measurable T hT hfin).comp (measurable_const.prodMk measurable_id)).fst)
    have he (ω : Tape ι) : ((abstractRounds T (k+1) ξ ω).1.length : ℝ≥0∞) =
        f ω + g (roundUnread T s ω) := by
      simp only [abstractRounds,List.length_append,Nat.cast_add]
      rw [hist_length_before_firstStop T _ _ (hfin _ _) _ le_rfl]
      rfl
    simp_rw [he]
    rw [lintegral_add_left hf,lintegral_fixedSeed_unread T hT hfin P s g hg]
    rw [show (∫⁻ ω,f ω ∂μ) = ∫⁻ ω, (T.stopTime s ω : ℝ≥0∞) ∂μ by
      simp only [f, stopTime_eq_firstStopIndex T s _ (hfin _ _),ENat.toENNReal_coe]]
    rw [show (∫⁻ ω,g ω ∂μ) = ∑ j ∈ Finset.range k,
        ∫⁻ ω, (T.stopTime (shift j) ω : ℝ≥0∞) ∂μ from ih shift]
    rw [Finset.sum_range_succ']
    exact add_comm _ _

theorem lintegral_fixedSeeds_product {ι : Type} [DecidableEq ι] [Fintype ι]
    (T : Tester ι) (hT : T.HasBorelTrace) (hfin : ∀ s ω, T.stopTime s ω ≠ ⊤)
    (P : Instance ι) (f : Bool → ℝ≥0∞) (k : ℕ) (ξ : ℕ → T.Ξ) :
    let μ := streamLaw P
    ∫⁻ ω, ((abstractRounds T k ξ ω).2.map f).prod ∂μ =
      ∏ j ∈ Finset.range k, ∫⁻ ω, f (roundOutput T (ξ j) ω).2 ∂μ := by
  intro μ
  induction k generalizing ξ with
  | zero => simp [abstractRounds]
  | succ k ih =>
    let s := ξ 0
    let shift (j : ℕ) := ξ (j+1)
    let g (ω : Tape ι) := ((abstractRounds T k shift ω).2.map f).prod
    have hg : Measurable g :=
      abstractRounds_product_measurable T hT hfin f k (fun _ => shift) id measurable_const measurable_id
    have hf : Measurable (fun p : ℕ × Bool => f p.2) :=
      (Measurable.of_discrete (f:=f)).comp measurable_snd
    have he (ω : Tape ι) : ((abstractRounds T (k+1) ξ ω).2.map f).prod =
        f (roundOutput T s ω).2 * g (roundUnread T s ω) := rfl
    simp_rw [he]
    rw [lintegral_fixedSeed_split T hT hfin P s (fun p => f p.2) g hf hg]
    rw [show (∫⁻ ω,g ω ∂μ) = ∏ j ∈ Finset.range k,
      ∫⁻ ω, f (roundOutput T (shift j) ω).2 ∂μ from ih shift]
    rw [Finset.prod_range_succ']
    exact mul_comm _ _

end MetricMinTest
end

section
open MeasureTheory ProbabilityTheory Set Function MetricMinTest.Supplement
open scoped ENNReal BigOperators

namespace MetricMinTest

theorem repeatUnpadded_length_expectation {ι : Type} [DecidableEq ι] [Fintype ι]
    (T : Tester ι) (hT : T.HasBorelTrace) (hfin : ∀ s ω, T.stopTime s ω ≠ ⊤)
    (hν : IsProbabilityMeasure T.μξ) (P : Instance ι) (k : ℕ) :
    let R := T.repeatUnpadded k
    (∫⁻ p, (R.stopTime p.1 p.2 : ℝ≥0∞) ∂(R.μξ.prod (streamLaw P))) =
      (k : ℝ≥0∞) * ∫⁻ p, (T.stopTime p.1 p.2 : ℝ≥0∞) ∂(T.μξ.prod (streamLaw P)) := by
  classical
  intro R
  letI : IsProbabilityMeasure T.μξ := hν
  let μ := streamLaw P
  let τ := Measure.infinitePi (fun _ : ℕ => T.μξ)
  let f (s : T.Ξ) (ω : Tape ι) := (T.stopTime s ω : ℝ≥0∞)
  let m (s : T.Ξ) := ∫⁻ ω, f s ω ∂μ
  have hf : Measurable (fun p : T.Ξ × Tape ι => f p.1 p.2) := by
    have H := (Measurable.of_discrete (f:=fun n : ℕ => (n : ℝ≥0∞))).comp
      (roundOutput_measurable T hT hfin).fst
    simpa only [f, Function.comp_def, roundOutput, stopTime_eq_firstStopIndex T _ _ (hfin _ _),ENat.toENNReal_coe] using H
  have hm : Measurable m := hf.lintegral_prod_right'
  rw [lintegral_prod _ (repeatUnpadded_StopMeasurable T hT k).aemeasurable]
  change (∫⁻ ξ, ∫⁻ ω, (R.stopTime ξ ω : ℝ≥0∞) ∂μ ∂τ) = _
  have he (ξ : ℕ → T.Ξ) (ω : Tape ι) : (R.stopTime ξ ω : ℝ≥0∞) =
      ((abstractRounds T k ξ ω).1.length : ℝ≥0∞) := by
    have h := (repeatUnpadded_physical T hfin k ξ ω).2.1
    change R.stopTime ξ ω = _ at h
    rw [h,ENat.toENNReal_coe]
  rw [show (∫⁻ ξ, ∫⁻ ω, (R.stopTime ξ ω : ℝ≥0∞) ∂μ ∂τ) =
      (∫⁻ ξ, ∑ j ∈ Finset.range k,m (ξ j) ∂τ) by
    apply lintegral_congr
    intro ξ
    exact (lintegral_congr (he ξ)).trans (lintegral_fixedSeeds_length T hT hfin P k ξ)]
  change (∫⁻ ξ, ∑ j ∈ Finset.range k, m (ξ j) ∂τ) = _
  rw [lintegral_finsetSum (μ:=τ) (f:=fun (j : ℕ) (ξ : ℕ → T.Ξ) => m (ξ j)) (Finset.range k)
    (fun j _ => hm.comp (measurable_pi_apply j))]
  have h (j : ℕ) : (∫⁻ ξ, m (ξ j) ∂τ) = ∫⁻ s, m s ∂T.μξ := by
    rw [← lintegral_map hm (measurable_pi_apply j),Measure.infinitePi_map_eval]
  simp_rw [h]
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,lintegral_prod _ hf.aemeasurable]
  all_goals rfl

theorem repeatUnpadded_product_expectation {ι : Type} [DecidableEq ι] [Fintype ι]
    (T : Tester ι) (hT : T.HasBorelTrace) (hfin : ∀ s ω, T.stopTime s ω ≠ ⊤)
    (hν : IsProbabilityMeasure T.μξ) (P : Instance ι) (g : Bool → ℝ≥0∞) (k : ℕ) :
    let R := T.repeatUnpadded k
    (∫⁻ p, ((abstractRounds T k p.1 p.2).2.map g).prod ∂(R.μξ.prod (streamLaw P))) =
      (∫⁻ p, g (roundOutput T p.1 p.2).2 ∂(T.μξ.prod (streamLaw P))) ^ k := by
  classical
  intro R
  letI : IsProbabilityMeasure T.μξ := hν
  let μ := streamLaw P
  let τ := Measure.infinitePi (fun _ : ℕ => T.μξ)
  let f (s : T.Ξ) (ω : Tape ι) := g (roundOutput T s ω).2
  let m (s : T.Ξ) := ∫⁻ ω, f s ω ∂μ
  have hf : Measurable (fun p : T.Ξ × Tape ι => f p.1 p.2) :=
    (Measurable.of_discrete (f:=g)).comp (roundOutput_measurable T hT hfin).snd
  have hm : Measurable m := hf.lintegral_prod_right'
  let X (j : ℕ) (ξ : ℕ → T.Ξ) := m (ξ j)
  have hind : iIndepFun X τ :=
    iIndepFun_infinitePi (P:=fun _ : ℕ => T.μξ) (X:=fun _ s => m s) (fun _ => hm)
  have hM : Measurable (fun p : R.Ξ × Tape ι => ((abstractRounds T k p.1 p.2).2.map g).prod) :=
    abstractRounds_product_measurable T hT hfin g k Prod.fst Prod.snd measurable_fst measurable_snd
  rw [lintegral_prod _ hM.aemeasurable]
  change (∫⁻ ξ, ∫⁻ ω, ((abstractRounds T k ξ ω).2.map g).prod ∂μ ∂τ) = _
  rw [show (∫⁻ ξ, ∫⁻ ω, ((abstractRounds T k ξ ω).2.map g).prod ∂μ ∂τ) =
      (∫⁻ ξ, ∏ j ∈ Finset.range k,X j ξ ∂τ) by
    exact lintegral_congr (lintegral_fixedSeeds_product T hT hfin P g k)]
  change (∫⁻ ξ, ∏ j ∈ Finset.range k, X j ξ ∂τ) = _
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun _ X hind (fun j => hm.comp (measurable_pi_apply j))]
  have h (j : ℕ) : (∫⁻ ξ, X j ξ ∂τ) = ∫⁻ s, m s ∂T.μξ := by
    change (∫⁻ ξ, m (ξ j) ∂τ) = _
    rw [← lintegral_map hm (measurable_pi_apply j),Measure.infinitePi_map_eval]
  simp_rw [h]
  rw [Finset.prod_const,Finset.card_range,lintegral_prod _ hf.aemeasurable]
  all_goals rfl

end MetricMinTest
end

section
open MeasureTheory ProbabilityTheory Set Function MetricMinTest.Supplement
open scoped ENNReal BigOperators

namespace MetricMinTest



theorem list_tilt_one_le (L : List Bool) (bad : Bool) (r : ℝ) (hr : 1 ≤ r)
    (hbad : L.length ≤ 2*(L.filter (fun b => decide (b = bad))).length) :
    1 ≤ (L.map (fun b => ENNReal.ofReal (if b = bad then r else r⁻¹))).prod := by
  let f (b : Bool) := decide (b = bad)
  have he (K : List Bool) : (K.map (fun b => ENNReal.ofReal (if b = bad then r else r⁻¹))).prod =
      (ENNReal.ofReal r) ^ (K.filter f).length *
        (ENNReal.ofReal r⁻¹) ^ (K.filter (fun b => !(f b))).length := by
    induction K with
    | nil => simp
    | cons b K ih =>
      by_cases h : b = bad <;>
        simp [List.filter, f, h, ih, pow_succ, mul_assoc,mul_left_comm,mul_comm]
  rw [he]
  have hcard := List.length_eq_length_filter_add (l:=L) f
  change L.length ≤ 2*(L.filter f).length at hbad
  have hc : (L.filter (fun b => !(f b))).length ≤ (L.filter f).length := by omega
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  rw [← ENNReal.ofReal_pow hr0.le, ← ENNReal.ofReal_pow (inv_nonneg.mpr hr0.le),
    ← ENNReal.ofReal_mul (pow_nonneg hr0.le _), ← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hr0 _)]
  simpa only [one_mul] using pow_le_pow_right₀ hr hc

theorem unpadded_bad_majority_bound {ι : Type} [DecidableEq ι] [Fintype ι]
    (T : Tester ι) (hT : T.HasBorelTrace) (hfin : ∀ s ω, T.stopTime s ω ≠ ⊤)
    (hν : IsProbabilityMeasure T.μξ) (P : Instance ι) (k : ℕ)
    (bad : Bool) (ε r c : ℝ) (hε : 0 ≤ ε) (hr : 1 ≤ r)
    (hbase : (T.μξ.prod (streamLaw P)) {p | (roundOutput T p.1 p.2).2 = bad} ≤ ENNReal.ofReal ε)
    (hc : ∀ q : ℝ, q ≤ ε → (1-q)/r + q*r ≤ c) :
    let R := T.repeatUnpadded k
    (R.μξ.prod (streamLaw P))
      {p | k ≤ 2 * (((abstractRounds T k p.1 p.2).2.filter (fun b => decide (b = bad))).length)}
        ≤ (ENNReal.ofReal c)^k := by
  classical
  intro R
  letI : IsProbabilityMeasure T.μξ := hν
  let μ := T.μξ.prod (streamLaw P)
  let A : Set (T.Ξ × Tape ι) := {p | (roundOutput T p.1 p.2).2 = bad}
  let g (b : Bool) := ENNReal.ofReal (if b = bad then r else r⁻¹)
  have hA : MeasurableSet A := (roundOutput_measurable T hT hfin).snd (measurableSet_singleton _)
  have hq : (μ A).toReal ≤ ε := by
    have H := ENNReal.toReal_mono (by simp : ENNReal.ofReal ε ≠ ⊤) hbase
    rwa [ENNReal.toReal_ofReal hε] at H
  have hg : (∫⁻ p, g (roundOutput T p.1 p.2).2 ∂μ) ≤ ENNReal.ofReal c := by
    have he := lintegral_indicator_tilt μ A hA r (zero_le_one.trans hr)
    refine (Eq.trans ?_ he).le.trans (ENNReal.ofReal_le_ofReal (hc _ hq))
    apply lintegral_congr
    intro p
    have hmem : p ∈ A ↔ (roundOutput T p.1 p.2).2 = bad := Iff.rfl
    by_cases h : p ∈ A
    · rw [if_pos h]; simp [g,hmem.mp h]
    · rw [if_neg h]; simp [g,mt hmem.mpr h]
  have hm : Measurable (fun p : R.Ξ × Tape ι => ((abstractRounds T k p.1 p.2).2.map g).prod) :=
    abstractRounds_product_measurable T hT hfin g k Prod.fst Prod.snd measurable_fst measurable_snd
  calc
    _ ≤ ∫⁻ p, ((abstractRounds T k p.1 p.2).2.map g).prod ∂(R.μξ.prod (streamLaw P)) := by
      apply meas_le_lintegral₀ hm.aemeasurable
      intro p hp
      have hh := abstractRounds_votes_length T k p.1 p.2
      exact list_tilt_one_le (abstractRounds T k p.1 p.2).2 bad r hr (hh.symm ▸ hp)
    _ = (∫⁻ p, g (roundOutput T p.1 p.2).2 ∂μ)^k :=
      repeatUnpadded_product_expectation T hT hfin hν P g k
    _ ≤ _ := pow_le_pow_left' hg _

 
theorem repeatUnpadded_valid_of_tilt {ι : Type} [DecidableEq ι] [Fintype ι]
    (T : Tester ι) (hT : T.HasBorelTrace) (hfin : ∀ s ω, T.stopTime s ω ≠ ⊤)
    (d : ι → ι → ℝ) (γ ε δ r c : ℝ) (k : ℕ) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hδ : 0 ≤ δ)
    (hr : 1 ≤ r) (hc : ∀ q : ℝ, q ≤ ε → (1-q)/r + q*r ≤ c)
    (hpow : (ENNReal.ofReal c)^k ≤ ENNReal.ofReal δ) (hv : T.IsValid d γ ε) :
    (T.repeatUnpadded k).IsValid d γ δ := by
  classical
  let R := T.repeatUnpadded k
  obtain ⟨hν,hA,hτ,hval⟩ := hv
  letI : IsProbabilityMeasure T.μξ := hν
  have hR : IsProbabilityMeasure R.μξ := by
    change IsProbabilityMeasure (Measure.infinitePi (fun _ : ℕ => T.μξ))
    infer_instance
  letI : IsProbabilityMeasure R.μξ := hR
  have hRA := repeatUnpadded_AcceptsMeasurable T hT k
  refine ⟨hR,hRA,repeatUnpadded_StopMeasurable T hT k,fun P hP => ⟨?_,?_,?_⟩⟩
  · have he : {p : R.Ξ × Tape ι | R.stopTime p.1 p.2 = ⊤} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.2
      intro p hp
      have hh := (repeatUnpadded_physical T hfin k p.1 p.2).2.1
      change R.stopTime p.1 p.2 = _ at hh
      change R.stopTime p.1 p.2 = ⊤ at hp
      rw [hh] at hp
      exact ENat.natCast_ne_top _ hp
    change (R.μξ.prod (streamLaw P)) _ = 0
    rw [he,measure_empty]
  · intro hn
    have hb : (T.μξ.prod (streamLaw P)) {p | (roundOutput T p.1 p.2).2 = true} ≤ ENNReal.ofReal ε := by
      simp_rw [roundOutput_vote_iff_accepts T _ _ (hfin _ _)]
      exact (hval P hP).2.1 hn
    have hh := unpadded_bad_majority_bound T hT hfin hν P k true ε r c hε hr hb hc
    let B : Set (R.Ξ × Tape ι) :=
      {p | k ≤ 2 * (((abstractRounds T k p.1 p.2).2.filter (fun b => decide (b = true))).length)}
    refine (measure_mono (μ:=R.μξ.prod (streamLaw P)) (t:=B) ?_).trans (hh.trans hpow)
    intro p hp
    have h := (repeatUnpadded_physical T hfin k p.1 p.2).2.2.mp hp
    have he : (fun b : Bool => decide (b = true)) = id := by funext b; cases b <;> rfl
    simp only [B,Set.mem_ofPred_eq,he]
    omega
  · intro hp
    let μ := T.μξ.prod (streamLaw P)
    let A : Set (T.Ξ × Tape ι) := {p | T.Accepts p.1 p.2}
    let A' : Set (R.Ξ × Tape ι) := {p | R.Accepts p.1 p.2}
    let μ' := R.μξ.prod (streamLaw P)
    have hpos : ENNReal.ofReal (1-ε) ≤ μ A := (hval P hP).2.2 hp
    have hb : μ {p | (roundOutput T p.1 p.2).2 = false} ≤ ENNReal.ofReal ε := by
      have he : {p : T.Ξ × Tape ι | (roundOutput T p.1 p.2).2 = false} = Aᶜ := by
        ext p
        change (roundOutput T p.1 p.2).2 = false ↔ ¬ T.Accepts p.1 p.2
        rw [← roundOutput_vote_iff_accepts T p.1 p.2 (hfin _ _)]
        cases (roundOutput T p.1 p.2).2 <;> simp
      rw [he,measure_compl hA (measure_ne_top μ _),measure_univ]
      have h := tsub_le_tsub_left hpos (1 : ℝ≥0∞)
      refine h.trans ?_
      rw [ENNReal.ofReal_sub 1 hε,ENNReal.ofReal_one,
        ENNReal.sub_sub_cancel (by simp) (by simpa using ENNReal.ofReal_le_ofReal hε1)]
    have hh := unpadded_bad_majority_bound T hT hfin hν P k false ε r c hε hr hb hc
    let B : Set (R.Ξ × Tape ι) :=
      {p | k ≤ 2 * (((abstractRounds T k p.1 p.2).2.filter (fun b => decide (b = false))).length)}
    have hcA : μ' A'ᶜ ≤ ENNReal.ofReal δ := by
      refine (measure_mono (μ:=μ') (t:=B) ?_).trans (hh.trans hpow)
      intro p hn
      let L := (abstractRounds T k p.1 p.2).2
      have hv : ¬ (k/2 < (L.filter id).length) :=
        fun h => hn ((repeatUnpadded_physical T hfin k p.1 p.2).2.2.mpr h)
      have he : (fun b : Bool => decide (b = false)) = fun b => !b := by funext b; cases b <;> rfl
      have H : L.length = k := abstractRounds_votes_length T k p.1 p.2
      have hf := List.length_eq_length_filter_add (l:=L) id
      change k ≤ 2*(L.filter (fun b => decide (b = false))).length
      rw [he]
      simp only [id_eq] at hf
      omega
    have hcmp : μ' A' = 1 - μ' A'ᶜ := by
      calc
        _ = μ' (A'ᶜ)ᶜ := by rw [compl_compl]
        _ = _ := by rw [measure_compl (show MeasurableSet A'ᶜ from hRA.compl) (measure_ne_top μ' _), measure_univ]
    change ENNReal.ofReal (1-δ) ≤ μ' A'
    rw [hcmp,ENNReal.ofReal_sub 1 hδ,ENNReal.ofReal_one]
    exact tsub_le_tsub_left hcA _

end MetricMinTest
end

open MeasureTheory MetricMinTest MetricMinTest.Supplement
open scoped ENNReal BigOperators

namespace MetricMinTest.Supplement

theorem d3_mean_of_repetition {ι : Type} [DecidableEq ι] [Fintype ι]
    (T : Tester ι) (hT : T.HasBorelTrace) (hfin : ∀ s ω, T.stopTime s ω ≠ ⊤)
    (hν : IsProbabilityMeasure T.μξ) (d : ι → ι → ℝ) (γ C K : ℝ) (k : ℕ)
    (hm : ∀ P : Instance ι, IsPositive d γ P →
      ∫⁻ p, (T.stopTime p.1 p.2 : ℝ≥0∞) ∂(T.μξ.prod (streamLaw P)) ≤ ENNReal.ofReal C)
    (hk : C*(k:ℝ) ≤ K) :
    let R := T.repeatUnpadded k
    (⨆ (P : Instance ι) (_ : IsPositive d γ P),
      ∫⁻ p, (R.stopTime p.1 p.2 : ℝ≥0∞) ∂(R.μξ.prod (streamLaw P))) ≤ ENNReal.ofReal K := by
  intro R
  apply iSup_le
  intro P
  apply iSup_le
  intro hP
  rw [repeatUnpadded_length_expectation T hT hfin hν P k]
  calc
    _ ≤ (k : ℝ≥0∞) * ENNReal.ofReal C := by gcongr; exact hm P hP
    _ ≤ ENNReal.ofReal K := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by linarith only [hk, mul_comm C (k:ℝ)])

end MetricMinTest.Supplement

end

/- RegionalProgram -/
section

open MeasureTheory MetricMinTest.Supplement
open scoped ENNReal BigOperators

namespace MetricMinTest



structure RegionalStage (ι Ω σ : Type) where
  test : Tester ι
  seed : Ω → test.Ξ
  enabled : Ω → σ → Bool
  update : σ → Bool → σ

noncomputable def regionalScan {ι Ω σ : Type} :
    List (RegionalStage ι Ω σ) → Ω → σ → List (ι × ℝ) → σ × Option ι
  | [], _, s, _ => (s,none)
  | a::as, ξ, s, h =>
    if a.enabled ξ s then
      let h₀ := replayUntilStop a.test (a.seed ξ) h
      match a.test.next (a.seed ξ) h₀ with
      | some j => (s,some j)
      | none => regionalScan as ξ (a.update s (a.test.accept (a.seed ξ) h₀))
                  (h.drop h₀.length)
    else regionalScan as ξ s h

noncomputable abbrev regionalTester {ι Ω σ : Type} [MeasurableSpace Ω]
    (program : List (RegionalStage ι Ω σ)) (μ : Measure Ω)
    (start : Ω → σ) (final : σ → Bool) : Tester ι where
  Ξ := Ω
  μξ := μ
  next := fun ξ h => (regionalScan program ξ (start ξ) h).2
  accept := fun ξ h => final (regionalScan program ξ (start ξ) h).1

theorem regionalScan_skip {ι Ω σ : Type} (a : RegionalStage ι Ω σ)
    (as : List (RegionalStage ι Ω σ)) (ξ : Ω) (s : σ) (xs : List (ι × ℝ))
    (h : a.enabled ξ s = false) :
    regionalScan (a::as) ξ s xs = regionalScan as ξ s xs := by
  simp [regionalScan,h]

theorem regionalScan_active {ι Ω σ : Type} (a : RegionalStage ι Ω σ)
    (as : List (RegionalStage ι Ω σ)) (ξ : Ω) (s : σ) (xs : List (ι × ℝ))
    (he : a.enabled ξ s = true) (hr : replayUntilStop a.test (a.seed ξ) xs = xs)
    (j : ι) (ht : a.test.next (a.seed ξ) xs = some j) :
    regionalScan (a::as) ξ s xs = (s,some j) := by
  simp [regionalScan,he,hr,ht]

theorem regionalScan_complete {ι Ω σ : Type} (a : RegionalStage ι Ω σ)
    (as : List (RegionalStage ι Ω σ)) (ξ : Ω) (s : σ) (xs zs : List (ι × ℝ))
    (he : a.enabled ξ s = true) (hr : replayUntilStop a.test (a.seed ξ) xs = xs)
    (ht : a.test.next (a.seed ξ) xs = none) :
    regionalScan (a::as) ξ s (xs++zs) =
      regionalScan as ξ (a.update s (a.test.accept (a.seed ξ) xs)) zs := by
  have E := (replay_append_stopped a.test (a.seed ξ) xs zs
    (by simpa only [hr] using ht)).trans hr
  simp [regionalScan,he,E,ht]



theorem regionalScan_fibre {ι Ω σ X : Type} [Countable ι] [MeasurableSpace X]
    (as : List (RegionalStage ι Ω σ)) (ξ : X → Ω) (ω : X → Tape ι)
    (hω : Measurable ω)
    (ha : ∀ a ∈ as, a.test.HasBorelTrace ∧ Measurable (a.seed ∘ ξ) ∧
       ∀ s, MeasurableSet {p | a.enabled (ξ p) s = true})
    (s : σ) (slots : List (ι × ℕ)) (v : σ × Option ι) :
    MeasurableSet {p | regionalScan as (ξ p) s (slottedTrace (ω p) slots) = v} := by
  classical
  induction as generalizing s slots v with
  | nil =>
    change MeasurableSet {p : X | ((s,none) : σ × Option ι) = v}
    exact MeasurableSet.const _
  | cons a as ih =>
    obtain ⟨hb,hs,he⟩ := ha a (by simp)
    have ht (b : RegionalStage ι Ω σ) (h : b ∈ as) := ha b (by simp [h])
    let h (p : X) := slottedTrace (ω p) slots
    let seed (p : X) := a.seed (ξ p)
    let len (p : X) := (replayUntilStop a.test (seed p) (h p)).length
    have hlen (i : ℕ) : MeasurableSet {p : X | len p = i} := by
      have E : {p : X | len p = i} = {p : X | selectsPrefix a.test (seed p) (h p) i} := by
        ext p
        obtain ⟨j,hj,hrep⟩ := replay_selected_prefix a.test (seed p) (h p)
        have H : len p = j := by
          change (replayUntilStop a.test (seed p) (h p)).length = j
          rw [hrep,List.length_take,min_eq_left hj.1]
        change len p = i ↔ selectsPrefix a.test (seed p) (h p) i
        rw [H]
        exact ⟨fun h => h ▸ hj, fun hi => selected_prefix_unique a.test _ _ _ _ hj hi⟩
      rw [E]
      exact selectsPrefix_trace_measurable a.test hb seed ω hs hω slots i
    have hrep (p : X) : replayUntilStop a.test (seed p) (h p) = (h p).take (len p) := by
      obtain ⟨j,hj,H⟩ := replay_selected_prefix a.test (seed p) (h p)
      have E : len p = j := by
        change (replayUntilStop a.test (seed p) (h p)).length = j
        rw [H,List.length_take,min_eq_left hj.1]
      rwa [E]
    let nextAt (n : ℕ) (p : X) := a.test.next (seed p) ((h p).take n)
    let voteAt (n : ℕ) (p : X) := a.test.accept (seed p) ((h p).take n)
    let restAt (n : ℕ) (b : Bool) (p : X) :=
      regionalScan as (ξ p) (a.update s b) ((h p).drop n)
    let result (n : ℕ) (p : X) : σ × Option ι :=
      match nextAt n p with
      | some j => (s,some j)
      | none => restAt n (voteAt n p) p
    have hn (n : ℕ) (q : Option ι) : MeasurableSet {p | nextAt n p = q} := by
      simpa only [nextAt,h,slottedTrace_take] using (hb X seed ω hs hω (slots.take n)).1 q
    have hv (n : ℕ) (b : Bool) : MeasurableSet {p | voteAt n p = b} := by
      have H : MeasurableSet {p | voteAt n p = true} := by
        simpa only [voteAt,h,slottedTrace_take] using (hb X seed ω hs hω (slots.take n)).2
      cases b
      · have E : {p | voteAt n p = false} = {p | voteAt n p = true}ᶜ := by
          ext p
          cases h' : voteAt n p <;> simp [h']
        rw [E]
        exact H.compl
      · exact H
    have hr (n : ℕ) (z : σ × Option ι) : MeasurableSet {p | result n p = z} := by
      refine fibre_measurable_bind (nextAt n) (fun q p => match q with
        | some j => (s,some j)
        | none => restAt n (voteAt n p) p) (hn n) ?_ z
      intro q z'
      cases q with
      | some j =>
        change MeasurableSet {p : X | ((s,some j) : σ × Option ι) = z'}
        exact MeasurableSet.const _
      | none =>
        apply fibre_measurable_bind (voteAt n) (restAt n) (hv n) ?_ z'
        intro b z''
        simpa only [restAt,h,slottedTrace_drop] using ih ht (a.update s b) (slots.drop n) z''
    have hp : MeasurableSet {p | result (len p) p = v} :=
      fibre_measurable_bind len result hlen hr v
    have hskip : MeasurableSet {p | regionalScan as (ξ p) s (h p) = v} := ih ht s slots v
    have E : {p | regionalScan (a::as) (ξ p) s (h p) = v} =
        ({p | a.enabled (ξ p) s = true} ∩ {p | result (len p) p = v}) ∪
        ({p | a.enabled (ξ p) s = true}ᶜ ∩ {p | regionalScan as (ξ p) s (h p) = v}) := by
      ext p
      cases HE : a.enabled (ξ p) s
      · simp [regionalScan, HE]
      · simp only [Set.mem_setOf_eq,Set.mem_union,Set.mem_inter_iff,Set.mem_compl_iff,
          HE,true_and,not_true_eq_false,false_and,or_false,regionalScan,if_true]
        change (match a.test.next (seed p) (replayUntilStop a.test (seed p) (h p)) with
          | some j => (s,some j)
          | none => regionalScan as (ξ p)
              (a.update s (a.test.accept (seed p) (replayUntilStop a.test (seed p) (h p))))
              ((h p).drop (replayUntilStop a.test (seed p) (h p)).length)) = v ↔ _
        change ((match a.test.next (seed p) (replayUntilStop a.test (seed p) (h p)) with
          | some j => (s,some j)
          | none => regionalScan as (ξ p)
              (a.update s (a.test.accept (seed p) (replayUntilStop a.test (seed p) (h p))))
              ((h p).drop (len p))) = v) ↔ _
        rw [hrep p]
    rw [E]
    exact ((he s).inter hp).union ((he s).compl.inter hskip)


theorem regionalTester_hasBorelTrace {ι Ω σ : Type} [Countable ι] [Countable σ]
    [MeasurableSpace Ω] (as : List (RegionalStage ι Ω σ)) (μ : Measure Ω)
    (start : Ω → σ) (final : σ → Bool)
    (hstart : ∀ s, MeasurableSet {ξ | start ξ = s})
    (ha : ∀ a ∈ as, a.test.HasBorelTrace ∧ Measurable a.seed ∧
       ∀ s, MeasurableSet {ξ | a.enabled ξ s = true}) :
    (regionalTester as μ start final).HasBorelTrace := by
  intro X _ ξ ω hξ hω slots
  let f (p : X) := regionalScan as (ξ p) (start (ξ p)) (slottedTrace (ω p) slots)
  have hf (v : σ × Option ι) : MeasurableSet {p | f p = v} := by
    refine fibre_measurable_bind (start ∘ ξ)
      (fun s p => regionalScan as (ξ p) s (slottedTrace (ω p) slots))
      (fun s => hξ (hstart s)) (fun s v => ?_) v
    exact regionalScan_fibre as ξ ω hω (fun a h => by
      obtain ⟨hb,hs,he⟩ := ha a h
      exact ⟨hb,hs.comp hξ,fun s => hξ (he s)⟩) s slots v
  constructor
  · intro q
    exact fibre_measurable_comp f Prod.snd hf q
  · exact fibre_measurable_comp f (fun r => final r.1) hf true

theorem Tester.stopMeasurable_of_borelTrace {ι : Type} [DecidableEq ι] [Countable ι]
    (R : Tester ι) (hR : R.HasBorelTrace) :
    Measurable (fun p : R.Ξ × Tape ι => (R.stopTime p.1 p.2 : ℝ≥0∞)) := by
  apply measurable_stopTime_of_fixed_paths R
  intro qs q
  simpa only [fixedHistory_slots,slottedTrace] using
    (hR (R.Ξ × Tape ι) Prod.fst Prod.snd
      measurable_fst measurable_snd (fixedSlots qs)).1 q


theorem Tester.acceptMeasurable_of_borelTrace {ι : Type} [DecidableEq ι] [Countable ι]
    (R : Tester ι) (hR : R.HasBorelTrace) :
    MeasurableSet {p : R.Ξ × Tape ι | R.Accepts p.1 p.2} := by
  have H (qs : List (Option ι)) :=
    hR (R.Ξ × Tape ι) Prod.fst Prod.snd
      measurable_fst measurable_snd (fixedSlots qs)
  have hn : ∀ (qs : List (Option ι)) (q : Option ι),
      MeasurableSet {p : R.Ξ × Tape ι | R.next p.1 (fixedHistory p.2 qs) = q} := by
    intro qs q
    simpa only [fixedHistory_slots,slottedTrace] using (H qs).1 q
  have hp (qs : List (Option ι)) : MeasurableSet {p : R.Ξ × Tape ι |
      R.next p.1 (fixedHistory p.2 qs) = none ∧ R.accept p.1 (fixedHistory p.2 qs) = true} := by
    refine (hn qs none).inter ?_
    change MeasurableSet {p : R.Ξ × Tape ι | R.accept p.1 (fixedHistory p.2 qs) = true}
    simp only [fixedHistory_slots]
    exact (H qs).2
  have hs (n : ℕ) := hist_event_measurable_of_fixed_paths R hn
    (fun ξ _ h => R.next ξ h = none ∧ R.accept ξ h = true) hp n
  have he : {p : R.Ξ × Tape ι | R.Accepts p.1 p.2} =
      ⋃ n : ℕ, {p : R.Ξ × Tape ι |
        R.next p.1 (R.hist p.1 p.2 n) = none ∧ R.accept p.1 (R.hist p.1 p.2 n) = true} := by
    ext p
    simp [Tester.Accepts]
  rw [he]
  exact MeasurableSet.iUnion hs


end MetricMinTest

end

/- RegionalProgramPhysical -/
section

open MeasureTheory MetricMinTest.Supplement
open scoped ENNReal BigOperators

namespace MetricMinTest

 
noncomputable def regionalAbstract {ι Ω σ : Type} [DecidableEq ι] :
    List (RegionalStage ι Ω σ) → Ω → σ → Tape ι → List (ι × ℝ) × σ
  | [], _, s, _ => ([],s)
  | a::as, ξ, s, ω =>
    if a.enabled ξ s then
      let x := a.seed ξ
      let h := a.test.hist x ω (firstStopIndex a.test x ω)
      let r := regionalAbstract as ξ (a.update s (a.test.accept x h))
                     (afterVector (consumedVector h) ω)
      (h ++ r.1,r.2)
    else regionalAbstract as ξ s ω

theorem regionalAbstract_scan_final {ι Ω σ : Type} [DecidableEq ι]
    (as : List (RegionalStage ι Ω σ))
    (hf : ∀ a ∈ as, ∀ x ω, a.test.stopTime x ω ≠ ⊤)
    (ξ : Ω) (s : σ) (ω : Tape ι) :
    let r := regionalAbstract as ξ s ω
    regionalScan as ξ s r.1 = (r.2,none) := by
  induction as generalizing s ω with
  | nil => rfl
  | cons a as ih =>
    have htail (b : RegionalStage ι Ω σ) (h : b ∈ as) := hf b (by simp [h])
    cases he : a.enabled ξ s
    · simpa only [regionalAbstract,he,if_false,Bool.false_eq_true,regionalScan_skip a as ξ s _ he]
        using ih htail s ω
    · let x := a.seed ξ
      have hfin := hf a (by simp) x ω
      let h := a.test.hist x ω (firstStopIndex a.test x ω)
      let s' := a.update s (a.test.accept x h)
      let ω' := afterVector (consumedVector h) ω
      let rr := regionalAbstract as ξ s' ω'
      have ht : a.test.next x h = none := firstStopIndex_terminal a.test x ω hfin
      have hr : replayUntilStop a.test x h = h :=
        hist_replay_before_firstStop a.test x ω hfin _ le_rfl
      simp only [regionalAbstract,he,if_true]
      change regionalScan (a::as) ξ s (h ++ rr.1) = (rr.2,none)
      rw [regionalScan_complete a as ξ s h _ he hr ht]
      exact ih htail s' ω'

theorem regionalAbstract_traceMatches {ι Ω σ : Type} [DecidableEq ι] [MeasurableSpace Ω]
    (as : List (RegionalStage ι Ω σ))
    (hf : ∀ a ∈ as, ∀ x ω, a.test.stopTime x ω ≠ ⊤)
    (μ : Measure Ω) (start : Ω → σ) (final : σ → Bool)
    (ξ : Ω) (ω : Tape ι) :
    TraceMatches (regionalTester as μ start final) ξ ω
      (regionalAbstract as ξ (start ξ) ω).1 := by
  induction as generalizing start ω with
  | nil => intro n hn; simp [regionalAbstract] at hn
  | cons a as ih =>
    let s := start ξ
    have htail (b : RegionalStage ι Ω σ) (h : b ∈ as) := hf b (by simp [h])
    cases he : a.enabled ξ s
    · intro n hn
      simp only [regionalAbstract,show a.enabled ξ (start ξ) = false from he,
        Bool.false_eq_true,if_false] at hn ⊢
      obtain ⟨hl,ho⟩ := ih htail start ω n hn
      refine ⟨?_,ho⟩
      change (regionalScan (a::as) ξ s ((regionalAbstract as ξ s ω).1.take n)).2 = _
      rw [regionalScan_skip a as ξ s _ he]
      exact hl
    · let x := a.seed ξ
      have hfin := hf a (by simp) x ω
      let n₀ := firstStopIndex a.test x ω
      let h := a.test.hist x ω n₀
      let s' := a.update s (a.test.accept x h)
      let ω' := afterVector (consumedVector h) ω
      let rest := (regionalAbstract as ξ s' ω').1
      have ht : a.test.next x h = none := firstStopIndex_terminal a.test x ω hfin
      have hr : replayUntilStop a.test x h = h :=
        hist_replay_before_firstStop a.test x ω hfin _ le_rfl
      simp only [regionalAbstract,show a.enabled ξ (start ξ) = true from he,if_true]
      change TraceMatches (regionalTester (a::as) μ start final) ξ ω (h++rest)
      intro i hi
      by_cases hlt : i < h.length
      · have hp := traceMatches_hist a.test x ω n₀ i hlt
        change a.test.next x (h.take i) = some h[i].1 ∧
          h[i].2 = ω h[i].1 (streamCount h[i].1 (h.take i)) at hp
        rw [List.take_append_of_le_length hlt.le,List.getElem_append_left hlt]
        refine ⟨?_,hp.2⟩
        change (regionalScan (a::as) ξ s (h.take i)).2 = some h[i].1
        have hrep : replayUntilStop a.test x (h.take i) = h.take i := by
          rw [hist_take_eq_hist a.test x ω n₀ i hlt.le]
          apply hist_replay_before_firstStop a.test x ω hfin
          have HH : h.length = n₀ := hist_length_before_firstStop a.test x ω hfin _ le_rfl
          omega
        rw [regionalScan_active a as ξ s _ he hrep _ hp.1]
      · have hge : h.length ≤ i := le_of_not_gt hlt
        have hshort : i-h.length < rest.length := by simp only [List.length_append] at hi; omega
        obtain ⟨hrnext,hrobs⟩ := ih htail (fun _ => s') ω' (i-h.length) hshort
        change (regionalScan as ξ s' (rest.take (i-h.length))).2 = some rest[i-h.length].1 at hrnext
        change rest[i-h.length].2 = ω' rest[i-h.length].1
          (streamCount rest[i-h.length].1 (rest.take (i-h.length))) at hrobs
        rw [List.getElem_append_right hge,List.take_append,List.take_of_length_le hge]
        constructor
        · change (regionalScan (a::as) ξ s (h ++ rest.take (i-h.length))).2 = _
          rw [regionalScan_complete a as ξ s h _ he hr ht]
          exact hrnext
        · rw [hrobs]
          change ω _ (_+_) = ω _ _
          simp [ω',afterVector,consumedVector,streamCount,List.countP_append]

theorem regionalTester_physical {ι Ω σ : Type} [DecidableEq ι] [MeasurableSpace Ω]
    (as : List (RegionalStage ι Ω σ))
    (hf : ∀ a ∈ as, ∀ x ω, a.test.stopTime x ω ≠ ⊤)
    (μ : Measure Ω) (start : Ω → σ) (final : σ → Bool) (ξ : Ω) (ω : Tape ι) :
    let R := regionalTester as μ start final
    let r := regionalAbstract as ξ (start ξ) ω
    R.hist ξ ω r.1.length = r.1 ∧
    R.stopTime ξ ω = (r.1.length : ℕ∞) ∧
    (R.Accepts ξ ω ↔ final r.2 = true) := by
  intro R r
  have hh := regionalAbstract_traceMatches as hf μ start final ξ ω
  have hhist (n : ℕ) (hn : n ≤ r.1.length) : R.hist ξ ω n = r.1.take n :=
    hist_eq_take_of_traceMatches R ξ ω r.1 hh n hn
  have hfin : R.hist ξ ω r.1.length = r.1 := by
    rw [hhist r.1.length le_rfl,List.take_length]
  have hscan : regionalScan as ξ (start ξ) r.1 = (r.2,none) :=
    regionalAbstract_scan_final as hf ξ (start ξ) ω
  have ht : R.next ξ (R.hist ξ ω r.1.length) = none := by
    rw [hfin]
    exact congrArg Prod.snd hscan
  have hstop : R.stopTime ξ ω = (r.1.length : ℕ∞) := by
    apply le_antisymm
    · exact iInf_le_of_le _ (iInf_le _ ht)
    · apply le_iInf
      intro n
      apply le_iInf
      intro hno
      exact_mod_cast Nat.le_of_not_gt (fun hn => by
        rw [hhist n hn.le,(hh n hn).1] at hno
        cases hno)
  refine ⟨hfin,hstop,?_⟩
  have hacc : R.accept ξ (R.hist ξ ω r.1.length) = final r.2 := by
    rw [hfin]
    change final (regionalScan as ξ (start ξ) r.1).1 = _
    rw [hscan]
  have hlater (m : ℕ) : R.hist ξ ω (r.1.length + m) = R.hist ξ ω r.1.length := by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.add_succ,Tester.hist,ih,ht]
  constructor
  · rintro ⟨n,hn,ha⟩
    have hp : r.1.length ≤ n := by
      have he : R.stopTime ξ ω ≤ (n : ℕ∞) := iInf_le_of_le _ (iInf_le _ hn)
      rw [hstop] at he
      exact_mod_cast he
    have he : R.hist ξ ω n = R.hist ξ ω r.1.length := by
      obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hp
      exact hlater m
    rwa [he,hacc] at ha
  · intro h
    exact ⟨_,ht,hacc.trans h⟩

end MetricMinTest

end

/- RegionalProgramLaw -/
section

open MeasureTheory MetricMinTest.Supplement
open scoped ENNReal BigOperators

namespace MetricMinTest

 
noncomputable def regionalOutcome {ι Ω σ : Type} [DecidableEq ι] :
    List (RegionalStage ι Ω σ) → Ω → σ → Tape ι → ℕ × σ
  | [], _, s, _ => (0,s)
  | a::as, ξ, s, ω =>
    if a.enabled ξ s then
      let x := a.seed ξ
      let o := roundOutput a.test x ω
      let r := regionalOutcome as ξ (a.update s o.2) (roundUnread a.test x ω)
      (o.1 + r.1,r.2)
    else regionalOutcome as ξ s ω

theorem regionalOutcome_eq_abstract {ι Ω σ : Type} [DecidableEq ι]
    (as : List (RegionalStage ι Ω σ))
    (hf : ∀ a ∈ as, ∀ x ω, a.test.stopTime x ω ≠ ⊤)
    (ξ : Ω) (s : σ) (ω : Tape ι) :
    regionalOutcome as ξ s ω =
      ((regionalAbstract as ξ s ω).1.length,(regionalAbstract as ξ s ω).2) := by
  induction as generalizing s ω with
  | nil => rfl
  | cons a as ih =>
    have H (b : RegionalStage ι Ω σ) (hb : b ∈ as) := hf b (by simp [hb])
    cases he : a.enabled ξ s
    · simpa only [regionalOutcome,regionalAbstract,he,Bool.false_eq_true,if_false] using ih H s ω
    · simp only [regionalOutcome,regionalAbstract,he,if_true]
      rw [ih H]
      simp only [roundOutput,roundUnread,List.length_append,Prod.mk.injEq,and_true]
      rw [hist_length_before_firstStop a.test (a.seed ξ) ω (hf a (by simp) _ _) _ le_rfl]

theorem regionalOutcome_iid_measurable {ι Ω σ X : Type} [DecidableEq ι] [Fintype ι]
    [MeasurableSpace σ] [DiscreteMeasurableSpace σ] [Countable σ] [MeasurableSpace X]
    (as : List (RegionalStage ι Ω σ)) (ξ : X → Ω) (ω : X → Tape ι)
    (hω : Measurable ω)
    (ha : ∀ a ∈ as, a.test.HasBorelTrace ∧ Measurable (a.seed ∘ ξ) ∧
       ∀ s, MeasurableSet {p | a.enabled (ξ p) s = true})
    (hf : ∀ a ∈ as, ∀ x ω, a.test.stopTime x ω ≠ ⊤)
    (s : σ) : Measurable (fun p => regionalOutcome as (ξ p) s (ω p)) := by
  classical
  induction as generalizing ω s with
  | nil => exact measurable_const
  | cons a as ih =>
    obtain ⟨hb,hs,he⟩ := ha a (by simp)
    have hfin := hf a (by simp)
    have ha' (b : RegionalStage ι Ω σ) (hb' : b ∈ as) := ha b (by simp [hb'])
    have hf' (b : RegionalStage ι Ω σ) (hb' : b ∈ as) := hf b (by simp [hb'])
    let u (p : X) := roundOutput a.test (a.seed (ξ p)) (ω p)
    let w (p : X) := roundUnread a.test (a.seed (ξ p)) (ω p)
    have Hu : Measurable u := (roundOutput_measurable a.test hb hfin).comp (hs.prodMk hω)
    have Hw : Measurable w := (roundUnread_measurable a.test hb hfin).comp (hs.prodMk hω)
    let run (b : Bool) (p : X) := regionalOutcome as (ξ p) (a.update s b) (w p)
    have hr (b : Bool) : Measurable (run b) := ih w Hw ha' hf' _
    have hh : Measurable (fun p => run (u p).2 p) := by
      have E : (fun p => run (u p).2 p) = ({p | (u p).2 = true} : Set X).piecewise (run true) (run false) := by
        funext p
        cases h : (u p).2 <;> simp [h,Set.piecewise]
      rw [E]
      exact (hr true).piecewise ((Hu.snd) (measurableSet_singleton true)) (hr false)
    have Hactive : Measurable (fun p => ((u p).1 + (run (u p).2 p).1,(run (u p).2 p).2)) :=
      (Hu.fst.add hh.fst).prodMk hh.snd
    show Measurable (fun p => if a.enabled (ξ p) s then
         ((u p).1 + (run (u p).2 p).1,(run (u p).2 p).2) else regionalOutcome as (ξ p) s (ω p))
    exact Hactive.piecewise (he s) (ih ω hω ha' hf' s)



theorem regional_enabled_lintegral {ι Ω σ : Type} [DecidableEq ι] [Fintype ι]
    [MeasurableSpace σ] [DiscreteMeasurableSpace σ] [Countable σ]
    (a : RegionalStage ι Ω σ) (as : List (RegionalStage ι Ω σ)) (ξ : Ω) (s : σ)
    (he : a.enabled ξ s = true)
    (ha : ∀ b ∈ a::as, b.test.HasBorelTrace)
    (hf : ∀ b ∈ a::as, ∀ x ω, b.test.stopTime x ω ≠ ⊤)
    (P : Instance ι) (G : ℕ × σ → ℝ≥0∞) (hG : Measurable G) :
    let mu := streamLaw P
    let x := a.seed ξ
    (∫⁻ ω, G (regionalOutcome (a::as) ξ s ω) ∂mu) =
      ∫⁻ o, (∫⁻ ω, (let r := regionalOutcome as ξ (a.update s o.2) ω
                   G (o.1+r.1,r.2)) ∂mu)
        ∂(mu.map (roundOutput a.test x)) := by
  classical
  intro mu x
  let F (p : (ℕ × Bool) × Tape ι) :=
    let r := regionalOutcome as ξ (a.update s p.1.2) p.2
    G (p.1.1 + r.1,r.2)
  have htail (b : RegionalStage ι Ω σ) (hb : b ∈ as) :
      b.test.HasBorelTrace ∧ Measurable (b.seed ∘ (fun _ : Tape ι => ξ)) ∧
        ∀ s', MeasurableSet {p : Tape ι | b.enabled ξ s' = true} :=
    ⟨ha b (by simp [hb]), measurable_const,fun _ => MeasurableSet.const _⟩
  have htF (o : ℕ × Bool) : Measurable (fun ω : Tape ι => F (o,ω)) := by
    have H := regionalOutcome_iid_measurable as (fun _ : Tape ι => ξ) id measurable_id
      htail (fun b hb => hf b (by simp [hb])) (a.update s o.2)
    exact hG.comp (((measurable_const (a := o.1)).add H.fst).prodMk H.snd)
  have hF : Measurable F := by
    intro S hS
    have H : F ⁻¹' S = ⋃ o : ℕ × Bool, {o} ×ˢ ((fun ω : Tape ι => F (o,ω)) ⁻¹' S) := by
      ext p
      simp only [Set.mem_preimage,Set.mem_iUnion,Set.mem_prod,Set.mem_singleton_iff]
      exact ⟨fun hp => ⟨p.1,rfl,hp⟩,fun ⟨o,h,ho⟩ => by subst o; exact ho⟩
    rw [H]
    exact MeasurableSet.iUnion (fun o => (measurableSet_singleton o).prod (htF o hS))
  have hb := ha a (by simp)
  have ht := hf a (by simp)
  have hpair : Measurable (fun ω : Tape ι => (roundOutput a.test x ω,roundUnread a.test x ω)) :=
    ((roundOutput_measurable a.test hb ht).comp (measurable_const.prodMk measurable_id)).prodMk
      ((roundUnread_measurable a.test hb ht).comp (measurable_const.prodMk measurable_id))
  calc
    _ = ∫⁻ ω, F (roundOutput a.test x ω,roundUnread a.test x ω) ∂mu := by
      simp only [regionalOutcome,he,if_true,F,x]
    _ = ∫⁻ p, F p ∂(mu.map (fun ω => (roundOutput a.test x ω,roundUnread a.test x ω))) :=
      (lintegral_map hF hpair).symm
    _ = ∫⁻ p, F p ∂((mu.map (roundOutput a.test x)).prod mu) := by
      rw [round_fixedSeed_law a.test hb ht P x]
    _ = _ := lintegral_prod _ hF.aemeasurable

end MetricMinTest

end

/- RegionalIndependent -/
section

open MeasureTheory MetricMinTest.Supplement
open scoped ENNReal BigOperators

namespace MetricMinTest



structure IndependentStage (ι σ : Type) where
  test : Tester ι
  enabled : σ → Bool
  update : σ → Bool → σ

def independentSeed {ι σ : Type} : List (IndependentStage ι σ) → Type
  | [] => Unit
  | a::as => a.test.Ξ × independentSeed as

instance independentSeed.measurableSpace {ι σ : Type} :
    (as : List (IndependentStage ι σ)) → MeasurableSpace (independentSeed as)
  | [] => inferInstanceAs (MeasurableSpace Unit)
  | a::as => @Prod.instMeasurableSpace a.test.Ξ (independentSeed as)
        a.test.mΞ (independentSeed.measurableSpace as)

noncomputable def independentSeedLaw {ι σ : Type} :
    (as : List (IndependentStage ι σ)) → Measure (independentSeed as)
  | [] => Measure.dirac ()
  | a::as => a.test.μξ.prod (independentSeedLaw as)

theorem independentSeedLaw_probability {ι σ : Type} (as : List (IndependentStage ι σ))
    (h : ∀ a ∈ as, IsProbabilityMeasure a.test.μξ) :
    IsProbabilityMeasure (independentSeedLaw as) := by
  induction as with
  | nil => exact inferInstanceAs (IsProbabilityMeasure (Measure.dirac ()))
  | cons a as ih =>
    letI := h a (by simp)
    letI := ih (fun b hb => h b (by simp [hb]))
    exact inferInstanceAs (IsProbabilityMeasure (a.test.μξ.prod (independentSeedLaw as)))

def RegionalStage.reseed {ι Ω X σ : Type} (a : RegionalStage ι Ω σ) (f : X → Ω) :
    RegionalStage ι X σ :=
  ⟨a.test,a.seed ∘ f,fun x s => a.enabled (f x) s,a.update⟩

noncomputable def independentProgram {ι σ : Type} :
    (as : List (IndependentStage ι σ)) → List (RegionalStage ι (independentSeed as) σ)
  | [] => []
  | a::as => ⟨a.test,Prod.fst,fun _ => a.enabled,a.update⟩ ::
      (independentProgram as).map (fun b => b.reseed Prod.snd)

theorem regionalOutcome_reseed {ι Ω X σ : Type} [DecidableEq ι]
    (as : List (RegionalStage ι Ω σ)) (f : X → Ω)
    (x : X) (s : σ) (ω : Tape ι) :
    regionalOutcome (as.map fun a => a.reseed f) x s ω =
      regionalOutcome as (f x) s ω := by
  induction as generalizing s ω with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons,regionalOutcome,RegionalStage.reseed,Function.comp_apply]
    simp only [RegionalStage.reseed] at ih
    split <;> rw [ih]

theorem independentProgram_properties {ι σ : Type} [DecidableEq ι] (as : List (IndependentStage ι σ))
    (ha : ∀ a ∈ as, a.test.HasBorelTrace)
    (hf : ∀ a ∈ as, ∀ x ω, a.test.stopTime x ω ≠ ⊤)
    :
    (∀ a ∈ independentProgram as, a.test.HasBorelTrace ∧ Measurable a.seed ∧
       ∀ s, MeasurableSet {ξ | a.enabled ξ s = true}) ∧
    (∀ a ∈ independentProgram as, ∀ x ω, a.test.stopTime x ω ≠ ⊤) := by
  induction as with
  | nil => simp [independentProgram]
  | cons a as ih =>
    obtain ⟨H,F⟩ := ih (fun b hb => ha b (by simp [hb])) (fun b hb => hf b (by simp [hb]))
    constructor
    · intro b hb
      simp only [independentProgram,List.mem_cons,List.mem_map] at hb
      rcases hb with rfl | ⟨b,hb,rfl⟩
      · refine ⟨ha a (by simp),measurable_fst,fun s => ?_⟩
        change MeasurableSet {ξ : independentSeed (a::as) | a.enabled s = true}
        exact MeasurableSet.const _
      · obtain ⟨hB,hS,hE⟩ := H b hb
        exact ⟨hB,hS.comp measurable_snd,fun s => measurable_snd (hE s)⟩
    · intro b hb
      simp only [independentProgram,List.mem_cons,List.mem_map] at hb
      rcases hb with rfl | ⟨b,hb,rfl⟩
      · exact hf a (by simp)
      · exact F b hb

noncomputable abbrev independentTester {ι σ : Type} (as : List (IndependentStage ι σ))
    (s : σ) (final : σ → Bool) : Tester ι :=
  regionalTester (independentProgram as) (independentSeedLaw as) (fun _ => s) final

theorem independentTester_hasBorelTrace {ι σ : Type} [DecidableEq ι] [Countable ι] [Countable σ]
    (as : List (IndependentStage ι σ)) (s : σ) (final : σ → Bool)
    (ha : ∀ a ∈ as, a.test.HasBorelTrace)
    (hf : ∀ a ∈ as, ∀ x ω, a.test.stopTime x ω ≠ ⊤) :
    (independentTester as s final).HasBorelTrace :=
  regionalTester_hasBorelTrace _ _ _ _ (fun _ => MeasurableSet.const _)
    (independentProgram_properties as ha hf).1

theorem independentProgram_outcome_measurable {ι σ : Type} [DecidableEq ι] [Fintype ι]
    [MeasurableSpace σ] [DiscreteMeasurableSpace σ] [Countable σ]
    (as : List (IndependentStage ι σ)) (s : σ)
    (ha : ∀ a ∈ as, a.test.HasBorelTrace)
    (hf : ∀ a ∈ as, ∀ x ω, a.test.stopTime x ω ≠ ⊤) :
    Measurable (fun p : independentSeed as × Tape ι =>
      regionalOutcome (independentProgram as) p.1 s p.2) := by
  obtain ⟨H,F⟩ := independentProgram_properties as ha hf
  exact regionalOutcome_iid_measurable _ Prod.fst Prod.snd measurable_snd
    (fun a h => by
      obtain ⟨hB,hS,hE⟩ := H a h
      exact ⟨hB,hS.comp measurable_fst,fun q => measurable_fst (hE q)⟩)
    F s

end MetricMinTest

end

/- RegionalIndependentLaw -/
section

open MeasureTheory MetricMinTest.Supplement
open scoped ENNReal BigOperators

namespace MetricMinTest

theorem independentOutcome_cons {ι σ : Type} [DecidableEq ι]
    (a : IndependentStage ι σ) (as : List (IndependentStage ι σ))
    (p : independentSeed (a::as)) (s : σ) (ω : Tape ι) :
    regionalOutcome (independentProgram (a::as)) p s ω =
      if a.enabled s then
        let o := roundOutput a.test p.1 ω
        let r := regionalOutcome (independentProgram as) p.2
                  (a.update s o.2) (roundUnread a.test p.1 ω)
        (o.1 + r.1,r.2)
      else regionalOutcome (independentProgram as) p.2 s ω := by
  simp only [independentProgram,regionalOutcome]
  have E (q : σ) (v : Tape ι) := regionalOutcome_reseed (independentProgram as)
    (fun z : independentSeed (a::as) => z.2) p q v
  split
  · rw [E]
  · exact E s ω

noncomputable def independentValue {ι σ : Type} [DecidableEq ι]
    (as : List (IndependentStage ι σ)) (P : Instance ι) (s : σ) (G : ℕ × σ → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ p : independentSeed as × Tape ι, G (regionalOutcome (independentProgram as) p.1 s p.2)
    ∂((independentSeedLaw as).prod (streamLaw P))



theorem independentValue_cons {ι σ : Type} [DecidableEq ι] [Fintype ι]
    [MeasurableSpace σ] [DiscreteMeasurableSpace σ] [Countable σ]
    (a : IndependentStage ι σ) (as : List (IndependentStage ι σ))
    (P : Instance ι) (s : σ) (G : ℕ × σ → ℝ≥0∞) (hG : Measurable G)
    (ha : ∀ b ∈ a::as, b.test.HasBorelTrace)
    (hf : ∀ b ∈ a::as, ∀ x ω, b.test.stopTime x ω ≠ ⊤)
    (hm : ∀ b ∈ a::as, IsProbabilityMeasure b.test.μξ) :
    independentValue (a::as) P s G =
      if a.enabled s then
        ∫⁻ z : a.test.Ξ × Tape ι, (let o := roundOutput a.test z.1 z.2
          independentValue as P (a.update s o.2) (fun r => G (o.1+r.1,r.2)))
            ∂(a.test.μξ.prod (streamLaw P))
      else independentValue as P s G := by
  classical
  let R := independentSeed as
  let μ := streamLaw P
  let ν := independentSeedLaw as
  haveI : IsProbabilityMeasure a.test.μξ := hm a (by simp)
  haveI : IsProbabilityMeasure ν := independentSeedLaw_probability as (fun b hb => hm b (by simp [hb]))
  let A (p : (a.test.Ξ × R) × Tape ι) :=
    G (regionalOutcome (independentProgram (a::as)) p.1 s p.2)
  have hA : Measurable A := hG.comp (independentProgram_outcome_measurable (a::as) s ha hf)
  change (∫⁻ p, A p ∂((a.test.μξ.prod ν).prod μ)) = _
  rw [lintegral_prod _ hA.aemeasurable]
  have hAA : Measurable (fun p : a.test.Ξ × R => ∫⁻ w, A (p,w) ∂μ) :=
    hA.lintegral_prod_right'
  rw [lintegral_prod _ hAA.aemeasurable]
  by_cases he : a.enabled s = true
  · simp only [he,if_true]
    let B (o : ℕ × Bool) (p : R × Tape ι) :=
      let r := regionalOutcome (independentProgram as) p.1 (a.update s o.2) p.2
      G (o.1+r.1,r.2)
    have hB (o : ℕ × Bool) : Measurable (B o) := by
      have H := independentProgram_outcome_measurable as (a.update s o.2)
        (fun b hb => ha b (by simp [hb])) (fun b hb => hf b (by simp [hb]))
      exact hG.comp (((measurable_const (a := o.1)).add H.fst).prodMk H.snd)
    have I (x : a.test.Ξ) (q : R) :
        (∫⁻ w, A ((x,q),w) ∂μ) =
          ∫⁻ w0, ∫⁻ w, B (roundOutput a.test x w0) (q,w) ∂μ ∂μ := by
      let S : List (RegionalStage ι (independentSeed (a::as)) σ) :=
        (independentProgram as).map (fun b => b.reseed Prod.snd)
      let head : RegionalStage ι (independentSeed (a::as)) σ :=
        ⟨a.test,Prod.fst,fun _ => a.enabled,a.update⟩
      have hprop := independentProgram_properties (a::as) ha hf
      have J := regional_enabled_lintegral head S (x,q) s he
        (fun b hb => (hprop.1 b (by simpa only [independentProgram] using hb)).1)
        (fun b hb => hprop.2 b (by simpa only [independentProgram] using hb)) P G hG
      have K (o : ℕ × Bool) (w : Tape ι) :
          G (o.1+(regionalOutcome S (x,q) (head.update s o.2) w).1,
            (regionalOutcome S (x,q) (head.update s o.2) w).2) = B o (q,w) := by
        have E := regionalOutcome_reseed (independentProgram as)
          (fun z : independentSeed (a::as) => z.2) (x,q) (a.update s o.2) w
        change G (o.1 + (regionalOutcome S (x,q) (a.update s o.2) w).1,
          (regionalOutcome S (x,q) (a.update s o.2) w).2) = _
        rw [show regionalOutcome S (x,q) (a.update s o.2) w =
          regionalOutcome (independentProgram as) q (a.update s o.2) w from E]
      have JJ : (∫⁻ w, A ((x,q),w) ∂μ) =
          ∫⁻ o, ∫⁻ w, G (o.1+(regionalOutcome S (x,q) (head.update s o.2) w).1,
            (regionalOutcome S (x,q) (head.update s o.2) w).2) ∂μ
            ∂(μ.map (roundOutput a.test x)) := J
      rw [JJ]
      simp_rw [K]
      have hO : Measurable (roundOutput a.test x) :=
        (roundOutput_measurable a.test (ha a (by simp)) (hf a (by simp))).comp
          (measurable_const.prodMk measurable_id)
      apply lintegral_map _ hO
      exact measurable_of_countable _
    calc
      _ = ∫⁻ x, ∫⁻ q, ∫⁻ w0, ∫⁻ w, B (roundOutput a.test x w0) (q,w) ∂μ ∂μ ∂ν ∂a.test.μξ :=
        lintegral_congr (fun x => lintegral_congr (I x))
      _ = _ := ?_
    have K (x : a.test.Ξ) :
        (∫⁻ q, ∫⁻ w0, ∫⁻ w, B (roundOutput a.test x w0) (q,w) ∂μ ∂μ ∂ν) =
         ∫⁻ w0, ∫⁻ p, B (roundOutput a.test x w0) p ∂(ν.prod μ) ∂μ := by
      have hF : Measurable (fun p : (ℕ × Bool) × (R × Tape ι) => B p.1 p.2) := by
        intro S hS
        have E : (fun p : (ℕ × Bool) × (R × Tape ι) => B p.1 p.2) ⁻¹' S =
            ⋃ o : ℕ × Bool, {o} ×ˢ ((B o) ⁻¹' S) := by
          ext p
          simp only [Set.mem_preimage,Set.mem_iUnion,Set.mem_prod,Set.mem_singleton_iff]
          exact ⟨fun hp => ⟨p.1,rfl,hp⟩,fun ⟨o,h,ho⟩ => by subst o; exact ho⟩
        rw [E]
        exact MeasurableSet.iUnion (fun o => (measurableSet_singleton o).prod (hB o hS))
      have hO : Measurable (roundOutput a.test x) :=
        (roundOutput_measurable a.test (ha a (by simp)) (hf a (by simp))).comp
          (measurable_const.prodMk measurable_id)
      have HS : Measurable (fun p : (R × Tape ι) × Tape ι =>
          B (roundOutput a.test x p.1.2) (p.1.1,p.2)) :=
        hF.comp ((hO.comp measurable_fst.snd).prodMk (measurable_fst.fst.prodMk measurable_snd))
      have hsm := HS.lintegral_prod_right' (ν := μ)
      have SW := lintegral_lintegral_swap (μ := ν) (ν := μ)
        (f := fun q w0 => ∫⁻ w, B (roundOutput a.test x w0) (q,w) ∂μ) hsm.aemeasurable
      refine SW.trans ?_
      apply lintegral_congr
      intro w0
      exact (lintegral_prod _ (hB (roundOutput a.test x w0)).aemeasurable).symm
    calc
      _ = ∫⁻ x, ∫⁻ w0, ∫⁻ p, B (roundOutput a.test x w0) p ∂(ν.prod μ) ∂μ ∂a.test.μξ :=
        lintegral_congr K
      _ = _ := ?_
    have H (z : a.test.Ξ × Tape ι) :
        (∫⁻ p, B (roundOutput a.test z.1 z.2) p ∂(ν.prod μ)) =
          independentValue as P (a.update s (roundOutput a.test z.1 z.2).2)
            (fun r => G ((roundOutput a.test z.1 z.2).1 + r.1,r.2)) := rfl
    symm
    apply lintegral_prod
    exact ((measurable_of_countable (fun o : ℕ × Bool =>
       independentValue as P (a.update s o.2) (fun r => G (o.1+r.1,r.2)))).comp
      (roundOutput_measurable a.test (ha a (by simp)) (hf a (by simp)))).aemeasurable
  · simp only [he,if_false]
    have I (x : a.test.Ξ) (q : R) (w : Tape ι) :
        A ((x,q),w) = G (regionalOutcome (independentProgram as) q s w) := by
      have E := independentOutcome_cons a as (x,q) s w
      exact congrArg G (E.trans (if_neg he))
    calc
      _ = ∫⁻ _ : a.test.Ξ, ∫⁻ q, ∫⁻ w, G (regionalOutcome (independentProgram as) q s w) ∂μ ∂ν ∂a.test.μξ :=
        lintegral_congr (fun x => lintegral_congr (fun q => lintegral_congr (I x q)))
      _ = _ := ?_
    rw [lintegral_const]
    simp only [measure_univ,mul_one]
    symm
    exact lintegral_prod _ (hG.comp (independentProgram_outcome_measurable as s
      (fun b hb => ha b (by simp [hb])) (fun b hb => hf b (by simp [hb])))).aemeasurable

end MetricMinTest

end

/- RegionalSeries -/
section

open MeasureTheory MetricMinTest.Supplement
open scoped ENNReal BigOperators

namespace MetricMinTest

def seriesProgram {ι : Type} (keep : Bool) (ts : List (Tester ι)) : List (IndependentStage ι Bool) :=
  ts.map fun T => ⟨T, fun s => decide (s = keep), fun _ b => b⟩

noncomputable abbrev seriesTester {ι : Type} (keep : Bool) (ts : List (Tester ι)) : Tester ι :=
  independentTester (seriesProgram keep ts) keep id

def TraceReady {ι : Type} [DecidableEq ι] (T : Tester ι) : Prop :=
  T.HasBorelTrace ∧ (∀ x w, T.stopTime x w ≠ ⊤) ∧ IsProbabilityMeasure T.μξ

theorem seriesStage_ready {ι : Type} [DecidableEq ι] (keep : Bool) (ts : List (Tester ι))
    (h : ∀ T ∈ ts, TraceReady T) :
    ∀ a ∈ seriesProgram keep ts, TraceReady a.test := by
  intro a ha
  obtain ⟨T,hT,rfl⟩ := List.mem_map.1 ha
  exact h T hT

theorem seriesTester_ready {ι : Type} [Fintype ι] [DecidableEq ι] (keep : Bool) (ts : List (Tester ι))
    (h : ∀ T ∈ ts, TraceReady T) :
    TraceReady (seriesTester keep ts) := by
  let as := seriesProgram keep ts
  have H := seriesStage_ready keep ts h
  have hf : ∀ a ∈ as, ∀ x w, a.test.stopTime x w ≠ ⊤ := fun a ha => (H a ha).2.1
  have hb : ∀ a ∈ as, a.test.HasBorelTrace := fun a ha => (H a ha).1
  refine ⟨independentTester_hasBorelTrace _ _ _ hb hf,?_,?_⟩
  · intro ξ ω
    have H := (regionalTester_physical (independentProgram as)
        (independentProgram_properties as hb hf).2 (independentSeedLaw as)
        (fun _ => keep) id ξ ω).2.1
    change (seriesTester keep ts).stopTime ξ ω = _ at H
    rw [H]
    exact ENat.coe_ne_top _
  · exact independentSeedLaw_probability _ (fun a ha => (H a ha).2.2)

noncomputable def seriesValue {ι : Type} [DecidableEq ι]
    (keep : Bool) (ts : List (Tester ι)) (P : Instance ι) (s : Bool)
    (G : ℕ × Bool → ℝ≥0∞) :=
  independentValue (seriesProgram keep ts) P s G

noncomputable def seriesMass {ι : Type} [DecidableEq ι]
    (keep : Bool) (ts : List (Tester ι)) (P : Instance ι) (s b : Bool) :=
  seriesValue keep ts P s (fun r => if r.2 = b then 1 else 0)

noncomputable def seriesCost {ι : Type} [DecidableEq ι]
    (keep : Bool) (ts : List (Tester ι)) (P : Instance ι) (s : Bool) :=
  seriesValue keep ts P s (fun r => (r.1 : ℝ≥0∞))

noncomputable def voteMass {ι : Type} [DecidableEq ι] (P : Instance ι) (T : Tester ι) (b : Bool) :=
  (T.μξ.prod (streamLaw P)) {p | (roundOutput T p.1 p.2).2 = b}

noncomputable def stageCost {ι : Type} [DecidableEq ι] (P : Instance ι) (T : Tester ι) :=
  ∫⁻ p, ((T.stopTime p.1 p.2 : ℕ∞) : ℝ≥0∞) ∂(T.μξ.prod (streamLaw P))

theorem seriesValue_nil {ι : Type} [DecidableEq ι] (keep s : Bool) (P : Instance ι)
    (G : ℕ × Bool → ℝ≥0∞) :
    seriesValue keep [] P s G = G (0,s) := by
  change (∫⁻ _ : Unit × Tape ι, G (0,s) ∂((Measure.dirac ()).prod (streamLaw P))) = _
  rw [lintegral_const, Measure.prod_apply MeasurableSet.univ]
  simp

theorem seriesValue_cons {ι : Type} [DecidableEq ι] [Fintype ι] (keep : Bool)
    (T : Tester ι) (ts : List (Tester ι)) (P : Instance ι) (s : Bool)
    (G : ℕ × Bool → ℝ≥0∞) (h : ∀ R ∈ T::ts, TraceReady R) :
    seriesValue keep (T::ts) P s G =
      if s = keep then
        ∫⁻ p : T.Ξ × Tape ι, (let o := roundOutput T p.1 p.2
          seriesValue keep ts P o.2 (fun r => G (o.1+r.1,r.2))) ∂(T.μξ.prod (streamLaw P))
      else seriesValue keep ts P s G := by
  let a : IndependentStage ι Bool := ⟨T,fun b => decide (b = keep),fun _ b => b⟩
  let as := seriesProgram keep ts
  have H : ∀ b ∈ a::as, TraceReady b.test := seriesStage_ready keep (T::ts) h
  have R := independentValue_cons a as P s G (measurable_of_countable _)
    (fun b hb => (H b hb).1) (fun b hb => (H b hb).2.1) (fun b hb => (H b hb).2.2)
  simpa only [a,as,decide_eq_true_eq,seriesValue,seriesProgram,List.map_cons] using R

theorem seriesValue_skip {ι : Type} [DecidableEq ι] [Fintype ι] (keep s : Bool)
    (hs : s ≠ keep) (ts : List (Tester ι)) (P : Instance ι)
    (G : ℕ × Bool → ℝ≥0∞) (h : ∀ R ∈ ts, TraceReady R) :
    seriesValue keep ts P s G = G (0,s) := by
  induction ts with
  | nil => exact seriesValue_nil keep s P G
  | cons T ts ih =>
    rw [seriesValue_cons keep T ts P s G h,if_neg hs]
    exact ih (fun R hR => h R (by simp [hR]))

theorem seriesValue_add_cost {ι : Type} [DecidableEq ι] [Fintype ι]
    (keep s : Bool) (ts : List (Tester ι)) (P : Instance ι) (k : ℕ)
    (h : ∀ T ∈ ts, TraceReady T) :
    seriesValue keep ts P s (fun r => ((k+r.1 : ℕ) : ℝ≥0∞)) =
      k + seriesCost keep ts P s := by
  unfold seriesValue seriesCost independentValue
  simp only [Nat.cast_add]
  rw [lintegral_add_left (measurable_const (a := (k : ℝ≥0∞))),lintegral_const]
  haveI := independentSeedLaw_probability (seriesProgram keep ts)
    (fun T hT => (seriesStage_ready keep ts h T hT).2.2)
  simp [seriesValue,independentValue]

theorem voteMass_iff_accept {ι : Type} [DecidableEq ι] (P : Instance ι)
    (T : Tester ι) (hT : TraceReady T) :
    voteMass P T true = (T.μξ.prod (streamLaw P)) {p | T.Accepts p.1 p.2} := by
  unfold voteMass
  congr 1
  ext p
  exact roundOutput_vote_iff_accepts T p.1 p.2 (hT.2.1 _ _)

theorem voteMass_le_one {ι : Type} [DecidableEq ι] (P : Instance ι)
    (T : Tester ι) (hT : TraceReady T) (b : Bool) : voteMass P T b ≤ 1 := by
  letI := hT.2.2
  exact (measure_mono (Set.subset_univ _)).trans_eq (measure_univ (μ := T.μξ.prod (streamLaw P)))

theorem voteMass_false_add_true {ι : Type} [DecidableEq ι] [Fintype ι]
    (P : Instance ι) (T : Tester ι) (hT : TraceReady T) :
    voteMass P T false + voteMass P T true = 1 := by
  letI := hT.2.2
  let μ := T.μξ.prod (streamLaw P)
  let A : Set (T.Ξ × Tape ι) := {p | (roundOutput T p.1 p.2).2 = true}
  have hm : MeasurableSet A := (roundOutput_measurable T hT.1 hT.2.1).snd (measurableSet_singleton true)
  have E : {p : T.Ξ × Tape ι | (roundOutput T p.1 p.2).2 = false} = Aᶜ := by
    ext p
    cases H : (roundOutput T p.1 p.2).2 <;> simp [H,A]
  unfold voteMass
  rw [E]
  change μ Aᶜ + μ A = 1
  rw [add_comm]
  exact (measure_add_measure_compl hm).trans measure_univ



theorem seriesMass_cons {ι : Type} [DecidableEq ι] [Fintype ι] (keep : Bool)
    (T : Tester ι) (ts : List (Tester ι)) (P : Instance ι)
    (h : ∀ R ∈ T::ts, TraceReady R) :
    seriesMass keep (T::ts) P keep keep = voteMass P T keep * seriesMass keep ts P keep keep := by
  classical
  have hT := h T (by simp)
  have ht (R : Tester ι) (hR : R ∈ ts) := h R (by simp [hR])
  let A : Set (T.Ξ × Tape ι) := {p | (roundOutput T p.1 p.2).2 = keep}
  have hm : MeasurableSet A := (roundOutput_measurable T hT.1 hT.2.1).snd (measurableSet_singleton keep)
  unfold seriesMass
  rw [seriesValue_cons keep T ts P keep _ h,if_pos rfl]
  have E (p : T.Ξ × Tape ι) :
      seriesValue keep ts P (roundOutput T p.1 p.2).2 (fun r => if r.2 = keep then 1 else 0) =
        A.indicator (fun _ => seriesValue keep ts P keep (fun r => if r.2 = keep then 1 else 0)) p := by
    by_cases Q : (roundOutput T p.1 p.2).2 = keep
    · simp [Q,A]
    · rw [seriesValue_skip keep _ Q ts P _ ht]
      simp [Q,A]
  simp_rw [E]
  rw [lintegral_indicator_const hm,mul_comm]
  rfl

theorem seriesCost_cons {ι : Type} [DecidableEq ι] [Fintype ι] (keep : Bool)
    (T : Tester ι) (ts : List (Tester ι)) (P : Instance ι)
    (h : ∀ R ∈ T::ts, TraceReady R) :
    seriesCost keep (T::ts) P keep = stageCost P T + voteMass P T keep * seriesCost keep ts P keep := by
  classical
  have hT := h T (by simp)
  have ht (R : Tester ι) (hR : R ∈ ts) := h R (by simp [hR])
  let A : Set (T.Ξ × Tape ι) := {p | (roundOutput T p.1 p.2).2 = keep}
  have ho := roundOutput_measurable T hT.1 hT.2.1
  have hm : MeasurableSet A := ho.snd (measurableSet_singleton keep)
  unfold seriesCost
  rw [seriesValue_cons keep T ts P keep _ h,if_pos rfl]
  have E (p : T.Ξ × Tape ι) :
      seriesValue keep ts P (roundOutput T p.1 p.2).2
          (fun r => (((roundOutput T p.1 p.2).1 + r.1 : ℕ) : ℝ≥0∞)) =
        ((roundOutput T p.1 p.2).1 : ℝ≥0∞) +
          A.indicator (fun _ => seriesValue keep ts P keep (fun r => (r.1 : ℝ≥0∞))) p := by
    rw [seriesValue_add_cost _ _ _ _ _ ht]
    congr 1
    unfold seriesCost
    by_cases Q : (roundOutput T p.1 p.2).2 = keep
    · simp [Q,A]
    · rw [seriesValue_skip keep _ Q ts P _ ht]
      simp [Q,A]
  simp_rw [E]
  have hN : Measurable (fun p : T.Ξ × Tape ι => ((roundOutput T p.1 p.2).1 : ℝ≥0∞)) :=
    (measurable_of_countable (fun n : ℕ => (n : ℝ≥0∞))).comp ho.fst
  rw [lintegral_add_left hN,lintegral_indicator_const hm,mul_comm (seriesValue _ _ _ _ _)]
  congr 1
  unfold stageCost
  apply lintegral_congr
  intro p
  rw [stopTime_eq_firstStopIndex T p.1 p.2 (hT.2.1 _ _)]
  rfl

end MetricMinTest

end

/- RegionalSeriesLaw -/
section

open MeasureTheory MetricMinTest.Supplement
open scoped ENNReal BigOperators

namespace MetricMinTest

theorem seriesRoundOutput {ι : Type} [DecidableEq ι] (keep : Bool) (ts : List (Tester ι))
    (h : ∀ T ∈ ts, TraceReady T) (x : (seriesTester keep ts).Ξ) (w : Tape ι) :
    roundOutput (seriesTester keep ts) x w =
      regionalOutcome (independentProgram (seriesProgram keep ts)) x keep w := by
  let as := seriesProgram keep ts
  let R := seriesTester keep ts
  have H := seriesStage_ready keep ts h
  have F : ∀ a ∈ independentProgram as, ∀ x w, a.test.stopTime x w ≠ ⊤ :=
    (independentProgram_properties as (fun a ha => (H a ha).1)
      (fun a ha => (H a ha).2.1)).2
  let r := regionalAbstract (independentProgram as) x keep w
  have Hphys := regionalTester_physical (independentProgram as)
    F (independentSeedLaw as) (fun _ => keep) id x w
  have Hstop : R.stopTime x w = (r.1.length : ℕ∞) := Hphys.2.1
  have Hr : regionalScan (independentProgram as) x keep r.1 = (r.2,none) :=
    regionalAbstract_scan_final _ F x keep w
  have Hhist : R.hist x w r.1.length = r.1 := Hphys.1
  have hfin : R.stopTime x w ≠ ⊤ := Hstop.trans_ne (ENat.natCast_ne_top _)
  have HI := stopTime_eq_firstStopIndex R x w hfin
  have HT : firstStopIndex R x w = r.1.length := by
    exact_mod_cast HI.symm.trans Hstop
  change roundOutput R x w = _
  rw [regionalOutcome_eq_abstract _ F]
  change (firstStopIndex R x w, R.accept x (R.hist x w (firstStopIndex R x w))) =
    (r.1.length,r.2)
  rw [HT,Hhist]
  change (r.1.length,(regionalScan (independentProgram as) x keep r.1).1) = _
  rw [Hr]

theorem seriesTester_voteMass {ι : Type} [Fintype ι] [DecidableEq ι] (keep b : Bool)
    (ts : List (Tester ι)) (P : Instance ι) (h : ∀ T ∈ ts, TraceReady T) :
    voteMass P (seriesTester keep ts) b = seriesMass keep ts P keep b := by
  classical
  let R := seriesTester keep ts
  let μ := R.μξ.prod (streamLaw P)
  let A : Set (R.Ξ × Tape ι) := {p | (roundOutput R p.1 p.2).2 = b}
  have hR := seriesTester_ready keep ts h
  have hm : MeasurableSet A := (roundOutput_measurable R hR.1 hR.2.1).snd (measurableSet_singleton b)
  change μ A = ∫⁻ p, (if (regionalOutcome (independentProgram (seriesProgram keep ts)) p.1 keep p.2).2 = b
       then 1 else 0) ∂μ
  have K (p : R.Ξ × Tape ι) :
     (if (regionalOutcome (independentProgram (seriesProgram keep ts)) p.1 keep p.2).2 = b then (1:ℝ≥0∞) else 0) =
       A.indicator (fun _ => 1) p := by
    rw [← seriesRoundOutput keep ts h]
    change (if (roundOutput R p.1 p.2).2 = b then (1:ℝ≥0∞) else 0) = _
    simp [A,Set.indicator_apply]
  simp_rw [K]
  rw [lintegral_indicator_const hm,one_mul]

theorem seriesTester_cost {ι : Type} [Fintype ι] [DecidableEq ι] (keep : Bool)
    (ts : List (Tester ι)) (P : Instance ι) (h : ∀ T ∈ ts, TraceReady T) :
    stageCost P (seriesTester keep ts) = seriesCost keep ts P keep := by
  let R := seriesTester keep ts
  let as := seriesProgram keep ts
  let μ := R.μξ.prod (streamLaw P)
  have hR := seriesTester_ready keep ts h
  change (∫⁻ p : R.Ξ × Tape ι, (R.stopTime p.1 p.2 : ℝ≥0∞) ∂μ) =
    ∫⁻ p : R.Ξ × Tape ι, ((regionalOutcome (independentProgram as) p.1 keep p.2).1 : ℝ≥0∞) ∂μ
  apply lintegral_congr
  intro p
  have E := congrArg Prod.fst (seriesRoundOutput keep ts h p.1 p.2)
  rw [stopTime_eq_firstStopIndex R p.1 p.2 (hR.2.1 _ _),ENat.toENNReal_coe]
  exact congrArg (fun n : ℕ => (n : ℝ≥0∞)) E

theorem seriesMass_prod {ι : Type} [DecidableEq ι] [Fintype ι]
    (keep : Bool) (ts : List (Tester ι)) (P : Instance ι) (h : ∀ T ∈ ts, TraceReady T) :
    seriesMass keep ts P keep keep = (ts.map fun T => voteMass P T keep).prod := by
  induction ts with
  | nil => simp [seriesMass,seriesValue_nil]
  | cons T ts ih =>
    rw [seriesMass_cons keep T ts P h,ih (fun T hT => h T (by simp [hT]))]
    rfl

theorem seriesMass_exit_cons {ι : Type} [DecidableEq ι] [Fintype ι] (keep : Bool)
    (T : Tester ι) (ts : List (Tester ι)) (P : Instance ι)
    (h : ∀ R ∈ T::ts, TraceReady R) :
    seriesMass keep (T::ts) P keep (!keep) =
      voteMass P T (!keep) + voteMass P T keep * seriesMass keep ts P keep (!keep) := by
  classical
  have hT := h T (by simp)
  have ht (R : Tester ι) (hR : R ∈ ts) := h R (by simp [hR])
  let A : Set (T.Ξ × Tape ι) := {p | (roundOutput T p.1 p.2).2 = keep}
  let B : Set (T.Ξ × Tape ι) := {p | (roundOutput T p.1 p.2).2 = !keep}
  have ho := roundOutput_measurable T hT.1 hT.2.1
  have hA : MeasurableSet A := ho.snd (measurableSet_singleton keep)
  have hB : MeasurableSet B := ho.snd (measurableSet_singleton (!keep))
  unfold seriesMass
  rw [seriesValue_cons keep T ts P keep _ h,if_pos rfl]
  let q := seriesValue keep ts P keep (fun r => if r.2 = !keep then 1 else 0)
  have E (p : T.Ξ × Tape ι) :
      seriesValue keep ts P (roundOutput T p.1 p.2).2 (fun r => if r.2 = !keep then 1 else 0) =
        B.indicator (fun _ => 1) p + A.indicator (fun _ => q) p := by
    by_cases C : (roundOutput T p.1 p.2).2 = keep
    · have D : (roundOutput T p.1 p.2).2 ≠ !keep := by
        cases keep <;> simp_all
      simp [C,D,A,B,q]
    · have D : (roundOutput T p.1 p.2).2 = !keep := by
        cases keep <;> cases H : (roundOutput T p.1 p.2).2 <;> simp_all
      rw [seriesValue_skip keep _ C ts P _ ht]
      simp [C,D,A,B]
  simp_rw [E]
  rw [lintegral_add_left (measurable_const.indicator hB),lintegral_indicator_const hB,
    lintegral_indicator_const hA,one_mul,mul_comm q]
  rfl

theorem seriesMass_exit_le_sum {ι : Type} [DecidableEq ι] [Fintype ι]
    (keep : Bool) (ts : List (Tester ι)) (P : Instance ι) (h : ∀ T ∈ ts, TraceReady T) :
    seriesMass keep ts P keep (!keep) ≤ (ts.map fun T => voteMass P T (!keep)).sum := by
  induction ts with
  | nil => cases keep <;> simp [seriesMass,seriesValue_nil]
  | cons T ts ih =>
    rw [seriesMass_exit_cons keep T ts P h,List.map_cons,List.sum_cons]
    have H := ih (fun R hR => h R (by simp [hR]))
    have M := voteMass_le_one P T (h T (by simp)) keep
    gcongr
    exact (by
      calc
        voteMass P T keep * seriesMass keep ts P keep (!keep) ≤
          1 * (ts.map fun R => voteMass P R (!keep)).sum := by gcongr
        _ = _ := one_mul _)

theorem seriesCost_le_sum {ι : Type} [DecidableEq ι] [Fintype ι]
    (keep : Bool) (ts : List (Tester ι)) (P : Instance ι) (h : ∀ T ∈ ts, TraceReady T) :
    seriesCost keep ts P keep ≤ (ts.map (stageCost P)).sum := by
  induction ts with
  | nil => simp [seriesCost,seriesValue_nil]
  | cons T ts ih =>
    rw [seriesCost_cons keep T ts P h,List.map_cons,List.sum_cons]
    have H := ih (fun R hR => h R (by simp [hR]))
    have M := voteMass_le_one P T (h T (by simp)) keep
    gcongr
    calc
      voteMass P T keep * seriesCost keep ts P keep ≤
        1 * (ts.map (stageCost P)).sum := by gcongr
      _ = _ := one_mul _

theorem seriesMass_le_each {ι : Type} [DecidableEq ι] [Fintype ι]
    (keep : Bool) (ts : List (Tester ι)) (P : Instance ι) (h : ∀ T ∈ ts, TraceReady T)
    (T : Tester ι) (hT : T ∈ ts) :
    seriesMass keep ts P keep keep ≤ voteMass P T keep := by
  induction ts with
  | nil => simp at hT
  | cons J ts ih =>
    rw [seriesMass_cons keep J ts P h]
    have H (U : Tester ι) (hU : U ∈ ts) := h U (by simp [hU])
    rcases List.mem_cons.1 hT with rfl | inTail
    · have hJ : seriesMass keep ts P keep keep ≤ 1 := by
        simpa only [seriesTester_voteMass keep keep ts P H] using
          voteMass_le_one P (seriesTester keep ts) (seriesTester_ready keep ts H) keep
      calc
        voteMass P T keep * seriesMass keep ts P keep keep ≤ voteMass P T keep * 1 := by gcongr
        _ = _ := mul_one _
    · have hJ := voteMass_le_one P J (h J (by simp)) keep
      calc
        voteMass P J keep * seriesMass keep ts P keep keep ≤
          1 * seriesMass keep ts P keep keep := by gcongr
        _ = _ := one_mul _
        _ ≤ _ := ih H inTail

end MetricMinTest

end

/- RegionalAmplifyNumbers -/
section
open scoped BigOperators
namespace MetricMinTest.Supplement
noncomputable def regionalRetryError (i : ℕ) : ℝ := (1/32)*(1/2)^i

theorem regional_retry_error_total (m : ℕ) :
    ∑ i ∈ Finset.range m, regionalRetryError i ≤ 1 / 16 := by
  unfold regionalRetryError
  rw [← Finset.mul_sum, geom_sum_eq (by norm_num : (1/2:ℝ) ≠ 1)]
  norm_num
  have H : 0 ≤ (1/2:ℝ)^m := by positivity
  linarith

theorem regional_retry_error_mem (i : ℕ) :
    regionalRetryError i ∈ Set.Ioc (0:ℝ) (1/4) := by
  have p := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) ≤ 1) (n:=i)
  refine ⟨by unfold regionalRetryError; positivity,?_⟩
  unfold regionalRetryError
  linarith

theorem regional_retry_cost_bound {H ρ : ℝ} (hH : 0 ≤ H) (hρ : 1 ≤ ρ) (i : ℕ) :
    H*(16*Real.log ρ + 15*Real.log (1/regionalRetryError i) + 1) ≤
      (54+11*(i:ℝ))*(H*(1+Real.log ρ)) := by
  have h2u : Real.log 2 ≤ 7/10 := by linarith [Real.log_two_lt_d9]
  have hlog : Real.log (1/regionalRetryError i) = (5+(i:ℝ))*Real.log 2 := by
    unfold regionalRetryError
    rw [show (1:ℝ)/((1/32)*(1/2)^i) = 2^(5+i) by
      rw [pow_add]
      norm_num
      rw [one_div_pow]
      field_simp, Real.log_pow]
    push_cast
    ring
  have hL : Real.log (1/regionalRetryError i) ≤ (5+(i:ℝ))*(7/10) := by
    rw [hlog]
    exact mul_le_mul_of_nonneg_left h2u (by positivity)
  have hhρ : 0 ≤ Real.log ρ := Real.log_nonneg hρ
  have I : 0 ≤ (i:ℝ) := by positivity
  have A : 0 ≤ (54+11*(i:ℝ)-16)*Real.log ρ := mul_nonneg (by linarith) hhρ
  calc
    _ ≤ H*((54+11*(i:ℝ))*(1+Real.log ρ)) := by
      apply mul_le_mul_of_nonneg_left _ hH
      nlinarith only [A,hL,I]
    _ = _ := by ring

theorem regional_retry_expected_factor (m : ℕ) :
    ∑ i ∈ Finset.range m, (1/32:ℝ)^i*(54+11*(i:ℝ)) ≤ 58 := by
  have P (i : ℕ) : 54+11*(i:ℝ) ≤ 54*(2:ℝ)^i := by
    induction i with
    | zero => norm_num
    | succ i ih =>
      rw [pow_succ]
      push_cast
      have I : 0 ≤ (i:ℝ) := by positivity
      linarith
  calc
    _ ≤ ∑ i ∈ Finset.range m,(1/32:ℝ)^i*(54*(2:ℝ)^i) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (P i) (by positivity)
    _ = 54*(∑ i ∈ Finset.range m,(1/16:ℝ)^i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [show (1/16:ℝ) = (1/32)*2 by norm_num,mul_pow]
      ring
    _ ≤ _ := by
      rw [geom_sum_eq (by norm_num : (1/16:ℝ) ≠ 1)]
      norm_num
      have H : 0 ≤ (1/16:ℝ)^m := by positivity
      linarith

theorem regional_base_errors {C : ℝ} (hC : 0 < C) :
    Real.exp (-3) + 1/16 ≤ (3/20:ℝ) ∧
    174*C/(1300*C) + 1/128 ≤ (3/20:ℝ) := by
  have E : (8/3:ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have EE : (16:ℝ) ≤ Real.exp 3 := by
    rw [show (3:ℝ) = (3:ℕ)*1 by norm_num,Real.exp_nat_mul]
    exact (by norm_num : (16:ℝ) ≤ (8/3)^3).trans
      (pow_le_pow_left₀ (by norm_num) E.le _)
  have H : Real.exp (-3) ≤ (1/16:ℝ) := by
    rw [Real.exp_neg,one_div]
    exact (inv_le_inv₀ (Real.exp_pos _) (by norm_num)).2 EE
  refine ⟨by linarith,?_⟩
  rw [show 174*C/(1300*C) = (174:ℝ)/1300 by field_simp [hC.ne']]
  norm_num

theorem regional_cap_totals {C L : ℝ} (hC : 1 ≤ C) (hL : (4/3:ℝ) ≤ L) :
    ((⌈1300*C⌉₊ : ℕ) : ℝ)*((⌈3*L⌉₊ : ℕ) : ℝ) ≤ 8500*C*L ∧
    174*C*((⌈3*L⌉₊ : ℕ) : ℝ) ≤ 1100*C*L := by
  have h0 : 0 ≤ C := zero_le_one.trans hC
  have hL0 : 0 ≤ L := by linarith
  have A : ((⌈1300*C⌉₊ : ℕ) : ℝ) ≤ 1301*C := by
    have H := Nat.ceil_lt_add_one (show 0 ≤ 1300*C by positivity)
    linarith
  have B : ((⌈3*L⌉₊ : ℕ) : ℝ) ≤ (15/4:ℝ)*L := by
    have H := Nat.ceil_lt_add_one (show 0 ≤ 3*L by positivity)
    linarith
  constructor
  · have H := mul_le_mul A B (Nat.cast_nonneg _) (show 0 ≤ 1301*C by positivity)
    refine H.trans ?_
    have K := mul_nonneg h0 hL0
    nlinarith only [K]
  · have H := mul_le_mul_of_nonneg_left B (show 0 ≤ 174*C by positivity)
    refine H.trans ?_
    have K := mul_nonneg h0 hL0
    nlinarith only [K]

end MetricMinTest.Supplement

end

/- RegionalSelection -/
section
open scoped BigOperators
namespace MetricMinTest.Supplement
theorem regional_retry_depth (M : ℕ) :
    ∃ n : ℕ, (M : ℝ)*(1/32)^n ≤ 1/128 := by
  by_cases h : M = 0
  · subst M; exact ⟨0,by norm_num⟩
  have hM : 0 < (M : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one
    (div_pos (by norm_num : (0:ℝ) < 1/128) hM) (by norm_num : (1/32:ℝ) < 1)
  exact ⟨n,by rw [mul_comm]; exact (le_div_iff₀ hM).1 hn.le⟩

theorem regional_no_cover_probability {α : Type} (s : Finset α) (y : α → ℝ)
    (hy : 1 ≤ ∑ a ∈ s,y a) :
    (∏ a ∈ s,Real.exp (-(3*y a))) ≤ Real.exp (-3) := by
  rw [← Real.exp_sum]
  apply Real.exp_le_exp.mpr
  rw [show (∑ a ∈ s, -(3*y a)) = -(3*∑ a ∈ s,y a) by
    simp [Finset.mul_sum]]
  linarith

theorem regional_sample_price {α : Type} (s : Finset α) (y c : α → ℝ)
    (hc : ∀ a ∈ s, 0 ≤ c a) :
    (∑ a ∈ s,(1-Real.exp (-(3*y a)))*c a) ≤ 3*(∑ a ∈ s,y a*c a) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a ha
  have H := Real.add_one_le_exp (-(3*y a))
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) (hc a ha)

end MetricMinTest.Supplement

end

/- CoverCompact -/
section
open Set
open scoped BigOperators
namespace MetricMinTest.Supplement
theorem compact_cover_minimum_rows {ι κ : Type} [Fintype ι] (a : κ → ι → ℝ)
    (w0 : ι → ℝ) (h0 : ∀ j, 0≤w0 j) (hf : ∀ i, 1≤∑ j,w0 j*a i j) :
    ∃ w : ι → ℝ, (∀ j, 0≤w j) ∧ (∀ i, 1≤∑ j,w j*a i j) ∧
      ∑ j,w j = sInf {y : ℝ | ∃ u : ι → ℝ, (∀ j, 0≤u j) ∧ (∑ j,u j)=y ∧
        ∀ i, 1≤∑ j,u j*a i j} := by
  classical
  let X := ι → ℝ
  let cost (w : X) := ∑ j,w j
  let feasible (w : X) : Prop := (∀ j, 0≤w j) ∧ ∀ i, 1≤∑ j,w j*a i j
  let F : Set X := {w | feasible w}
  let K : Set X := Icc (fun _ => 0) (fun _ => cost w0) ∩ F
  have B (w : X) (hw : ∀ j, 0≤w j) (j : ι) : w j ≤ cost w :=
    Finset.single_le_sum (fun k _ => hw k) (Finset.mem_univ j)
  have K0 : w0 ∈ K := ⟨⟨h0,B w0 h0⟩,h0,hf⟩
  have closedF : IsClosed F := by
    have E : F = (⋂ j : ι, {w : X | 0 ≤ w j}) ∩ (⋂ i : κ, {w : X | 1 ≤ ∑ j,w j*a i j}) := by
      ext w
      simp [F,feasible]
    rw [E]
    refine (isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)).inter
      (isClosed_iInter fun i => isClosed_le continuous_const ?_)
    exact continuous_finset_sum _ fun j _ => (continuous_apply j).mul continuous_const
  have compactK : IsCompact K := isCompact_Icc.inter_right closedF
  have C : Continuous cost := continuous_finset_sum _ fun j _ => continuous_apply j
  obtain ⟨v,hv,hmin⟩ := compactK.exists_isMinOn ⟨w0,K0⟩ C.continuousOn
  have v0 : ∀ j, 0≤v j := hv.2.1
  have vf : ∀ i, 1≤∑ j,v j*a i j := hv.2.2
  have LB (w : X) (hw : feasible w) : cost v ≤ cost w := by
    by_cases H : cost w ≤ cost w0
    · exact hmin ⟨⟨hw.1,fun j => (B w hw.1 j).trans H⟩,hw⟩
    · exact (hmin K0).trans (le_of_not_ge H)
  let A : Set ℝ := {y | ∃ u : X, (∀ j, 0≤u j) ∧ cost u=y ∧ ∀ i, 1≤∑ j,u j*a i j}
  have vA : cost v ∈ A := ⟨v,v0,rfl,vf⟩
  have bdd : BddBelow A := ⟨cost v, by
    rintro y ⟨u,hu,rfl,hfu⟩
    exact LB u ⟨hu,hfu⟩⟩
  refine ⟨v,v0,vf,?_⟩
  change cost v = sInf A
  exact le_antisymm (le_csInf ⟨_,vA⟩ (by rintro _ ⟨u,hu,rfl,hfu⟩; exact LB u ⟨hu,hfu⟩)) (csInf_le bdd vA)


end MetricMinTest.Supplement

end

/- CoverSteps -/
section
namespace CoverSteps
noncomputable def increments (a : ℝ) : List ℝ → List (ℝ × ℝ)
  | [] => []
  | b :: bs => (b,b-a) :: increments b bs
noncomputable def covered (t : ℝ) : List (ℝ × ℝ) → ℝ
  | [] => 0
  | q :: qs => (if q.1 ≤ t then q.2 else 0) + covered t qs
noncomputable def cost : List (ℝ × ℝ) → ℝ
  | [] => 0
  | q :: qs => q.2 / q.1 + cost qs

theorem increments_nonneg (a : ℝ) (l : List ℝ) (hs : l.Pairwise (· < ·))
    (ha : ∀ b ∈ l, a ≤ b) :
    ∀ q ∈ increments a l, 0 ≤ q.2 := by
  induction l generalizing a with
  | nil => simp [increments]
  | cons b bs ih =>
    rw [List.pairwise_cons] at hs
    intro q hq
    simp only [increments, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact sub_nonneg.mpr (ha b (by simp))
    · exact ih b hs.2 (fun t ht => (hs.1 t ht).le) q hq

theorem covered_before (a t : ℝ) (l : List ℝ) (ht : ∀ b ∈ l, t < b) :
    covered t (increments a l) = 0 := by
  induction l generalizing a with
  | nil => rfl
  | cons b bs ih =>
    have hbt : ¬ b ≤ t := not_le_of_gt (ht b (by simp))
    simp [increments, covered, hbt, ih b (fun c hc => ht c (by simp [hc]))]

theorem covered_exact (a t : ℝ) (l : List ℝ) (hs : l.Pairwise (· < ·))
    (ht : t ∈ l) : covered t (increments a l) = t-a := by
  induction l generalizing a with
  | nil => simp at ht
  | cons b bs ih =>
    rw [List.pairwise_cons] at hs
    rcases List.mem_cons.mp ht with rfl | ht
    · simp [increments, covered, covered_before t t bs (hs.1)]
    · have hbt := (hs.1 t ht).le
      simp only [increments, covered, hbt, if_true, ih b hs.2 ht]
      ring

theorem cost_tail (a G : ℝ) (l : List ℝ) (ha : 0 < a) (haG : a ≤ G)
    (hs : l.Pairwise (· < ·)) (hab : ∀ b ∈ l, a ≤ b)
    (hG : ∀ b ∈ l, b ≤ G) :
    cost (increments a l) ≤ Real.log G - Real.log a := by
  induction l generalizing a with
  | nil =>
    simp only [increments, cost]
    exact sub_nonneg.mpr (Real.log_le_log ha haG)
  | cons b bs ih =>
    rw [List.pairwise_cons] at hs
    have hbp : 0 < b := ha.trans_le (hab b (by simp))
    have hbG := hG b (by simp)
    have htail := ih b hbp hbG hs.2 (fun c hc => (hs.1 c hc).le)
      (fun c hc => hG c (by simp [hc]))
    have hstep := Real.log_le_sub_one_of_pos (div_pos ha hbp)
    rw [Real.log_div ha.ne' hbp.ne'] at hstep
    simp only [increments, cost, sub_div, div_self hbp.ne']
    linarith

theorem cost_first (b G : ℝ) (bs : List ℝ) (hb : 0 < b)
    (hs : (b :: bs).Pairwise (· < ·)) (hG : ∀ c ∈ b :: bs, c ≤ G) :
    cost (increments 0 (b :: bs)) ≤ 1 + Real.log G - Real.log b := by
  rw [List.pairwise_cons] at hs
  have hh := cost_tail b G bs hb (hG b (by simp)) hs.2 (fun c hc => (hs.1 c hc).le)
    (fun c hc => hG c (by simp [hc]))
  simp only [increments, cost, sub_zero, div_self hb.ne']
  linarith
end CoverSteps

end

/- CoverDiscrete -/
section
open scoped BigOperators
namespace CoverSteps
noncomputable def eval (f : ℝ → ℝ) : List (ℝ × ℝ) → ℝ
  | [] => 0
  | q :: qs => q.2 * f q.1 + eval f qs

theorem eval_congr {f g : ℝ → ℝ} (l : List (ℝ × ℝ))
    (h : ∀ q ∈ l, f q.1 = g q.1) : eval f l = eval g l := by
  induction l with
  | nil => rfl
  | cons q qs ih =>
    simp [eval, h q (by simp), ih (fun r hr => h r (List.mem_cons_of_mem q hr))]

theorem eval_mono (l : List (ℝ × ℝ)) {f g : ℝ → ℝ}
    (h0 : ∀ q ∈ l, 0 ≤ q.2) (h : ∀ q ∈ l, f q.1 ≤ g q.1) :
    eval f l ≤ eval g l := by
  induction l with
  | nil => exact le_rfl
  | cons q qs ih =>
    exact add_le_add (mul_le_mul_of_nonneg_left (h q (by simp)) (h0 q (by simp)))
      (ih (fun r hr => h0 r (List.mem_cons_of_mem q hr))
        (fun r hr => h r (List.mem_cons_of_mem q hr)))

theorem eval_nonneg (l : List (ℝ × ℝ)) {f : ℝ → ℝ}
    (h0 : ∀ q ∈ l, 0 ≤ q.2) (hf : ∀ q ∈ l, 0 ≤ f q.1) : 0 ≤ eval f l := by
  induction l with
  | nil => exact le_rfl
  | cons q qs ih =>
    exact add_nonneg (mul_nonneg (h0 q (by simp)) (hf q (by simp)))
      (ih (fun r hr => h0 r (List.mem_cons_of_mem q hr))
        (fun r hr => hf r (List.mem_cons_of_mem q hr)))

theorem eval_covered (t : ℝ) (l : List (ℝ × ℝ)) :
    eval (fun a => if a ≤ t then 1 else 0) l = covered t l := by
  induction l with
  | nil => rfl
  | cons q qs ih =>
    simp only [eval, covered, ih]
    split <;> simp_all

theorem eval_cost (l : List (ℝ × ℝ)) :
    eval (fun a => a⁻¹) l = cost l := by
  induction l with
  | nil => rfl
  | cons q qs ih => simp [eval, cost, ih, div_eq_mul_inv]

theorem increment_mem {a : ℝ} {l : List ℝ} {q : ℝ × ℝ}
    (h : q ∈ increments a l) : q.1 ∈ l := by
  induction l generalizing a with
  | nil => simp [increments] at h
  | cons b bs ih =>
    simp only [increments, List.mem_cons] at h
    rcases h with rfl | h
    · simp
    · exact List.mem_cons_of_mem _ (ih h)

noncomputable def aggregate {ι : Type} [DecidableEq ι] (choose : ℝ → ι)
    (l : List (ℝ × ℝ)) (i : ι) : ℝ := eval (fun x => if choose x = i then 1 else 0) l

theorem sum_aggregate {ι : Type} [DecidableEq ι] [Fintype ι] (choose : ℝ → ι)
    (l : List (ℝ × ℝ)) (v : ι → ℝ) :
    ∑ i, aggregate choose l i * v i = eval (v ∘ choose) l := by
  induction l with
  | nil => simp [aggregate,eval]
  | cons q qs ih =>
    simp only [aggregate,eval, add_mul,Finset.sum_add_distrib, Function.comp_apply] at *
    rw [ih]
    simp only [mul_assoc, ← Finset.mul_sum]
    congr 1
    simp [ite_mul, Finset.sum_ite_eq']



theorem one_center {ι : Type} [Fintype ι] [DecidableEq ι] (a : ι → ℝ)
    {b G : ℝ} (hb : 0 < b) (hG : ∀ i, a i ≤ G) (hsrc : ∃ i, b ≤ a i) :
    ∃ v : ι → ℝ, (∀ i, 0 ≤ v i) ∧ (∀ i, a i < b → v i = 0) ∧
    (∀ i, b ≤ a i → ∑ k, v k * (if a k ≤ a i then 1 else 0) = a i) ∧
    ∑ k, v k * (a k)⁻¹ ≤ 1 + Real.log G - Real.log b := by
  classical
  let S := (Finset.univ.filter (fun i => b ≤ a i)).image a
  let l := S.sort (· ≤ ·)
  have hl (x : ℝ) : x ∈ l ↔ ∃ i, b ≤ a i ∧ a i = x := by simp [l,S]
  have hls : l.Pairwise (· < ·) := (Finset.sortedLT_sort S).pairwise
  have hn : l ≠ [] := by
    obtain ⟨i,hi⟩ := hsrc
    have := (hl (a i)).2 ⟨i,hi,rfl⟩
    exact fun e => by simp [e] at this
  let choose (x : ℝ) : ι := if h : x ∈ l then Classical.choose ((hl x).1 h)
    else Classical.choose hsrc
  have hc {x : ℝ} (h : x ∈ l) : b ≤ a (choose x) ∧ a (choose x) = x := by
    dsimp [choose]
    rw [dif_pos h]
    exact Classical.choose_spec ((hl x).1 h)
  let L := increments 0 l
  have h0 : ∀ q ∈ L, 0 ≤ q.2 :=
    increments_nonneg 0 l hls (fun x hx => hb.le.trans (by
      obtain ⟨i,hi,rfl⟩ := (hl x).1 hx
      exact hi))
  have hk (q : ℝ × ℝ) (hq : q ∈ L) := hc (increment_mem hq)
  refine ⟨aggregate choose L, fun i => eval_nonneg L h0 (fun q hq => by split <;> norm_num),
    ?_,?_,?_⟩
  · intro i hi
    have E : aggregate choose L i = eval (fun _ => 0) L := by
      apply eval_congr
      intro q hq
      have hh := (hk q hq).1
      have H : choose q.1 ≠ i := fun e => (not_le_of_gt hi) (e ▸ hh)
      simp [H]
    rw [E]
    generalize L = ll
    induction ll with
    | nil => rfl
    | cons q qs ih => simp [eval, ih]
  · intro i hi
    rw [sum_aggregate]
    calc
      _ = eval (fun x => if x ≤ a i then 1 else 0) L := by
        apply eval_congr
        intro q hq
        simp [(hk q hq).2]
      _ = a i := by
        rw [eval_covered]
        simpa [L] using covered_exact 0 (a i) l hls ((hl (a i)).2 ⟨i,hi,rfl⟩)
  · rw [sum_aggregate]
    calc
      _ = cost L := by
        rw [← eval_cost]
        apply eval_congr
        intro q hq
        simp [(hk q hq).2]
      _ ≤ 1 + Real.log G - Real.log b := by
        generalize he : l = ll
        cases ll with
        | nil => exact (hn he).elim
        | cons x xs =>
          have hx : x ∈ l := by simp [he]
          obtain ⟨i,hi,hei⟩ := (hl x).1 hx
          have hbx : b ≤ x := hei ▸ hi
          have hG' (y : ℝ) (hy : y ∈ x :: xs) : y ≤ G := by
            obtain ⟨j,_,rfl⟩ := (hl y).1 (he ▸ hy)
            exact hG j
          have H := cost_first x G xs (hb.trans_le hbx) (he ▸ hls) hG'
          change cost (increments 0 l) ≤ _
          rw [he]
          exact H.trans (sub_le_sub_left (Real.log_le_log hb hbx) _)

end CoverSteps

end

/- CoverConversion -/
section
open scoped BigOperators
namespace MetricMinTest.Supplement
noncomputable def gap {ι : Type} (d : ι → ι → ℝ) (γ : ℝ) (j i : ι) :=
  (max (γ - d j i) 0)^2

theorem info_attains {ι : Type} [Fintype ι] (d : ι → ι → ℝ) (γ : ℝ)
    (hγ : 0 < γ) (hd : IsPseudometric d) :
    ∃ w : ι → ℝ, (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = infoWorkload d γ ∧
      ∀ i, 1 ≤ ∑ j, w j * gap d γ j i := by
  classical
  have H (i : ι) : 1 ≤ ∑ j, (γ^2)⁻¹ * gap d γ j i := by
    have X : (γ^2)⁻¹ * gap d γ i i = 1 := by
      simp [gap,hd.1,hγ.le,hγ.ne']
    rw [← X]
    exact Finset.single_le_sum (f := fun j => (γ^2)⁻¹ * gap d γ j i)
      (fun j _ => by unfold gap; positivity) (Finset.mem_univ _)
  have E (w : ι → ℝ) (i : ι) :
      ∑ j,w j * gap d γ j i = ∑ j, w j*(max (γ-d i j) 0)^2 := by
    simp only [gap]
    exact Finset.sum_congr rfl fun j _ => by rw [hd.2.1 j i]
  obtain ⟨w, hw, hf, he⟩ := compact_cover_minimum_rows (fun i j => gap d γ j i)
    (fun _ => (γ^2)⁻¹) (fun _ => by positivity) H
  refine ⟨w,hw,?_,hf⟩
  rw [he]
  unfold infoWorkload
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq,E]

theorem gap_le_gamma_sq {ι : Type} {d : ι → ι → ℝ} (hd : IsPseudometric d)
    {γ : ℝ} (hγ : 0 ≤ γ) (i j : ι) : gap d γ i j ≤ γ^2 := by
  have hn := hd.2.2 i j i
  rw [hd.1 i,hd.2.1 j i] at hn
  unfold gap
  have H : max (γ - d i j) 0 ≤ γ := max_le (by linarith) hγ
  exact pow_le_pow_left₀ (le_max_right _ _) H _

theorem cert_cost_bddBelow {ι : Type} [Fintype ι] (d : ι → ι → ℝ) (γ : ℝ) :
    BddBelow {C : ℝ | ∃ y : ι × ι → ℝ, (∀ p, 0 ≤ y p) ∧
    (∑ p ∈ Finset.univ.filter (fun p : ι × ι => d p.1 p.2 < γ),
      y p * ((γ - d p.1 p.2) ^ 2)⁻¹) = C ∧
    ∀ i, 1 ≤ ∑ p ∈ Finset.univ.filter (fun p : ι × ι =>
      d p.1 p.2 < γ ∧ d i p.1 ≤ d p.1 p.2), y p} := by
  classical
  refine ⟨0, ?_⟩
  rintro C ⟨y,hy,rfl,_⟩
  exact Finset.sum_nonneg fun p _ => mul_nonneg (hy p) (by positivity)

theorem cert_le_candidate {ι : Type} [Fintype ι] {d : ι → ι → ℝ} {γ : ℝ}
    (y : ι × ι → ℝ) (hy : ∀ p, 0 ≤ y p)
    (hc : ∀ i, 1 ≤ ∑ p ∈ Finset.univ.filter (fun p : ι × ι =>
      d p.1 p.2 < γ ∧ d i p.1 ≤ d p.1 p.2), y p) :
    certWorkload d γ ≤ ∑ p ∈ Finset.univ.filter (fun p : ι × ι => d p.1 p.2 < γ),
      y p * ((γ - d p.1 p.2) ^ 2)⁻¹ := by
  classical
  exact csInf_le (cert_cost_bddBelow d γ) ⟨y,hy,rfl,hc⟩

theorem cutoff_retains {ι : Type} [Fintype ι] (w a : ι → ℝ) {H b : ℝ}
    (hw : ∀ j, 0 ≤ w j) (hH : ∑ j, w j = H) (hba : b*H = 1/2)
    (hf : 1 ≤ ∑ j, w j * a j) :
    1 ≤ ∑ j, if b ≤ a j then 2 * w j * a j else 0 := by
  classical
  have hb (j : ι) : w j * a j ≤
      (if b ≤ a j then 2*w j*a j else 0)/2 + w j*b := by
    by_cases h : b ≤ a j
    · have hp : 0 ≤ w j*b := by
        by_cases H0 : 0 ≤ b
        · exact mul_nonneg (hw j) H0
        · have hs : 0 ≤ H := hH ▸ Finset.sum_nonneg fun k _ => hw k
          have hd : b*H ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge H0) hs
          linarith
      simp only [h,if_true]
      linarith
    · have hd := mul_le_mul_of_nonneg_left (le_of_not_ge h) (hw j)
      simpa [h] using hd
  have Hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hb j)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div, hH, mul_comm H b, hba] at Hs
  linarith

theorem log_conversion {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (d : ι → ι → ℝ) (hd : IsPseudometric d) {γ : ℝ} (hγ : 0 < γ) :
    certWorkload d γ ≤
      (2 + 2 * Real.log (2 * γ^2 * infoWorkload d γ)) * infoWorkload d γ := by
  classical
  let H := infoWorkload d γ
  let G := γ^2
  obtain ⟨w, hw, hs, hf⟩ := info_attains d γ hγ hd
  have hG : 0 < G := by dsimp [G]; positivity
  have hsq (j i : ι) : gap d γ j i ≤ G := gap_le_gamma_sq hd hγ.le j i
  have Ho : 1 ≤ G*H := by
    calc
      1 ≤ ∑ j, w j*gap d γ j (Classical.arbitrary ι) := hf _
      _ ≤ ∑ j, w j*G := Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hsq j _) (hw j)
      _ = G*H := by rw [← Finset.sum_mul,hs,mul_comm]
  have hHp : 0 < H := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos hG.le h
    linarith
  let b := (2*H)⁻¹
  have hb : 0 < b := by dsimp [b]; positivity
  have hbG : b ≤ G := by
    apply (inv_le_iff_one_le_mul₀ (show 0 < 2*H by positivity)).2
    nlinarith
  have hbH : b*H = 1/2 := by
    dsimp [b]
    field_simp [hHp.ne']
  have diag (j : ι) : gap d γ j j = G := by simp [gap,G,hd.1,hγ.le]
  choose v hv hv0 hvc hcost using fun j : ι =>
    CoverSteps.one_center (gap d γ j) hb (hsq j) ⟨j,by rw [diag]; exact hbG⟩
  let y (p : ι × ι) := 2*w p.1*v p.1 p.2
  have gap_cost (j k : ι) (h : d j k < γ) :
      gap d γ j k = (γ-d j k)^2 := by simp [gap, (sub_pos.mpr h).le]
  have zero_out (j k : ι) (h : ¬ d j k < γ) : v j k = 0 := by
    apply hv0
    simpa [gap,max_eq_right (sub_nonpos.mpr (le_of_not_gt h))] using hb
  have visible (i j k : ι) (hk : d j k < γ) :
      d i j ≤ d j k ↔ gap d γ j k ≤ gap d γ j i := by
    rw [gap_cost j k hk]
    by_cases hi : d j i < γ
    · rw [gap_cost j i hi, hd.2.1 i j]
      constructor
      · intro hh
        exact pow_le_pow_left₀ (sub_pos.mpr hk).le (by linarith) _
      · intro hh
        by_contra! h
        have K := pow_lt_pow_left₀ (show γ - d j i < γ - d j k by linarith)
          (sub_pos.mpr hi).le (by decide : 2 ≠ 0)
        exact (not_lt_of_ge hh) K
    · simp [gap,max_eq_right (sub_nonpos.mpr (le_of_not_gt hi))]
      constructor
      · intro hh
        rw [hd.2.1 i j] at hh
        exact (hi (hh.trans_lt hk)).elim
      · intro hh
        have pp : 0 < (γ - d j k)^2 := pow_pos (sub_pos.mpr hk) _
        exact ((sub_pos.mpr hk).ne' hh).elim
  have cover (i : ι) : 1 ≤ ∑ p ∈ Finset.univ.filter (fun p : ι × ι =>
        d p.1 p.2 < γ ∧ d i p.1 ≤ d p.1 p.2), y p := by
    rw [Finset.sum_filter,Fintype.sum_prod_type]
    have eq (j : ι) : (∑ k, if d j k < γ ∧ d i j ≤ d j k then y (j,k) else 0) =
        2*w j*(∑ k, v j k * (if gap d γ j k ≤ gap d γ j i then 1 else 0)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      by_cases hk : d j k < γ
      · by_cases hi : d i j ≤ d j k <;> simp [y,hk,hi, ←visible i j k hk]
      · simp [y,hk,zero_out j k hk]
    simp_rw [eq]
    refine (cutoff_retains w (fun j => gap d γ j i) hw hs hbH (hf i)).trans ?_
    apply Finset.sum_le_sum
    intro j _
    by_cases hi : b ≤ gap d γ j i
    · rw [if_pos hi,hvc j i hi]
    · rw [if_neg hi]
      exact mul_nonneg (mul_nonneg (by norm_num) (hw j)) (Finset.sum_nonneg (fun k _ =>
        mul_nonneg (hv j k) (by split <;> norm_num)))
  have eqcost :
      (∑ p ∈ Finset.univ.filter (fun p : ι × ι => d p.1 p.2 < γ),
        y p * ((γ-d p.1 p.2)^2)⁻¹) =
      ∑ j, (2*w j) * ∑ k, v j k*(gap d γ j k)⁻¹ := by
    rw [Finset.sum_filter,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : d j k < γ
    · simp [hk,y,gap_cost j k hk,mul_assoc]
    · simp [hk,zero_out j k hk]
  calc
    certWorkload d γ ≤ _ := cert_le_candidate y (fun p => mul_nonneg (mul_nonneg (by norm_num) (hw p.1)) (hv p.1 p.2)) cover
    _ = _ := eqcost
    _ ≤ ∑ j, 2*w j*(1+Real.log G-Real.log b) :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hcost j) (mul_nonneg (by norm_num) (hw j))
    _ = (2+2*Real.log (2*γ^2*infoWorkload d γ))*infoWorkload d γ := by
      rw [show (∑ j, 2*w j*(1+Real.log G-Real.log b)) =
        2*(∑ j,w j)*(1+Real.log G-Real.log b) by rw [← Finset.sum_mul, ← Finset.mul_sum],hs]
      have hB : 0 < 2*H := by positivity
      have eqarg : 2*γ^2*infoWorkload d γ = G*(2*H) := by dsimp [G,H]; ring
      rw [eqarg, Real.log_mul hG.ne' hB.ne']
      simp only [b, Real.log_inv]
      ring
end MetricMinTest.Supplement

end

/- CoverAttained -/
section
open Set
open scoped BigOperators
namespace MetricMinTest.Supplement
noncomputable def coverCoeff {ι : Type} (d : ι → ι → ℝ) (γ : ℝ) (i : ι) (q : ι × ι) : ℝ :=
  if d q.1 q.2 < γ ∧ d i q.1 ≤ d q.1 q.2 then (γ - d q.1 q.2)^2 else 0
noncomputable def coverMass {ι : Type} (d : ι → ι → ℝ) (γ : ℝ) (z : ι × ι → ℝ) (q : ι × ι) : ℝ :=
  if d q.1 q.2 < γ then z q * (γ - d q.1 q.2)^2 else 0
noncomputable def coverPrice {ι : Type} (d : ι → ι → ℝ) (γ : ℝ) (y : ι × ι → ℝ) (q : ι × ι) : ℝ :=
  if d q.1 q.2 < γ then y q * ((γ - d q.1 q.2)^2)⁻¹ else 0

theorem coverMass_rows {ι : Type} [Fintype ι] (d : ι → ι → ℝ) (γ : ℝ)
    (z : ι × ι → ℝ) (i : ι) :
    (∑ q, z q * coverCoeff d γ i q) =
      ∑ q ∈ Finset.univ.filter (fun q : ι × ι => d q.1 q.2 < γ ∧ d i q.1 ≤ d q.1 q.2),
        coverMass d γ z q := by
  classical
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro q _
  by_cases h : d q.1 q.2 < γ ∧ d i q.1 ≤ d q.1 q.2
  · simp [coverCoeff,coverMass,h,h.1]
  · simp [coverCoeff,h]

theorem coverPrice_rows {ι : Type} [Fintype ι] (d : ι → ι → ℝ) (γ : ℝ)
    (y : ι × ι → ℝ) (i : ι) :
    (∑ q, coverPrice d γ y q * coverCoeff d γ i q) =
      ∑ q ∈ Finset.univ.filter (fun q : ι × ι => d q.1 q.2 < γ ∧ d i q.1 ≤ d q.1 q.2),
        y q := by
  classical
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro q _
  by_cases h : d q.1 q.2 < γ ∧ d i q.1 ≤ d q.1 q.2
  · simp [coverCoeff,coverPrice,h,h.1,mul_assoc,(sub_pos.mpr h.1).ne']
  · simp [coverCoeff,h]

theorem cover_attains {ι : Type} [Fintype ι] (d : ι → ι → ℝ)
    (hd : IsPseudometric d) {γ : ℝ} (hγ : 0 < γ) :
    ∃ y : ι × ι → ℝ, IsBallCover d γ y ∧
      ballCoverCost d γ y = certWorkload d γ := by
  classical
  let z₀ (_ : ι × ι) := (γ^2)⁻¹
  have hf (i : ι) : 1 ≤ ∑ q, z₀ q * coverCoeff d γ i q := by
    have H : z₀ (i,i) * coverCoeff d γ i (i,i) = 1 := by
      simp [coverCoeff,z₀,hd.1,hγ,hγ.ne']
    rw [← H]
    exact Finset.single_le_sum (f := fun q => z₀ q * coverCoeff d γ i q)
      (fun q _ => by unfold coverCoeff z₀; split <;> positivity) (Finset.mem_univ _)
  obtain ⟨z,hz,hf,hm⟩ := compact_cover_minimum_rows (coverCoeff d γ) z₀
    (by intro; dsimp [z₀]; positivity) hf
  let y := coverMass d γ z
  have hy : IsBallCover d γ y := by
    refine ⟨?_,?_⟩
    · intro q
      unfold y coverMass
      split
      · exact mul_nonneg (hz q) (sq_nonneg _)
      · exact le_rfl
    · intro i
      rw [← coverMass_rows d γ z i]
      exact hf i
  have zcost (u : ι × ι → ℝ) (hu : ∀ q, 0 ≤ u q) :
      ballCoverCost d γ (coverMass d γ u) ≤ ∑ q,u q := by
    unfold ballCoverCost
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum ?_
    intro q _
    by_cases h : d q.1 q.2 < γ
    · simp [coverMass,h,mul_assoc,(sub_pos.mpr h).ne']
    · simpa [h] using hu q
  let A : Set ℝ := {v | ∃ u : ι × ι → ℝ, (∀ q, 0 ≤ u q) ∧ (∑ q,u q)=v ∧
        ∀ i, 1 ≤ ∑ q,u q * coverCoeff d γ i q}
  have zA : (∑ q,z q) ∈ A := ⟨z,hz,rfl,hf⟩
  have hB : BddBelow A := by
    refine ⟨0,?_⟩
    intro x hx
    obtain ⟨u,hu,rfl,_⟩ := hx
    exact Finset.sum_nonneg fun q _ => hu q
  have FLB : ∑ q,z q ≤ certWorkload d γ := by
    unfold certWorkload
    apply le_csInf
    · exact ⟨ballCoverCost d γ y, y,hy.1,rfl,hy.2⟩
    · rintro C ⟨u,hu,rfl,hcov⟩
      change ∑ q,z q ≤ ballCoverCost d γ u
      rw [show ballCoverCost d γ u = ∑ q, coverPrice d γ u q by
        unfold ballCoverCost coverPrice; exact Finset.sum_filter _ _]
      rw [hm]
      exact csInf_le hB ⟨coverPrice d γ u, (fun q => by
        unfold coverPrice
        split
        · exact mul_nonneg (hu q) (by positivity)
        · exact le_rfl),rfl,fun i => (coverPrice_rows d γ u i).symm ▸ hcov i⟩
  exact ⟨y,hy,le_antisymm ((zcost z hz).trans FLB) (cert_le_candidate y hy.1 hy.2)⟩

theorem information_le_certificate {ι : Type} [Fintype ι] (d : ι → ι → ℝ)
    (hd : IsPseudometric d) {γ : ℝ} (hγ : 0 < γ) :
    infoWorkload d γ ≤ certWorkload d γ := by
  classical
  obtain ⟨y,hy,he⟩ := cover_attains d hd hγ
  let w (j : ι) := ∑ k, coverPrice d γ y (j,k)
  have w0 (j : ι) : 0 ≤ w j := by
    apply Finset.sum_nonneg
    intro k _
    unfold coverPrice
    split
    · exact mul_nonneg (hy.1 _) (by positivity)
    · exact le_rfl
  have hcost : ∑ j,w j = certWorkload d γ := by
    rw [← he]
    unfold ballCoverCost
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    rfl
  have hrows (i : ι) : 1 ≤ ∑ j,w j*(max (γ-d i j) 0)^2 := by
    have H := hy.2 i
    rw [← coverPrice_rows d γ y i, Fintype.sum_prod_type] at H
    refine H.trans ?_
    apply Finset.sum_le_sum
    intro j _
    unfold w
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro k _
    apply mul_le_mul_of_nonneg_left
    · unfold coverCoeff
      split
      next h =>
        refine pow_le_pow_left₀ (sub_pos.mpr h.1).le ?_ _
        exact le_trans (by linarith [h.2]) (le_max_left _ _)
      · positivity
    · unfold coverPrice
      split
      · exact mul_nonneg (hy.1 _) (by positivity)
      · exact le_rfl
  unfold infoWorkload
  refine csInf_le ⟨0,?_⟩ ⟨w,w0,hcost,hrows⟩
  rintro a ⟨x,hx,rfl,_⟩
  exact Finset.sum_nonneg fun j _ => hx j
end MetricMinTest.Supplement

end

/- RegionalCosts -/
section
open Set
open scoped BigOperators
namespace MetricMinTest.Supplement
open Classical in


theorem regionWorkload_cost_conditions {ι : Type} [Fintype ι]
    (d : ι → ι → ℝ) (γ r : ℝ) (Z : Finset ι) (hZ : Z.Nonempty) (hη : r < γ)
    (hdiag : ∀ i, d i i = 0) (hnonneg : ∀ i j, 0 ≤ d i j) :
    0 < regionWorkload d γ Z r ∧ 1 ≤ regionWorkload d γ Z r * (γ-r)^2 ∧
      1 ≤ regionRatio d γ Z r := by
  let η := γ-r
  have he : 0 < η := sub_pos.mpr hη
  have hs : 0 < η^2 := by positivity
  let R : Set ℝ := {W : ℝ | ∃ w : ι → ℝ, (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = W ∧
    ∀ z ∈ Z, 1 ≤ ∑ j, w j * (max (η-d z j) 0)^2}
  let H := sInf R
  let v (j : ι) := if j ∈ Z then (η^2)⁻¹ else 0
  have hv (j) : 0 ≤ v j := by unfold v; split <;> positivity
  have hvs : ∑ j, v j = (Z.card : ℝ)*(η^2)⁻¹ := by
    unfold v
    rw [← Finset.sum_filter, Finset.filter_univ_mem, Finset.sum_const, nsmul_eq_mul]
  have hfeas : (Z.card : ℝ)*(η^2)⁻¹ ∈ R := by
    refine ⟨v,hv,hvs,fun z hz => ?_⟩
    have hterm : v z * (max (η-d z z) 0)^2 = 1 := by
      rw [hdiag, sub_zero, max_eq_left he.le]
      dsimp [v]
      rw [if_pos hz]
      exact inv_mul_cancel₀ hs.ne'
    rw [← hterm]
    exact Finset.single_le_sum (f := fun j => v j * (max (η-d z j) 0)^2)
      (fun j _ => mul_nonneg (hv j) (sq_nonneg _)) (Finset.mem_univ z)
  have hlo : ∀ W ∈ R, (η^2)⁻¹ ≤ W := by
    rintro W ⟨w,hw,hwW,hf⟩
    obtain ⟨z,hz⟩ := hZ
    have hsum : (∑ j, w j * (max (η-d z j) 0)^2) ≤ W*η^2 := by
      rw [← hwW, Finset.sum_mul]
      apply Finset.sum_le_sum
      intro j _
      apply mul_le_mul_of_nonneg_left _ (hw j)
      have hh : max (η-d z j) 0 ≤ η := max_le (by linarith [hnonneg z j]) he.le
      exact pow_le_pow_left₀ (le_max_right _ _) hh 2
    simpa only [one_div] using (div_le_iff₀ hs).mpr ((hf z hz).trans hsum)
  have Hmin : (η^2)⁻¹ ≤ H := le_csInf ⟨_,hfeas⟩ hlo
  have Hmax : H ≤ (Z.card : ℝ)*(η^2)⁻¹ := csInf_le ⟨_,hlo⟩ hfeas
  have Hpos : 0 < H := (inv_pos.mpr hs).trans_le Hmin
  change 0 < H ∧ 1 ≤ H*η^2 ∧ 1 ≤ (Z.card : ℝ)*(η^2)⁻¹/H
  refine ⟨Hpos,(div_le_iff₀ hs).mp (by simpa only [one_div] using Hmin), (le_div_iff₀ Hpos).mpr ?_⟩
  simpa only [one_mul] using Hmax




theorem regionWorkload_attained {ι : Type} [Fintype ι] (d : ι → ι → ℝ) (γ r : ℝ)
    (Z : Finset ι) (hdiag : ∀ i, d i i = 0) (hη : r < γ) :
    ∃ w : ι → ℝ, (∀ j, 0 ≤ w j) ∧ (∑ j,w j) = regionWorkload d γ Z r ∧
      ∀ z ∈ Z, 1 ≤ ∑ j,w j*(max (γ-r-d z j) 0)^2 := by
  classical
  let η := γ-r
  have he : 0 < η := sub_pos.mpr hη
  let A (z : Z) (j : ι) := (max (η-d z.1 j) 0)^2
  let w₀ (_ : ι) := (η^2)⁻¹
  have hw (j) : 0 ≤ w₀ j := by unfold w₀; positivity
  have hfeas (z : Z) : 1 ≤ ∑ j, w₀ j * A z j := by
    have hz : w₀ z.1 * A z z.1 = 1 := by
      unfold w₀ A
      rw [hdiag, sub_zero, max_eq_left he.le, inv_mul_cancel₀ (pow_ne_zero _ he.ne')]
    rw [← hz]
    exact Finset.single_le_sum (f := fun j => w₀ j * A z j)
      (fun j _ => mul_nonneg (hw j) (sq_nonneg _)) (Finset.mem_univ _)
  obtain ⟨w,hw,hf,hm⟩ := compact_cover_minimum_rows A w₀ hw hfeas
  refine ⟨w,hw,?_,fun z hz => hf ⟨z,hz⟩⟩
  rw [hm]
  unfold regionWorkload
  congr 1
  ext W
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨v,h0,hs,h⟩
    exact ⟨v,h0,hs,fun z hz => h ⟨z,hz⟩⟩
  · rintro ⟨v,h0,hs,h⟩
    exact ⟨v,h0,hs,fun z => h z.1 z.2⟩

theorem pseudo_nonnegative {ι : Type} {d : ι → ι → ℝ} (hd : IsPseudometric d) (i j : ι) :
    0 ≤ d i j := by
  have H := hd.2.2 i j i
  rw [hd.1 i,hd.2.1 j i] at H
  linarith

theorem regionWorkload_radius_mono {ι : Type} [Fintype ι] (d : ι → ι → ℝ)
    (hd : IsPseudometric d) (γ : ℝ) (Z : Finset ι) {r s : ℝ} (hrs : r ≤ s) (hs : s < γ) :
    regionWorkload d γ Z r ≤ regionWorkload d γ Z s := by
  classical
  obtain ⟨w,hw,hws,hf⟩ := regionWorkload_attained d γ s Z hd.1 hs
  unfold regionWorkload
  refine csInf_le ⟨0,?_⟩ ⟨w,hw,hws,?_⟩
  · rintro B ⟨v,hv,rfl,_⟩; exact Finset.sum_nonneg fun j _ => hv j
  · intro z hz
    refine (hf z hz).trans (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hw j))
    refine pow_le_pow_left₀ (le_max_right _ _) ?_ _
    exact max_le_max (by linarith) le_rfl

theorem log_cost_mono {h₁ h₂ M₁ M₂ : ℝ} (h₁p : 0 < h₁) (h12 : h₁ ≤ h₂)
    (M12 : M₁ ≤ M₂) (h1M : h₁ ≤ M₁) (h2M : h₂ ≤ M₂) :
    h₁ * (1 + Real.log (M₁/h₁)) ≤ h₂ * (1 + Real.log (M₂/h₂)) := by
  have h₂p := h₁p.trans_le h12
  have M₁p := h₁p.trans_le h1M
  have M₂p := h₂p.trans_le h2M
  have P : 0 ≤ Real.log (M₂/h₂) := Real.log_nonneg ((one_le_div h₂p).2 h2M)
  calc
    _ ≤ h₁ * (1 + Real.log (M₂/h₁)) := by
      apply mul_le_mul_of_nonneg_left _ h₁p.le
      have H := Real.log_le_log (div_pos M₁p h₁p) ((div_le_div_iff_of_pos_right h₁p).2 M12)
      linarith
    _ ≤ _ := by
      have L := Real.log_le_sub_one_of_pos (div_pos h₂p h₁p)
      have I := mul_le_mul_of_nonneg_left L h₁p.le
      rw [mul_sub, mul_one, show h₁*(h₂/h₁)=h₂ by field_simp [h₁p.ne']] at I
      rw [Real.log_div h₂p.ne' h₁p.ne'] at I
      rw [Real.log_div M₂p.ne' h₂p.ne'] at P
      rw [Real.log_div M₂p.ne' h₁p.ne',Real.log_div M₂p.ne' h₂p.ne']
      have A := mul_nonneg (sub_nonneg.mpr h12) P
      nlinarith only [I,A]

theorem regionCost_ge_workload {ι : Type} [Fintype ι] (d : ι → ι → ℝ)
    (hd : IsPseudometric d) (γ : ℝ) (Z : Finset ι) (hZ : Z.Nonempty) {r : ℝ} (hr : r < γ) :
    0 < regionWorkload d γ Z r ∧ regionWorkload d γ Z r ≤ regionCost d γ Z r := by
  obtain ⟨hpos, _, hρ⟩ := regionWorkload_cost_conditions d γ r Z hZ hr hd.1 (pseudo_nonnegative hd)
  refine ⟨hpos,?_⟩
  unfold regionCost
  have H := mul_nonneg hpos.le (Real.log_nonneg hρ)
  nlinarith only [H]

theorem regionCost_radius_mono {ι : Type} [Fintype ι] (d : ι → ι → ℝ)
    (hd : IsPseudometric d) (γ : ℝ) (Z : Finset ι) (hZ : Z.Nonempty)
    {r s : ℝ} (hrs : r ≤ s) (hs : s < γ) :
    regionCost d γ Z r ≤ regionCost d γ Z s := by
  have hr := hrs.trans_lt hs
  have hp := regionWorkload_cost_conditions d γ r Z hZ hr hd.1 (pseudo_nonnegative hd)
  have hq := regionWorkload_cost_conditions d γ s Z hZ hs hd.1 (pseudo_nonnegative hd)
  unfold regionCost regionRatio
  refine log_cost_mono hp.1 (regionWorkload_radius_mono d hd γ Z hrs hs) ?_ ?_ ?_
  · apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have hpow : (γ-s)^2 ≤ (γ-r)^2 :=
      pow_le_pow_left₀ (sub_pos.mpr hs).le (sub_le_sub_left hrs γ) _
    exact (inv_le_inv₀ (pow_pos (sub_pos.mpr hr) _) (pow_pos (sub_pos.mpr hs) _)).2 hpow
  · simpa only [one_mul] using (le_div_iff₀ hp.1).1 hp.2.2
  · simpa only [one_mul] using (le_div_iff₀ hq.1).1 hq.2.2

theorem singleton_region_workload {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → ι → ℝ)
    (hd : IsPseudometric d) (γ : ℝ) (i : ι) {r : ℝ} (hr : r < γ) :
    regionWorkload d γ {i} r = ((γ-r)^2)⁻¹ := by
  obtain ⟨hpos, hlo, hhi⟩ := regionWorkload_cost_conditions d γ r {i} (by simp) hr hd.1
    (pseudo_nonnegative hd)
  have H : 0 < (γ-r)^2 := pow_pos (sub_pos.mpr hr) _
  apply le_antisymm
  · have K : 1 ≤ ((γ-r)^2)⁻¹ / regionWorkload d γ {i} r := by simpa [regionRatio] using hhi
    simpa only [one_mul] using (le_div_iff₀ hpos).1 K
  · simpa only [one_div] using (div_le_iff₀ H).2 hlo

theorem singleton_region_cost {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → ι → ℝ)
    (hd : IsPseudometric d) (γ : ℝ) (i : ι) {r : ℝ} (hr : r < γ) :
    regionCost d γ {i} r = ((γ-r)^2)⁻¹ := by
  simp [regionCost,regionRatio,singleton_region_workload d hd γ i hr, (sub_pos.mpr hr).ne']

end MetricMinTest.Supplement

end

/- RegionalLocalTrace -/
section
open MeasureTheory
namespace MetricMinTest.Supplement

theorem twoPhase_hasBorelTrace {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (d : ι → ι → ℝ) (γ δ : ℝ) (Z : Finset ι) (r : ℝ)
    (w : ι → ℝ) (ord : List ι) :
    (twoPhase d γ δ Z r w ord).HasBorelTrace := by
  classical
  intro Ω _ ξ ω hmξ hmω slots
  let h (p : Ω) := slottedTrace (ω p) slots
  let L' : ℝ := Real.log (2 / δ)
  let T1 : ℕ := ⌈(8 * L' + 16 * Real.log (regionRatio d γ Z r)) * regionWorkload d γ Z r⌉₊
  let H := slots.length
  let score (z j : ι) (x : ℝ) :=
    max (γ - r - d z j) 0 * (x - r - d z j) - (max (γ - r - d z j) 0)^2 / 2
  let stat (z : ι) (h : List (ι × ℝ)) (t : ℕ) :=
    ((h.take t).map (fun p => score z p.1 p.2)).sum
  let pass (p : Ω) (z : ι) := decide (z ∈ Z ∧ ∀ t ≤ T1, stat z ((h p).take T1) t < L')
  let survivors (p : Ω) := ord.filter (pass p)
  let testsFor (xs : List ι) : List (ι × ℝ × ℝ × ℝ × ℕ) :=
    xs.map (fun z => (z, r, γ - r, L',
      ⌈32 * ((γ - r) ^ 2)⁻¹ * (L' + Real.log (xs.length : ℝ))⌉₊))
  let obs (p : Ω) := ((h p).drop T1).map Prod.snd
  have hh (p : Ω) : (h p).length = H := slottedTrace_length (ω p) slots
  have ht (z : ι) : MeasurableSet {p : Ω | pass p z = true} := by
    have he : {p : Ω | pass p z = true} =
        {_p : Ω | z ∈ Z} ∩ (⋂ t : ℕ, {p : Ω |
          t ≤ T1 → stat z ((h p).take T1) t < L'}) := by
      ext p
      simp [pass]
    rw [he]
    refine (MeasurableSet.const _).inter (MeasurableSet.iInter (fun t => ?_))
    by_cases hT : t ≤ T1
    · have hM : Measurable (fun p : Ω => stat z ((h p).take T1) t) := by
        change Measurable (fun p : Ω => ((((h p).take T1).take t).map
          (fun p => score z p.1 p.2)).sum)
        simp only [List.take_take]
        exact slottedTrace_score_measurable ω hmω slots (min t T1) (score z)
          (fun j => by unfold score; fun_prop)
      simpa only [hT, true_implies] using measurableSet_lt hM measurable_const
    · simp [hT]
  have hstatus (s : ι ⊕ Bool) : MeasurableSet {p : Ω |
      seqStatus (testsFor (survivors p)) (obs p) = s} := by
    apply fibre_measurable_bind survivors (fun xs p => seqStatus (testsFor xs) (obs p))
    · exact filter_fibre_measurable ord pass ht
    · intro xs v
      exact seqStatus_fibre_measurable (testsFor xs) obs (H-T1)
        (fun p => by simp only [obs, List.length_map, List.length_drop, hh])
        (slottedTrace_obs_measurable ω hmω slots T1) v
  constructor
  · intro q
    change MeasurableSet {p : Ω | (if (h p).length < T1 then some (ξ p (h p).length)
      else (seqStatus (testsFor (survivors p)) (obs p)).elim some (fun _ => none)) = q}
    simp only [hh]
    by_cases hshort : H < T1
    · simp only [hshort, if_true]
      apply fibre_measurable_comp (fun p : Ω => ξ p H) some _ q
      intro j
      have hm : Measurable (fun p : Ω => ξ p H) := hmξ.eval
      change MeasurableSet ((fun p : Ω => ξ p H) ⁻¹' {j})
      exact hm (measurableSet_singleton j)
    · simp only [hshort, if_false]
      exact fibre_measurable_comp _ (fun s : ι ⊕ Bool => s.elim some (fun _ => none))
        hstatus q
  · change MeasurableSet {p : Ω | (if (h p).length < T1 then false
       else (seqStatus (testsFor (survivors p)) (obs p)).elim (fun _ => false) id) = true}
    simp only [hh]
    by_cases hshort : H < T1
    · simp [hshort]
    · simp only [hshort, if_false]
      exact fibre_measurable_comp _ (fun s : ι ⊕ Bool => s.elim (fun _ => false) id)
        hstatus true


end MetricMinTest.Supplement


end

/- RegionalTwoPhaseSealed -/
section

 
section
namespace MetricMinTest.Supplement

private abbrev RegionalC1_Test (ι : Type) := ι × ℝ × ℝ × ℝ × ℕ
private def RegionalC1_testBudget {ι : Type} (tests : List (RegionalC1_Test ι)) : ℕ :=
  (tests.map (fun q => q.2.2.2.2)).sum

private theorem RegionalC1_seqStatus_terminal_of_budget {ι : Type} (tests : List (RegionalC1_Test ι)) (xs : List ℝ)
    (hlen : RegionalC1_testBudget tests ≤ xs.length) :
    ∃ b, seqStatus tests xs = Sum.inr b := by
  induction tests generalizing xs with
  | nil => exact ⟨true, rfl⟩
  | cons q qs ih =>
    rcases q with ⟨j,a,eta,beta,N⟩
    change N + RegionalC1_testBudget qs ≤ xs.length at hlen
    rw [seqStatus]
    split
    · rename_i n hn
      have hm := List.mem_of_find?_eq_some hn
      have hnN : n ≤ N := by
        have h := List.mem_range'_1.mp hm
        omega
      exact ih (xs.drop n) (by simp only [List.length_drop]; omega)
    · rw [if_pos (by omega : N ≤ xs.length)]
      exact ⟨false,rfl⟩

 
private theorem RegionalC1_hist_length_if_no_stop {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ)
    (ω : ι → ℕ → ℝ) (alive : ∀ n, T.next ξ (T.hist ξ ω n) ≠ none) (n : ℕ) :
    (T.hist ξ ω n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Tester.hist]
    split
    · rename_i h
      exact (alive n h).elim
    · simp [ih]

private theorem RegionalC1_hist_take_if_no_stop {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ)
    (ω : ι → ℕ → ℝ) (alive : ∀ n, T.next ξ (T.hist ξ ω n) ≠ none) (k b : ℕ) :
    (T.hist ξ ω (k+b)).take k = T.hist ξ ω k := by
  induction b with
  | zero => simp [RegionalC1_hist_length_if_no_stop T ξ ω alive k]
  | succ b ih =>
    rw [Nat.add_succ, Tester.hist]
    split
    · exact ih
    · rw [List.take_append_of_le_length (by rw [RegionalC1_hist_length_if_no_stop T ξ ω alive]; omega)]
      exact ih



private theorem RegionalC1_screening_then_cleanup_stops {ι : Type} [DecidableEq ι] (T : Tester ι)
    (T1 : ℕ) (tests : List (ι × ℝ) → List (RegionalC1_Test ι))
    (rule : ∀ ξ h, T1 ≤ h.length →
      T.next ξ h =
        (seqStatus (tests (h.take T1)) ((h.drop T1).map Prod.snd)).elim some (fun _ => none))
    (ξ : T.Ξ) (ω : ι → ℕ → ℝ) :
    T.stopTime ξ ω ≠ ⊤ := by
  intro ht
  have alive (n : ℕ) : T.next ξ (T.hist ξ ω n) ≠ none := by
    intro hn
    have hh : T.stopTime ξ ω ≤ (n : ℕ∞) :=
      iInf_le_of_le n (iInf_le_of_le hn le_rfl)
    rw [ht] at hh
    exact (ENat.natCast_lt_top n).not_ge hh
  let B := RegionalC1_testBudget (tests (T.hist ξ ω T1))
  let h := T.hist ξ ω (T1+B)
  have hlen : h.length = T1+B := RegionalC1_hist_length_if_no_stop T ξ ω alive _
  have hp : h.take T1 = T.hist ξ ω T1 := RegionalC1_hist_take_if_no_stop T ξ ω alive T1 B
  have hB : RegionalC1_testBudget (tests (h.take T1)) ≤ ((h.drop T1).map Prod.snd).length := by
    rw [hp, List.length_map, List.length_drop, hlen]
    change B ≤ T1 + B - T1
    omega
  obtain ⟨b,hb⟩ := RegionalC1_seqStatus_terminal_of_budget _ _ hB
  have hn := rule ξ h (by omega)
  rw [hb] at hn
  exact alive (T1+B) hn

end MetricMinTest.Supplement
end

 
section
namespace MetricMinTest.Supplement


private theorem twoPhase_stops_on_every_input {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    (d : ι → ι → ℝ) (γ δ : ℝ) (Z : Finset ι) (r : ℝ) (w : ι → ℝ) (ord : List ι)
    (ξ : (twoPhase d γ δ Z r w ord).Ξ) (ω : ι → ℕ → ℝ) :
    (twoPhase d γ δ Z r w ord).stopTime ξ ω ≠ ⊤ := by
  classical
  let L' : ℝ := Real.log (2 / δ)
  let T1 : ℕ := ⌈(8 * L' + 16 * Real.log (regionRatio d γ Z r)) * regionWorkload d γ Z r⌉₊
  let stat : ι → List (ι × ℝ) → ℕ → ℝ := fun z h t =>
    ((h.take t).map (fun p => max (γ - r - d z p.1) 0 * (p.2 - r - d z p.1) -
      (max (γ - r - d z p.1) 0) ^ 2 / 2)).sum
  let survivors : List (ι × ℝ) → List ι := fun h =>
    ord.filter (fun z => decide (z ∈ Z ∧ ∀ t ≤ T1, stat z h t < L'))
  let tests : List (ι × ℝ) → List (RegionalC1_Test ι) := fun h =>
    (survivors h).map (fun z => (z, r, γ - r, L',
      ⌈32 * ((γ - r) ^ 2)⁻¹ * (L' + Real.log ((survivors h).length : ℝ))⌉₊))
  refine RegionalC1_screening_then_cleanup_stops (twoPhase d γ δ Z r w ord) T1 tests ?_ ξ ω
  intro seed h hlen
  unfold twoPhase
  dsimp only
  rw [if_neg (Nat.not_lt.mpr hlen)]

end MetricMinTest.Supplement
end

 
section
namespace MetricMinTest.Supplement



private def PassedChunks {ι : Type} : List (RegionalC1_Test ι) → List ℝ → Prop
  | [], _ => True
  | (_, a, eta, beta, cap) :: rest, xs =>
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ cap ∧ n ≤ xs.length ∧
      beta ≤ oneStreamStat eta a (fun t => xs.getD t 0) n ∧ PassedChunks rest (xs.drop n)

private theorem seqStatus_accept_has_chunks {ι : Type} (tests : List (RegionalC1_Test ι)) (xs : List ℝ)
    (h : seqStatus tests xs = Sum.inr true) : PassedChunks tests xs := by
  induction tests generalizing xs with
  | nil => trivial
  | cons q qs ih =>
    rcases q with ⟨j,a,eta,beta,N⟩
    rw [seqStatus] at h
    split at h
    · rename_i n hn
      have hm := List.mem_range'_1.mp (List.mem_of_find?_eq_some hn)
      have hp := List.find?_some hn
      have hp' : n ≤ xs.length ∧
          beta ≤ oneStreamStat eta a (fun t => xs.getD t 0) n := of_decide_eq_true hp
      exact ⟨n, hm.1, by omega, hp'.1, hp'.2, ih _ h⟩
    · split at h <;> cases h

end MetricMinTest.Supplement
end

 
section
namespace MetricMinTest.Supplement



private theorem passedChunks_has_offset {ι : Type} (tests : List (RegionalC1_Test ι)) (xs : List ℝ)
    (h : PassedChunks tests xs) (q : RegionalC1_Test ι) (hq : q ∈ tests) :
    ∃ k n : ℕ, 1 ≤ n ∧ n ≤ q.2.2.2.2 ∧ k + n ≤ xs.length ∧
      q.2.2.2.1 ≤ oneStreamStat q.2.2.1 q.2.1 (fun t => (xs.drop k).getD t 0) n := by
  induction tests generalizing xs with
  | nil => simp at hq
  | cons p ps ih =>
    rcases p with ⟨j,a,eta,beta,N⟩
    obtain ⟨n, hn, hnN, hlen, hpass, hrest⟩ := h
    rcases List.mem_cons.mp hq with he | hm
    · subst q
      exact ⟨0,n,hn,hnN,by omega,by simpa using hpass⟩
    · obtain ⟨k,t,ht,htcap,htlen,htpass⟩ := ih (xs.drop n) hrest hm
      refine ⟨n+k,t,ht,htcap,?_,?_⟩
      · simp only [List.length_drop] at htlen
        omega
      · simpa only [List.drop_drop, Nat.add_comm] using htpass

private theorem seqStatus_accept_has_offset {ι : Type} (tests : List (RegionalC1_Test ι)) (xs : List ℝ)
    (h : seqStatus tests xs = Sum.inr true) (q : RegionalC1_Test ι) (hq : q ∈ tests) :
    ∃ k n : ℕ, 1 ≤ n ∧ n ≤ q.2.2.2.2 ∧ k + n ≤ xs.length ∧
      q.2.2.2.1 ≤ oneStreamStat q.2.2.1 q.2.1 (fun t => (xs.drop k).getD t 0) n :=
  passedChunks_has_offset tests xs (seqStatus_accept_has_chunks tests xs h) q hq

end MetricMinTest.Supplement
end

 
section
namespace MetricMinTest.Supplement

open Classical in


private theorem twoPhase_accept_forces_each_crossing {ι : Type} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] (d : ι → ι → ℝ) (γ δ : ℝ) (Z : Finset ι) (r : ℝ)
    (w : ι → ℝ) (ord : List ι) (ξ : (twoPhase d γ δ Z r w ord).Ξ)
    (h : List (ι × ℝ)) (z : ι) (hz : z ∈ Z) (hord : z ∈ ord)
    (hacc : (twoPhase d γ δ Z r w ord).accept ξ h = true) :
  let L' : ℝ := Real.log (2 / δ)
  let T1 : ℕ := ⌈(8 * L' + 16 * Real.log (regionRatio d γ Z r)) * regionWorkload d γ Z r⌉₊
  let stat : ι → List (ι × ℝ) → ℕ → ℝ := fun z h t =>
    ((h.take t).map (fun p => max (γ - r - d z p.1) 0 * (p.2 - r - d z p.1) -
      (max (γ - r - d z p.1) 0) ^ 2 / 2)).sum
  let survivors : List (ι × ℝ) → List ι := fun h =>
    ord.filter (fun z => decide (z ∈ Z ∧ ∀ t ≤ T1, stat z h t < L'))
  let tests : List (ι × ℝ) → List (ι × ℝ × ℝ × ℝ × ℕ) := fun h =>
    (survivors h).map (fun z => (z, r, γ - r, L',
      ⌈32 * ((γ - r) ^ 2)⁻¹ * (L' + Real.log ((survivors h).length : ℝ))⌉₊))
  (∃ t ≤ T1, L' ≤ stat z (h.take T1) t) ∨
  (∃ q ∈ tests (h.take T1), q.1 = z ∧ ∃ k n : ℕ,
    1 ≤ n ∧ n ≤ q.2.2.2.2 ∧ k+n ≤ ((h.drop T1).map Prod.snd).length ∧
    q.2.2.2.1 ≤ oneStreamStat q.2.2.1 q.2.1
      (fun t => (((h.drop T1).map Prod.snd).drop k).getD t 0) n) := by
  intro L' T1 stat survivors tests
  by_cases hh : ∃ t ≤ T1, L' ≤ stat z (h.take T1) t
  · exact Or.inl hh
  · right
    have hzsurvive : z ∈ survivors (h.take T1) := by
      change z ∈ ord.filter _
      rw [List.mem_filter]
      refine ⟨hord, decide_eq_true ?_⟩
      exact ⟨hz, fun t ht => lt_of_not_ge (fun hx => hh ⟨t,ht,hx⟩)⟩
    let q : RegionalC1_Test ι := (z, r, γ - r, L',
      ⌈32 * ((γ - r)^2)⁻¹ * (L' + Real.log ((survivors (h.take T1)).length : ℝ))⌉₊)
    have hq : q ∈ tests (h.take T1) := List.mem_map.mpr ⟨z,hzsurvive,rfl⟩
    change (if h.length < T1 then false else
      (seqStatus (tests (h.take T1)) ((h.drop T1).map Prod.snd)).elim (fun _ => false) id)
      = true at hacc
    split at hacc
    · contradiction
    · have hrun : seqStatus (tests (h.take T1)) ((h.drop T1).map Prod.snd) = Sum.inr true := by
        cases hh : seqStatus (tests (h.take T1)) ((h.drop T1).map Prod.snd) with
        | inl j => simp only [hh, Sum.elim_inl, Bool.false_eq_true] at hacc
        | inr b => exact congrArg Sum.inr (by simpa only [hh, Sum.elim_inr, id_eq] using hacc)
      exact ⟨q,hq,rfl,seqStatus_accept_has_offset _ _ hrun q hq⟩

end MetricMinTest.Supplement
end

 
section
open MeasureTheory
open Function
open scoped ENNReal

namespace MetricMinTest.Supplement



private theorem random_offset_crossing_bound {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) (gate cross : ℕ → Set Ω) (e : ℝ≥0∞)
    (hgate : ∀ k, MeasurableSet (gate k))
    (hdisj : Pairwise (Disjoint on gate))
    (hindep : ∀ k, μ (gate k ∩ cross k) = μ (gate k) * μ (cross k))
    (hcross : ∀ k, μ (cross k) ≤ e) :
    μ (⋃ k, gate k ∩ cross k) ≤ μ (⋃ k, gate k) * e := by
  calc
    _ ≤ ∑' k, μ (gate k ∩ cross k) := measure_iUnion_le _
    _ ≤ ∑' k, μ (gate k) * e := ENNReal.tsum_le_tsum (fun k => by
      rw [hindep k]
      exact mul_le_mul' le_rfl (hcross k))
    _ = _ := by rw [ENNReal.tsum_mul_right, measure_iUnion hdisj hgate]



private theorem two_stage_false_acceptance_bound {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) (hμ : μ Set.univ ≤ 1) (A S : Set Ω)
    (gate cross : ℕ → Set Ω) (e₁ e₂ : ℝ≥0∞)
    (he : A ⊆ S ∪ (⋃ k, gate k ∩ cross k)) (hs : μ S ≤ e₁)
    (hgate : ∀ k, MeasurableSet (gate k))
    (hdisj : Pairwise (Disjoint on gate))
    (hindep : ∀ k, μ (gate k ∩ cross k) = μ (gate k) * μ (cross k))
    (hcross : ∀ k, μ (cross k) ≤ e₂) :
    μ A ≤ e₁ + e₂ := by
  calc
    _ ≤ μ (S ∪ (⋃ k, gate k ∩ cross k)) := measure_mono he
    _ ≤ μ S + μ (⋃ k, gate k ∩ cross k) := measure_union_le _ _
    _ ≤ e₁ + e₂ := by
      apply add_le_add hs
      refine (random_offset_crossing_bound μ gate cross e₂ hgate hdisj hindep hcross).trans ?_
      calc
        _ ≤ 1 * e₂ := mul_le_mul' ((measure_mono (Set.subset_univ _)).trans hμ) le_rfl
        _ = e₂ := by simp

end MetricMinTest.Supplement
end

 
section
open MeasureTheory ProbabilityTheory

namespace MetricMinTest.Supplement



private theorem RegionalC1_coordinate_blocks_event_product {Ω I : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) {Y : I → Type} [∀ i, MeasurableSpace (Y i)] (X : ∀ i, Ω → Y i)
    (hX : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (S R : Set I) (hd : Disjoint S R)
    (A : Set (∀ i : S, Y i.1)) (B : Set (∀ i : R, Y i.1)) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    let E := (fun o (i : S) => X i.1 o) ⁻¹' A
    let F := (fun o (i : R) => X i.1 o) ⁻¹' B
    μ (E ∩ F) = μ E * μ F := by
  let m (i : I) := MeasurableSpace.comap (X i) inferInstance
  have hm : ∀ i, m i ≤ (inferInstance : MeasurableSpace Ω) :=
    fun i => measurable_iff_comap_le.mp (hX i)
  have hind := indep_iSup_of_disjoint hm hi hd
  have hcoord (U : Set I) :
      @Measurable Ω (∀ i : U, Y i.1) (⨆ i ∈ U, m i) inferInstance (fun o i => X i.1 o) := by
    let : MeasurableSpace Ω := ⨆ i ∈ U, m i
    exact measurable_pi_lambda _ (fun i => measurable_iff_comap_le.mpr
      (le_iSup_of_le i.1 (le_iSup_of_le i.2 le_rfl)))
  exact (hind.indepSet_of_measurableSet ((hcoord S) hA) ((hcoord R) hB)).measure_inter_eq_mul

end MetricMinTest.Supplement
end

 
section
open MeasureTheory ProbabilityTheory Function
open scoped ENNReal

namespace MetricMinTest.Supplement



private theorem two_stage_bound_from_coordinate_blocks {Ω I : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) (hμ : μ Set.univ ≤ 1) {Y : I → Type} [∀ i, MeasurableSpace (Y i)]
    (X : ∀ i, Ω → Y i) (hX : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (past fresh : ℕ → Set I) (hd : ∀ k, Disjoint (past k) (fresh k))
    (gate : ∀ k : ℕ, Set (∀ i : past k, Y i.1))
    (cross : ∀ k : ℕ, Set (∀ i : fresh k, Y i.1))
    (hmG : ∀ k, MeasurableSet (gate k)) (hmC : ∀ k, MeasurableSet (cross k))
    (G C : ℕ → Set Ω)
    (hG : ∀ k, G k = (fun o (i : past k) => X i.1 o) ⁻¹' gate k)
    (hC : ∀ k, C k = (fun o (i : fresh k) => X i.1 o) ⁻¹' cross k)
    (hGd : Pairwise (Disjoint on G))
    (A S : Set Ω) (e₁ e₂ : ℝ≥0∞)
    (he : A ⊆ S ∪ (⋃ k, G k ∩ C k)) (hs : μ S ≤ e₁)
    (hc : ∀ k, μ (C k) ≤ e₂) :
    μ A ≤ e₁ + e₂ := by
  apply two_stage_false_acceptance_bound μ hμ A S G C _ _ he hs _ hGd _ hc
  · intro k
    rw [hG k]
    exact (measurable_pi_lambda _ (fun i => hX i.1)) (hmG k)
  · intro k
    rw [hG k, hC k]
    exact RegionalC1_coordinate_blocks_event_product μ X hX hi (past k) (fresh k) (hd k)
      (gate k) (cross k) (hmG k) (hmC k)

end MetricMinTest.Supplement
end

 
section
open scoped BigOperators

namespace MetricMinTest.Supplement

private theorem oneStreamStat_take {η a : ℝ} (xs : List ℝ) (k n : ℕ) (hn : n ≤ k) :
    oneStreamStat η a (fun t => (xs.take k).getD t 0) n =
      oneStreamStat η a (fun t => xs.getD t 0) n := by
  unfold oneStreamStat
  congr 2
  apply Finset.sum_congr rfl
  intro t ht
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt ((Finset.mem_range.mp ht).trans_le hn)]

open Classical in
private noncomputable def firstCrossing (a η β : ℝ) (N : ℕ) (xs : List ℝ) : Option ℕ :=
  (List.range' 1 N).find? (fun n =>
    decide (n ≤ xs.length ∧ β ≤ oneStreamStat η a (fun t => xs.getD t 0) n))



private theorem firstCrossing_take (a η β : ℝ) (N : ℕ) (xs : List ℝ) (n k : ℕ)
    (h : firstCrossing a η β N xs = some n) :
    firstCrossing a η β N (xs.take k) = if n ≤ k then some n else none := by
  classical
  unfold firstCrossing at h ⊢
  let p := fun t => decide (t ≤ xs.length ∧ β ≤ oneStreamStat η a (fun l => xs.getD l 0) t)
  let q := fun t => decide (t ≤ (xs.take k).length ∧
    β ≤ oneStreamStat η a (fun l => (xs.take k).getD l 0) t)
  have he (t : ℕ) : q t = true ↔ p t = true ∧ t ≤ k := by
    change decide _ = true ↔ decide _ = true ∧ t ≤ k
    simp only [decide_eq_true_eq, List.length_take, le_min_iff]
    by_cases ht : t ≤ k
    · rw [oneStreamStat_take xs k t ht]
      simp [ht]
    · simp [ht]
  change (List.range' 1 N).find? p = some n at h
  change (List.range' 1 N).find? q = _
  obtain ⟨hp, pre, post, hsplit, hnpre⟩ := List.find?_eq_some_iff_append.1 h
  by_cases hk : n ≤ k
  · rw [if_pos hk]
    apply List.find?_eq_some_iff_append.2
    refine ⟨(he n).2 ⟨hp,hk⟩,pre,post,hsplit,?_⟩
    intro t ht
    have hh := hnpre t ht
    cases hpq : q t
    · rfl
    · have hpt := ((he t).1 hpq).1
      simp [hpt] at hh
  · rw [if_neg hk]
    apply List.find?_eq_none.2
    intro t ht hqt
    have htq := (he t).1 hqt
    rw [hsplit, List.mem_append, List.mem_cons] at ht
    rcases ht with hpre | heq | hpost
    · simpa [htq.1] using hnpre t hpre
    · exact hk (heq ▸ htq.2)
    · have hs : (List.range' 1 N).Pairwise (· < ·) := List.pairwise_lt_range' 1
      rw [hsplit, List.pairwise_append, List.pairwise_cons] at hs
      exact hk ((hs.2.1.1 t hpost).le.trans htq.2)

end MetricMinTest.Supplement
end

 
section
namespace MetricMinTest.Supplement

private theorem seqStatus_cons_crossing {ι : Type} (j : ι) (a η β : ℝ) (N : ℕ)
    (qs : List (RegionalC1_Test ι)) (xs : List ℝ) (n : ℕ)
    (h : firstCrossing a η β N xs = some n) :
    seqStatus ((j,a,η,β,N) :: qs) xs = seqStatus qs (xs.drop n) := by
  classical
  change (match firstCrossing a η β N xs with
    | some m => seqStatus qs (xs.drop m)
    | none => if N ≤ xs.length then Sum.inr false else Sum.inl j)
    = seqStatus qs (xs.drop n)
  rw [h]

private theorem seqStatus_cons_pending {ι : Type} (j : ι) (a η β : ℝ) (N : ℕ)
    (qs : List (RegionalC1_Test ι)) (xs : List ℝ)
    (h : firstCrossing a η β N xs = none) (hlen : xs.length < N) :
    seqStatus ((j,a,η,β,N) :: qs) xs = Sum.inl j := by
  classical
  change (match firstCrossing a η β N xs with
    | some m => seqStatus qs (xs.drop m)
    | none => if N ≤ xs.length then Sum.inr false else Sum.inl j)
    = Sum.inl j
  rw [h]
  exact if_neg (Nat.not_le.mpr hlen)



private theorem seqStatus_accept_has_active_interval {ι : Type} (tests : List (RegionalC1_Test ι)) (xs : List ℝ)
    (h : seqStatus tests xs = Sum.inr true) (q : RegionalC1_Test ι) (hq : q ∈ tests) :
    ∃ k n : ℕ, 1 ≤ n ∧ n ≤ q.2.2.2.2 ∧ k+n ≤ xs.length ∧
      q.2.2.2.1 ≤ oneStreamStat q.2.2.1 q.2.1 (fun t => (xs.drop k).getD t 0) n ∧
      ∀ t, t < n → seqStatus tests (xs.take (k+t)) = Sum.inl q.1 := by
  classical
  induction tests generalizing xs with
  | nil => simp at hq
  | cons p ps ih =>
    rcases p with ⟨j,a,η,β,N⟩
    cases hf : firstCrossing a η β N xs with
    | none =>
      change (match firstCrossing a η β N xs with
        | some m => seqStatus ps (xs.drop m)
        | none => if N ≤ xs.length then Sum.inr false else Sum.inl j) = Sum.inr true at h
      rw [hf] at h
      change (if N ≤ xs.length then Sum.inr false else Sum.inl j) = Sum.inr true at h
      split at h <;> cases h
    | some m =>
      have hres := List.find?_some hf
      have hb : m ≤ xs.length ∧ β ≤ oneStreamStat η a (fun t => xs.getD t 0) m :=
        of_decide_eq_true hres
      have hm := List.mem_range'_1.mp (List.mem_of_find?_eq_some hf)
      have hmN : m ≤ N := by omega
      rcases List.mem_cons.mp hq with he | hmem
      · subst q
        refine ⟨0,m,hm.1,hmN,by omega,by simpa using hb.2,?_⟩
        intro t ht
        rw [Nat.zero_add]
        have hnone := firstCrossing_take a η β N xs m t hf
        rw [if_neg (Nat.not_le.mpr ht)] at hnone
        exact seqStatus_cons_pending j a η β N ps _ hnone (by simp; omega)
      · rw [seqStatus_cons_crossing j a η β N ps xs m hf] at h
        obtain ⟨k,n,hn,hN,hkn,hex,hqs⟩ := ih (xs.drop m) h hmem
        refine ⟨m+k,n,hn,hN,?_,?_,?_⟩
        · simp only [List.length_drop] at hkn
          omega
        · simpa only [List.drop_drop, Nat.add_comm] using hex
        · intro t ht
          have hsome := firstCrossing_take a η β N xs m (m+k+t) hf
          rw [if_pos (by omega)] at hsome
          rw [seqStatus_cons_crossing j a η β N ps _ m hsome, List.drop_take]
          have he : m + k + t - m = k+t := by omega
          rw [he]
          exact hqs t ht

end MetricMinTest.Supplement
end

 
section
open MeasureTheory MeasurableEquiv

namespace MetricMinTest.Supplement



private theorem RegionalC1_iid_tail_map {E : Type} [MeasurableSpace E] (ν : Measure E) [IsProbabilityMeasure ν]
    (m : ℕ) :
    (Measure.infinitePi (fun _ : ℕ => ν)).map (fun xs (t : ℕ) => xs (m+t)) =
      Measure.infinitePi (fun _ : ℕ => ν) := by
  let f : ℕ → ℕ := fun t => m+t
  have hf : Function.Injective f := by
    intro x y he
    dsimp [f] at he
    omega
  let S := Set.range f
  let e : ℕ ≃ S := Equiv.ofInjective f hf
  let g : (S → E) → (ℕ → E) := piCongrLeft (fun _ : ℕ => E) e.symm
  have hfun : (fun (xs : ℕ → E) (t : ℕ) => xs (m+t)) = g ∘ (S.domRestrict : (ℕ → E) → (S → E)) := by
    funext xs t
    change xs (m+t) = piCongrLeft (fun _ : ℕ => E) e.symm (S.domRestrict xs) t
    have hh := piCongrLeft_apply_apply (β := fun _ : ℕ => E) e.symm (S.domRestrict xs) (e t)
    rw [e.symm_apply_apply] at hh
    exact hh.symm
  rw [hfun, ← Measure.map_map (piCongrLeft (fun _ : ℕ => E) e.symm).measurable (by fun_prop),
    Measure.infinitePi_map_restrict']
  exact Measure.infinitePi_map_piCongrLeft (fun _ : ℕ => ν) e.symm



private theorem RegionalC1_stream_crossing_measurable (η a β : ℝ) :
    MeasurableSet {xs : ℕ → ℝ | ∃ n : ℕ, 1 ≤ n ∧ β ≤ oneStreamStat η a xs n} := by
  classical
  have he : {xs : ℕ → ℝ | ∃ n : ℕ, 1 ≤ n ∧ β ≤ oneStreamStat η a xs n} =
      ⋃ n : ℕ, {xs : ℕ → ℝ | 1 ≤ n ∧ β ≤ oneStreamStat η a xs n} := by ext; simp
  rw [he]
  apply MeasurableSet.iUnion
  intro n
  by_cases hn : 1 ≤ n
  · have hm : Measurable (fun xs => oneStreamStat η a xs n) := by
      unfold oneStreamStat
      fun_prop
    simpa only [hn, true_and] using measurableSet_le measurable_const hm
  · simp [hn]



private theorem RegionalC1_iid_tail_crossing_measure (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (m : ℕ) (η a β : ℝ) :
    Measure.infinitePi (fun _ : ℕ => ν)
        {xs : ℕ → ℝ | ∃ n : ℕ, 1 ≤ n ∧ β ≤ oneStreamStat η a (fun t => xs (m+t)) n} =
      Measure.infinitePi (fun _ : ℕ => ν)
        {xs : ℕ → ℝ | ∃ n : ℕ, 1 ≤ n ∧ β ≤ oneStreamStat η a xs n} := by
  let f : (ℕ → ℝ) → (ℕ → ℝ) := fun xs t => xs (m+t)
  let A : Set (ℕ → ℝ) := {xs | ∃ n : ℕ, 1 ≤ n ∧ β ≤ oneStreamStat η a xs n}
  change Measure.infinitePi (fun _ : ℕ => ν) (f ⁻¹' A) = _
  rw [← Measure.map_apply (measurable_pi_lambda _ (fun t => measurable_pi_apply (m+t)))
    (RegionalC1_stream_crossing_measurable η a β), RegionalC1_iid_tail_map]

end MetricMinTest.Supplement
end

 
section
namespace MetricMinTest



private theorem RegionalC1_hist_coordinate {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ)
    (ω : ι → ℕ → ℝ) (n k : ℕ) (hk : k < (T.hist ξ ω n).length) :
    let h := T.hist ξ ω n
    let j := h[k].1
    h[k].2 = ω j ((h.take k).countP (fun p => decide (p.1 = j))) := by
  induction n with
  | zero => simp [Tester.hist] at hk
  | succ n ih =>
    generalize heq : T.hist ξ ω (n + 1) = hnext at hk ⊢
    cases hj : T.next ξ (T.hist ξ ω n) with
    | none =>
      rw [Tester.hist, hj] at heq
      subst hnext
      exact ih hk
    | some j =>
      rw [Tester.hist, hj] at heq
      subst hnext
      let h := T.hist ξ ω n
      let q := (j, ω j (h.countP (fun p => decide (p.1 = j))))
      change k < (h ++ [q]).length at hk
      by_cases hh : k < h.length
      · dsimp only
        rw [List.getElem_append_left hh, List.take_append_of_le_length hh.le]
        exact ih hh
      · have he : k = h.length := by
          simp [List.length_append] at hk
          omega
        subst k
        dsimp only
        rw [List.getElem_append_right (Nat.le_refl _), List.take_append_of_le_length (Nat.le_refl _)]
        simp
        rfl

end MetricMinTest
end

 
section
namespace MetricMinTest



private theorem RegionalC1_hist_eq_of_masked_stream {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ)
    (ω ω' : ι → ℕ → ℝ) (j : ι) (m n : ℕ)
    (agree : ∀ i c, i ≠ j ∨ c < m → ω i c = ω' i c)
    (hbudget : (T.hist ξ ω n).countP (fun p => decide (p.1 = j)) ≤ m) :
    T.hist ξ ω n = T.hist ξ ω' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases hq : T.next ξ (T.hist ξ ω n) with
    | none =>
      have hpre : (T.hist ξ ω n).countP (fun p => decide (p.1 = j)) ≤ m := by
        simpa only [Tester.hist, hq] using hbudget
      have hh := ih hpre
      simp only [Tester.hist, ← hh, hq]
    | some i =>
      have hcount :
          (T.hist ξ ω n).countP (fun p => decide (p.1 = j)) + (if i = j then 1 else 0) ≤ m := by
        simpa only [Tester.hist, hq, List.countP_append, List.countP_cons, List.countP_nil,
          zero_add, decide_eq_true_eq] using hbudget
      have hh := ih (by omega)
      have hi : i ≠ j ∨ (T.hist ξ ω n).countP (fun p => decide (p.1 = i)) < m := by
        by_cases hij : i = j
        · subst i
          right
          simpa using hcount
        · exact Or.inl hij
      simp only [Tester.hist, ← hh, hq, agree i _ hi]



private theorem RegionalC1_next_eq_of_masked_stream {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ)
    (ω ω' : ι → ℕ → ℝ) (j : ι) (m n : ℕ)
    (agree : ∀ i c, i ≠ j ∨ c < m → ω i c = ω' i c)
    (hbudget : (T.hist ξ ω n).countP (fun p => decide (p.1 = j)) ≤ m) :
    T.next ξ (T.hist ξ ω n) = T.next ξ (T.hist ξ ω' n) :=
  congrArg (T.next ξ) (RegionalC1_hist_eq_of_masked_stream T ξ ω ω' j m n agree hbudget)

end MetricMinTest
end

 
section
namespace MetricMinTest

 
private def RegionalC1_streamCount {ι : Type} [DecidableEq ι] (j : ι) (h : List (ι × ℝ)) : ℕ :=
  h.countP (fun p => decide (p.1 = j))

private theorem RegionalC1_hist_streamCount_mono {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ)
    (ω : ι → ℕ → ℝ) (j : ι) :
    Monotone (fun n => RegionalC1_streamCount j (T.hist ξ ω n)) := by
  apply monotone_nat_of_le_succ
  intro n
  cases hq : T.next ξ (T.hist ξ ω n) with
  | none => simp [Tester.hist, hq]
  | some i => simp [Tester.hist, hq, RegionalC1_streamCount, List.countP_cons]



private def RegionalC1_cleanupGate {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ)
    (ω : ι → ℕ → ℝ) (j : ι) (start m : ℕ) : Prop :=
  ∃ n, start ≤ n ∧ T.next ξ (T.hist ξ ω n) = some j ∧
    RegionalC1_streamCount j (T.hist ξ ω n) = m ∧
    ∀ k, start ≤ k → k < n → T.next ξ (T.hist ξ ω k) ≠ some j

private theorem RegionalC1_cleanupGate_offset_unique {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ)
    (ω : ι → ℕ → ℝ) (j : ι) (start m m' : ℕ)
    (h : RegionalC1_cleanupGate T ξ ω j start m) (h' : RegionalC1_cleanupGate T ξ ω j start m') :
    m = m' := by
  obtain ⟨n,hs,hq,hc,hfirst⟩ := h
  obtain ⟨n',hs',hq',hc',hfirst'⟩ := h'
  have hn : n = n' := by
    rcases lt_trichotomy n n' with hlt | he | hgt
    · exact (hfirst' _ hs hlt hq).elim
    · exact he
    · exact (hfirst _ hs' hgt hq').elim
  subst n'
  exact hc.symm.trans hc'

private theorem RegionalC1_cleanupGate_congr_mask {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ)
    (ω ω' : ι → ℕ → ℝ) (j : ι) (start m : ℕ)
    (hagree : ∀ i c, i ≠ j ∨ c < m → ω i c = ω' i c) :
    RegionalC1_cleanupGate T ξ ω j start m ↔ RegionalC1_cleanupGate T ξ ω' j start m := by
  have move (v v' : ι → ℕ → ℝ)
      (ha : ∀ i c, i ≠ j ∨ c < m → v i c = v' i c)
      (h : RegionalC1_cleanupGate T ξ v j start m) : RegionalC1_cleanupGate T ξ v' j start m := by
    obtain ⟨n,hs,hq,hc,hfirst⟩ := h
    have hh (k : ℕ) (hk : k ≤ n) : T.hist ξ v k = T.hist ξ v' k := by
      apply RegionalC1_hist_eq_of_masked_stream T ξ v v' j m k ha
      change RegionalC1_streamCount j (T.hist ξ v k) ≤ m
      rw [← hc]
      exact RegionalC1_hist_streamCount_mono T ξ v j hk
    refine ⟨n,hs,?_,?_,?_⟩
    · rwa [← hh n le_rfl]
    · rwa [← hh n le_rfl]
    · intro k hsk hk
      rw [← hh k hk.le]
      exact hfirst k hsk hk
  exact ⟨move ω ω' hagree, move ω' ω (fun i c hc => (hagree i c hc).symm)⟩



private theorem RegionalC1_cleanupGate_erase_suffix {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ)
    (ω : ι → ℕ → ℝ) (j : ι) (start m : ℕ) :
    RegionalC1_cleanupGate T ξ ω j start m ↔
      RegionalC1_cleanupGate T ξ (fun i c => if i = j ∧ m ≤ c then 0 else ω i c) j start m := by
  apply RegionalC1_cleanupGate_congr_mask
  intro i c hi
  rw [if_neg]
  rintro ⟨hij,hmc⟩
  rcases hi with hne | hlt
  · exact hne hij
  · omega

end MetricMinTest
end

 
section
namespace MetricMinTest



private def RegionalC1_fixedHistory {ι : Type} [DecidableEq ι] (ω : ι → ℕ → ℝ) :
    List (Option ι) → List (ι × ℝ)
  | [] => []
  | none :: qs => RegionalC1_fixedHistory ω qs
  | some j :: qs =>
    let h := RegionalC1_fixedHistory ω qs
    h ++ [(j, ω j (RegionalC1_streamCount j h))]

private def RegionalC1_conforms {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ)
    (ω : ι → ℕ → ℝ) : List (Option ι) → Prop
  | [] => True
  | q :: qs => T.next ξ (RegionalC1_fixedHistory ω qs) = q ∧ RegionalC1_conforms T ξ ω qs

private theorem RegionalC1_hist_of_conforms {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ)
    (ω : ι → ℕ → ℝ) (qs : List (Option ι)) (hc : RegionalC1_conforms T ξ ω qs) :
    T.hist ξ ω qs.length = RegionalC1_fixedHistory ω qs := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    obtain ⟨hq,hr⟩ := hc
    rw [List.length_cons, Tester.hist, ih hr, hq]
    cases q <;> rfl

private theorem RegionalC1_conforms_exists {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ)
    (ω : ι → ℕ → ℝ) (n : ℕ) :
    ∃ qs : List (Option ι), qs.length = n ∧ RegionalC1_conforms T ξ ω qs := by
  induction n with
  | zero => exact ⟨[],rfl,trivial⟩
  | succ n ih =>
    obtain ⟨qs,hq,hc⟩ := ih
    refine ⟨T.next ξ (RegionalC1_fixedHistory ω qs) :: qs, by simp [hq], rfl,hc⟩

private abbrev RegionalC1_Tape (ι : Type) := ι → ℕ → ℝ



private theorem RegionalC1_hist_event_measurable_of_fixed_paths {ι : Type} [DecidableEq ι] [Countable ι]
    (T : Tester ι)
    (hnext : ∀ (qs : List (Option ι)) (q : Option ι),
      MeasurableSet {p : T.Ξ × RegionalC1_Tape ι | T.next p.1 (RegionalC1_fixedHistory p.2 qs) = q})
    (P : T.Ξ → RegionalC1_Tape ι → List (ι × ℝ) → Prop)
    (hP : ∀ qs : List (Option ι),
      MeasurableSet {p : T.Ξ × RegionalC1_Tape ι | P p.1 p.2 (RegionalC1_fixedHistory p.2 qs)})
    (n : ℕ) : MeasurableSet {p : T.Ξ × RegionalC1_Tape ι | P p.1 p.2 (T.hist p.1 p.2 n)} := by
  have hc : ∀ qs : List (Option ι), MeasurableSet {p : T.Ξ × RegionalC1_Tape ι | RegionalC1_conforms T p.1 p.2 qs} := by
    intro qs
    induction qs with
    | nil => simp [RegionalC1_conforms]
    | cons q qs ih => exact (hnext qs q).inter ih
  have he : {p : T.Ξ × RegionalC1_Tape ι | P p.1 p.2 (T.hist p.1 p.2 n)} =
      ⋃ qs : List (Option ι), {p : T.Ξ × RegionalC1_Tape ι |
        qs.length = n ∧ RegionalC1_conforms T p.1 p.2 qs ∧ P p.1 p.2 (RegionalC1_fixedHistory p.2 qs)} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro hp
      obtain ⟨qs,hl,hc'⟩ := RegionalC1_conforms_exists T p.1 p.2 n
      refine ⟨qs,hl,hc',?_⟩
      rwa [← RegionalC1_hist_of_conforms T p.1 p.2 qs hc', hl]
    · rintro ⟨qs,hl,hc',hp⟩
      rwa [← hl, RegionalC1_hist_of_conforms T p.1 p.2 qs hc']
  rw [he]
  refine MeasurableSet.iUnion (fun qs => ?_)
  exact ((MeasurableSet.const _)).inter ((hc qs).inter (hP qs))

private theorem RegionalC1_fixedHistory_labels {ι : Type} [DecidableEq ι] (ω ω' : RegionalC1_Tape ι)
    (qs : List (Option ι)) :
    (RegionalC1_fixedHistory ω qs).map Prod.fst = (RegionalC1_fixedHistory ω' qs).map Prod.fst := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    cases q with
    | none => exact ih
    | some j => simpa [RegionalC1_fixedHistory] using congrArg (· ++ [j]) ih

private theorem RegionalC1_fixedHistory_count_const {ι : Type} [DecidableEq ι] (j : ι)
    (ω ω' : RegionalC1_Tape ι) (qs : List (Option ι)) :
    RegionalC1_streamCount j (RegionalC1_fixedHistory ω qs) = RegionalC1_streamCount j (RegionalC1_fixedHistory ω' qs) := by
  simpa [RegionalC1_streamCount, List.countP_map, Function.comp_def] using
    congrArg (List.countP (fun i => decide (i = j))) (RegionalC1_fixedHistory_labels ω ω' qs)

end MetricMinTest
end

 
section
namespace MetricMinTest

private theorem RegionalC1_cleanupGate_measurable_of_fixed_paths {ι : Type} [DecidableEq ι] [Countable ι]
    (T : Tester ι)
    (hnext : ∀ (qs : List (Option ι)) (q : Option ι),
      MeasurableSet {p : T.Ξ × RegionalC1_Tape ι | T.next p.1 (RegionalC1_fixedHistory p.2 qs) = q})
    (j : ι) (start m : ℕ) :
    MeasurableSet {p : T.Ξ × RegionalC1_Tape ι | RegionalC1_cleanupGate T p.1 p.2 j start m} := by
  have hn (k : ℕ) : MeasurableSet {p : T.Ξ × RegionalC1_Tape ι |
      T.next p.1 (T.hist p.1 p.2 k) = some j} :=
    RegionalC1_hist_event_measurable_of_fixed_paths T hnext (fun ξ _ h => T.next ξ h = some j)
      (fun qs => hnext qs (some j)) k
  have hc (k : ℕ) : MeasurableSet {p : T.Ξ × RegionalC1_Tape ι |
      RegionalC1_streamCount j (T.hist p.1 p.2 k) = m} := by
    apply RegionalC1_hist_event_measurable_of_fixed_paths T hnext (fun _ _ h => RegionalC1_streamCount j h = m) _ k
    intro qs
    have he : {p : T.Ξ × RegionalC1_Tape ι | RegionalC1_streamCount j (RegionalC1_fixedHistory p.2 qs) = m} =
        { _p : T.Ξ × RegionalC1_Tape ι | RegionalC1_streamCount j (RegionalC1_fixedHistory (fun _ _ => 0) qs) = m} := by
      ext p
      simp only [Set.mem_ofPred_eq]
      rw [RegionalC1_fixedHistory_count_const j p.2 (fun _ _ => 0) qs]
    rw [he]
    exact (MeasurableSet.const _)
  have he : {p : T.Ξ × RegionalC1_Tape ι | RegionalC1_cleanupGate T p.1 p.2 j start m} =
      ⋃ n : ℕ, { _p : T.Ξ × RegionalC1_Tape ι | start ≤ n} ∩
        {p | T.next p.1 (T.hist p.1 p.2 n) = some j} ∩
        {p | RegionalC1_streamCount j (T.hist p.1 p.2 n) = m} ∩
        (⋂ k : ℕ, {p : T.Ξ × RegionalC1_Tape ι |
          start ≤ k → k < n → T.next p.1 (T.hist p.1 p.2 k) ≠ some j}) := by
    ext p
    simp only [RegionalC1_cleanupGate, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · rintro ⟨n,hs,hq,hc',hf⟩
      exact ⟨n,⟨⟨hs,hq⟩,hc'⟩,hf⟩
    · rintro ⟨n,⟨⟨hs,hq⟩,hc'⟩,hf⟩
      exact ⟨n,hs,hq,hc',hf⟩
  rw [he]
  refine MeasurableSet.iUnion (fun n => (((MeasurableSet.const _).inter (hn n)).inter (hc n)).inter ?_)
  apply MeasurableSet.iInter
  intro k
  by_cases hb : start ≤ k ∧ k < n
  · simp only [hb.1, hb.2, true_implies]
    exact (hn k).compl
  · have hh : {p : T.Ξ × RegionalC1_Tape ι | start ≤ k → k < n →
        T.next p.1 (T.hist p.1 p.2 k) ≠ some j} = Set.univ := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact fun ha hb' => (hb ⟨ha,hb'⟩).elim
    rw [hh]
    exact MeasurableSet.univ

private theorem RegionalC1_measurable_terminal_decision_of_fixed_paths {ι : Type} [DecidableEq ι] [Countable ι]
    (T : Tester ι)
    (hnext : ∀ (qs : List (Option ι)) (q : Option ι),
      MeasurableSet {p : T.Ξ × RegionalC1_Tape ι | T.next p.1 (RegionalC1_fixedHistory p.2 qs) = q})
    (haccept : ∀ qs : List (Option ι),
      MeasurableSet {p : T.Ξ × RegionalC1_Tape ι | T.accept p.1 (RegionalC1_fixedHistory p.2 qs) = true}) :
    MeasurableSet {p : T.Ξ × RegionalC1_Tape ι | ∃ n : ℕ, T.next p.1 (T.hist p.1 p.2 n) = none ∧
      T.accept p.1 (T.hist p.1 p.2 n) = true} := by
  have he : {p : T.Ξ × RegionalC1_Tape ι | ∃ n : ℕ, T.next p.1 (T.hist p.1 p.2 n) = none ∧
      T.accept p.1 (T.hist p.1 p.2 n) = true} =
      ⋃ n : ℕ, {p : T.Ξ × RegionalC1_Tape ι | T.next p.1 (T.hist p.1 p.2 n) = none ∧
         T.accept p.1 (T.hist p.1 p.2 n) = true} := by ext; simp
  rw [he]
  exact MeasurableSet.iUnion (fun n => RegionalC1_hist_event_measurable_of_fixed_paths T hnext
    (fun ξ _ h => T.next ξ h = none ∧ T.accept ξ h = true)
    (fun qs => (hnext qs none).inter (haccept qs)) n)

end MetricMinTest
end

 
section
namespace MetricMinTest

 
private def RegionalC1_fixedSlots {ι : Type} [DecidableEq ι] : List (Option ι) → List (ι × ℕ)
  | [] => []
  | none :: qs => RegionalC1_fixedSlots qs
  | some j :: qs =>
    RegionalC1_fixedSlots qs ++ [(j, RegionalC1_streamCount j (RegionalC1_fixedHistory (fun _ _ => 0) qs))]

private theorem RegionalC1_fixedHistory_slots {ι : Type} [DecidableEq ι] (ω : RegionalC1_Tape ι) (qs : List (Option ι)) :
    RegionalC1_fixedHistory ω qs = (RegionalC1_fixedSlots qs).map (fun p => (p.1, ω p.1 p.2)) := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    cases q with
    | none => exact ih
    | some j =>
      simp only [RegionalC1_fixedHistory, RegionalC1_fixedSlots, List.map_append, List.map_cons, List.map_nil]
      rw [RegionalC1_fixedHistory_count_const j ω (fun _ _ => 0) qs]
      rw [← ih]

private theorem RegionalC1_fixedHistory_length {ι : Type} [DecidableEq ι] (ω : RegionalC1_Tape ι) (qs : List (Option ι)) :
    (RegionalC1_fixedHistory ω qs).length = (RegionalC1_fixedSlots qs).length := by simp [RegionalC1_fixedHistory_slots]

private theorem RegionalC1_measurable_slot {ι Ω : Type} [MeasurableSpace Ω] (ω : Ω → RegionalC1_Tape ι)
    (hw : Measurable ω) (j : ι) (k : ℕ) :
    Measurable (fun x => ω x j k) := hw.eval.eval

private theorem RegionalC1_fixedHistory_tail_getD_measurable {ι Ω : Type} [DecidableEq ι] [MeasurableSpace Ω]
    (ω : Ω → RegionalC1_Tape ι) (hw : Measurable ω) (qs : List (Option ι)) (start t : ℕ) :
    Measurable (fun x => (((RegionalC1_fixedHistory (ω x) qs).drop start).map Prod.snd).getD t 0) := by
  simp only [RegionalC1_fixedHistory_slots, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_drop, Option.map_map, Function.comp_def]
  cases h : (RegionalC1_fixedSlots qs)[start+t]? with
  | none => simpa only [h, Option.map_none, Option.getD_none] using
      (measurable_const (a := (0 : ℝ)) : Measurable (fun _ : Ω => (0 : ℝ)))
  | some p => simpa only [h, Option.map_some, Option.getD_some] using RegionalC1_measurable_slot ω hw p.1 p.2

private theorem RegionalC1_fixedSlot_sum_measurable {ι Ω : Type} [MeasurableSpace Ω]
    (ω : Ω → RegionalC1_Tape ι) (hw : Measurable ω) (slots : List (ι × ℕ))
    (score : ι → ℝ → ℝ) (hscore : ∀ j, Measurable (score j)) :
    Measurable (fun x => (slots.map (fun p => score p.1 (ω x p.1 p.2))).sum) := by
  induction slots with
  | nil => exact measurable_const
  | cons p ps ih =>
    exact ((hscore p.1).comp (RegionalC1_measurable_slot ω hw p.1 p.2)).add ih

private theorem RegionalC1_fixedHistory_score_measurable {ι Ω : Type} [DecidableEq ι] [MeasurableSpace Ω]
    (ω : Ω → RegionalC1_Tape ι) (hw : Measurable ω) (qs : List (Option ι)) (t : ℕ)
    (score : ι → ℝ → ℝ) (hscore : ∀ j, Measurable (score j)) :
    Measurable (fun x => (((RegionalC1_fixedHistory (ω x) qs).take t).map (fun p => score p.1 p.2)).sum) := by
  simpa only [RegionalC1_fixedHistory_slots, ← List.map_take, List.map_map, Function.comp_def] using
    RegionalC1_fixedSlot_sum_measurable ω hw ((RegionalC1_fixedSlots qs).take t) score hscore

end MetricMinTest
end

 
section
open scoped BigOperators

namespace MetricMinTest.Supplement

 
private theorem RegionalC1_find_fibre_measurable {Ω : Type} [MeasurableSpace Ω] {α : Type}
    (xs : List α) (test : Ω → α → Bool)
    (ht : ∀ i, MeasurableSet {x | test x i = true}) (q : Option α) :
    MeasurableSet {x | xs.find? (test x) = q} := by
  induction xs with
  | nil =>
    change MeasurableSet { _x : Ω | none = q}
    exact (MeasurableSet.const _)
  | cons i xs ih =>
    have he : {x | (i :: xs).find? (test x) = q} =
        ({x | test x i = true} ∩ {_x : Ω | some i = q}) ∪
        ({x | test x i = true}ᶜ ∩ {x | xs.find? (test x) = q}) := by
      ext x
      cases h : test x i <;> simp [List.find?_cons,h]
    rw [he]
    exact ((ht i).inter (MeasurableSet.const _)).union ((ht i).compl.inter ih)



private theorem RegionalC1_seqStatus_fibre_measurable {Ω ι : Type} [MeasurableSpace Ω]
    (tests : List (ι × ℝ × ℝ × ℝ × ℕ)) (xs : Ω → List ℝ) (L : ℕ)
    (hlen : ∀ x, (xs x).length = L)
    (hxs : ∀ t, Measurable (fun x => (xs x).getD t 0)) (target : ι ⊕ Bool) :
    MeasurableSet {x | seqStatus tests (xs x) = target} := by
  classical
  induction tests generalizing xs L with
  | nil =>
    change MeasurableSet {_x : Ω | Sum.inr true = target}
    exact (MeasurableSet.const _)
  | cons q qs ih =>
    rcases q with ⟨j,a,η,β,N⟩
    let pass (x : Ω) (n : ℕ) :=
      decide (n ≤ (xs x).length ∧ β ≤ oneStreamStat η a (fun t => (xs x).getD t 0) n)
    let hit (x : Ω) := (List.range' 1 N).find? (pass x)
    have hhit (q : Option ℕ) : MeasurableSet {x | hit x = q} := by
      apply RegionalC1_find_fibre_measurable _ pass
      intro n
      have hm : Measurable (fun x => oneStreamStat η a (fun t => (xs x).getD t 0) n) := by
        unfold oneStreamStat
        fun_prop
      simp only [pass, decide_eq_true_eq, hlen]
      exact (MeasurableSet.const (n ≤ L)).inter (measurableSet_le measurable_const hm)
    let event : Option ℕ → Set Ω := fun q =>
      {x | q = hit x} ∩
        match q with
        | some m => {x | seqStatus qs ((xs x).drop m) = target}
        | none => { _x | (if N ≤ L then Sum.inr false else Sum.inl j) = target}
    have he : {x | seqStatus ((j,a,η,β,N) :: qs) (xs x) = target} = ⋃ q, event q := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, event, Set.mem_inter_iff]
      constructor
      · intro hx
        refine ⟨hit x, rfl, ?_⟩
        change (match hit x with
          | some m => seqStatus qs ((xs x).drop m)
          | none => if N ≤ (xs x).length then Sum.inr false else Sum.inl j) = target at hx
        rw [hlen] at hx
        cases hh : hit x <;> simpa only [hh, Set.mem_ofPred_eq] using hx
      · rintro ⟨q,rfl,hq⟩
        change (match hit x with
          | some m => seqStatus qs ((xs x).drop m)
          | none => if N ≤ (xs x).length then Sum.inr false else Sum.inl j) = target
        rw [hlen]
        cases hh : hit x <;> simpa only [hh, Set.mem_ofPred_eq] using hq
    rw [he]
    refine MeasurableSet.iUnion (fun q => ?_)
    apply (show MeasurableSet {x | q = hit x} by simpa only [eq_comm] using hhit q).inter
    cases q with
    | none => exact (MeasurableSet.const _)
    | some m =>
      apply ih _ (L-m) (fun x => by simp [hlen])
      intro t
      simpa only [List.getD_eq_getElem?_getD, List.getElem?_drop] using hxs (m+t)

end MetricMinTest.Supplement
end

 
section
namespace MetricMinTest.Supplement

private theorem RegionalC1_filter_fibre_measurable {Ω α : Type} [MeasurableSpace Ω]
    (ord : List α) (test : Ω → α → Bool)
    (ht : ∀ i, MeasurableSet {x | test x i = true}) (ys : List α) :
    MeasurableSet {x | ord.filter (test x) = ys} := by
  induction ord generalizing ys with
  | nil =>
    change MeasurableSet {_x : Ω | [] = ys}
    exact (MeasurableSet.const _)
  | cons j js ih =>
    have hcons : MeasurableSet {x | j :: js.filter (test x) = ys} := by
      cases ys with
      | nil =>
        have he : {x | j :: js.filter (test x) = []} = (∅ : Set Ω) := by ext; simp
        rw [he]
        exact MeasurableSet.empty
      | cons i is =>
        have he : {x | j :: js.filter (test x) = i :: is} =
            { _x : Ω | j = i} ∩ {x | js.filter (test x) = is} := by ext; simp
        rw [he]
        exact (MeasurableSet.const _).inter (ih is)
    have he : {x | (j :: js).filter (test x) = ys} =
        ({x | test x j = true} ∩ {x | j :: js.filter (test x) = ys}) ∪
        ({x | test x j = true}ᶜ ∩ {x | js.filter (test x) = ys}) := by
      ext x
      cases hh : test x j <;> simp [List.filter_cons,hh]
    rw [he]
    exact ((ht j).inter hcons).union ((ht j).compl.inter (ih ys))



private theorem RegionalC1_fibre_measurable_bind {Ω I Y : Type} [MeasurableSpace Ω] [Countable I]
    (choice : Ω → I) (result : I → Ω → Y)
    (hchoice : ∀ i, MeasurableSet {x | choice x = i})
    (hresult : ∀ i y, MeasurableSet {x | result i x = y}) (y : Y) :
    MeasurableSet {x | result (choice x) x = y} := by
  have he : {x | result (choice x) x = y} =
      ⋃ i, {x | choice x = i} ∩ {x | result i x = y} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    exact ⟨fun h => ⟨choice x,rfl,h⟩, fun ⟨i,hi,h⟩ => hi.symm ▸ h⟩
  rw [he]
  exact MeasurableSet.iUnion (fun i => (hchoice i).inter (hresult i y))

private theorem RegionalC1_fibre_measurable_comp {Ω I Y : Type} [MeasurableSpace Ω] [Countable I]
    (choice : Ω → I) (f : I → Y)
    (hchoice : ∀ i, MeasurableSet {x | choice x = i}) (y : Y) :
    MeasurableSet {x | f (choice x) = y} :=
  RegionalC1_fibre_measurable_bind choice (fun i _ => f i) hchoice (fun _ _ => (MeasurableSet.const _)) y

end MetricMinTest.Supplement
end

 
section
namespace MetricMinTest.Supplement



private theorem RegionalC1_twoPhase_fixed_path_fibres {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (d : ι → ι → ℝ) (γ δ : ℝ) (Z : Finset ι) (r : ℝ)
    (w : ι → ℝ) (ord : List ι) (qs : List (Option ι)) :
    let T := twoPhase d γ δ Z r w ord
    (∀ q : Option ι, MeasurableSet {p : T.Ξ × RegionalC1_Tape ι |
       T.next p.1 (RegionalC1_fixedHistory p.2 qs) = q}) ∧
    MeasurableSet {p : T.Ξ × RegionalC1_Tape ι | T.accept p.1 (RegionalC1_fixedHistory p.2 qs) = true} := by
  classical
  intro T
  let Ω := (ℕ → ι) × RegionalC1_Tape ι
  let h (p : Ω) := RegionalC1_fixedHistory p.2 qs
  let L' : ℝ := Real.log (2 / δ)
  let T1 : ℕ := ⌈(8 * L' + 16 * Real.log (regionRatio d γ Z r)) * regionWorkload d γ Z r⌉₊
  let H := (RegionalC1_fixedSlots qs).length
  let score (z j : ι) (x : ℝ) :=
    max (γ - r - d z j) 0 * (x - r - d z j) - (max (γ - r - d z j) 0)^2 / 2
  let stat (z : ι) (h : List (ι × ℝ)) (t : ℕ) :=
    ((h.take t).map (fun p => score z p.1 p.2)).sum
  let pass (p : Ω) (z : ι) := decide (z ∈ Z ∧ ∀ t ≤ T1, stat z ((h p).take T1) t < L')
  let survivors (p : Ω) := ord.filter (pass p)
  let testsFor (xs : List ι) : List (ι × ℝ × ℝ × ℝ × ℕ) :=
    xs.map (fun z => (z, r, γ - r, L',
      ⌈32 * ((γ - r) ^ 2)⁻¹ * (L' + Real.log (xs.length : ℝ))⌉₊))
  let obs (p : Ω) := ((h p).drop T1).map Prod.snd
  have hh (p : Ω) : (h p).length = H := RegionalC1_fixedHistory_length p.2 qs
  have ht (z : ι) : MeasurableSet {p : Ω | pass p z = true} := by
    have he : {p : Ω | pass p z = true} =
        {_p : Ω | z ∈ Z} ∩ (⋂ t : ℕ, {p : Ω |
          t ≤ T1 → stat z ((h p).take T1) t < L'}) := by
      ext p
      simp [pass]
    rw [he]
    refine (MeasurableSet.const _).inter (MeasurableSet.iInter (fun t => ?_))
    by_cases hT : t ≤ T1
    · have hM : Measurable (fun p : Ω => stat z ((h p).take T1) t) := by
        change Measurable (fun p : Ω => ((((h p).take T1).take t).map
          (fun p => score z p.1 p.2)).sum)
        simp only [List.take_take]
        exact RegionalC1_fixedHistory_score_measurable Prod.snd measurable_snd qs (min t T1) (score z)
          (fun j => by unfold score; fun_prop)
      simpa only [hT, true_implies] using measurableSet_lt hM measurable_const
    · simp [hT]
  have hstatus (s : ι ⊕ Bool) : MeasurableSet {p : Ω |
      seqStatus (testsFor (survivors p)) (obs p) = s} := by
    apply RegionalC1_fibre_measurable_bind survivors (fun xs p => seqStatus (testsFor xs) (obs p))
    · exact RegionalC1_filter_fibre_measurable ord pass ht
    · intro xs v
      exact RegionalC1_seqStatus_fibre_measurable (testsFor xs) obs (H-T1)
        (fun p => by simp only [obs, List.length_map, List.length_drop, hh])
        (RegionalC1_fixedHistory_tail_getD_measurable Prod.snd measurable_snd qs T1) v
  constructor
  · intro q
    change MeasurableSet {p : Ω | (if (h p).length < T1 then some (p.1 (h p).length)
      else (seqStatus (testsFor (survivors p)) (obs p)).elim some (fun _ => none)) = q}
    simp only [hh]
    by_cases hshort : H < T1
    · simp only [hshort, if_true]
      apply RegionalC1_fibre_measurable_comp (fun p : Ω => p.1 H) some _ q
      intro j
      have hm : Measurable (fun p : Ω => p.1 H) := measurable_fst.eval
      change MeasurableSet ((fun p : Ω => p.1 H) ⁻¹' {j})
      exact hm (measurableSet_singleton j)
    · simp only [hshort, if_false]
      exact RegionalC1_fibre_measurable_comp _ (fun s : ι ⊕ Bool => s.elim some (fun _ => none))
        hstatus q
  · change MeasurableSet {p : Ω | (if (h p).length < T1 then false
       else (seqStatus (testsFor (survivors p)) (obs p)).elim (fun _ => false) id) = true}
    simp only [hh]
    by_cases hshort : H < T1
    · simp [hshort]
    · simp only [hshort, if_false]
      exact RegionalC1_fibre_measurable_comp _ (fun s : ι ⊕ Bool => s.elim (fun _ => false) id)
        hstatus true

private theorem RegionalC1_twoPhase_cleanupGate_measurable {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (d : ι → ι → ℝ) (γ δ : ℝ) (Z : Finset ι) (r : ℝ)
    (w : ι → ℝ) (ord : List ι) (j : ι) (start m : ℕ) :
    let T := twoPhase d γ δ Z r w ord
    MeasurableSet {p : T.Ξ × RegionalC1_Tape ι | RegionalC1_cleanupGate T p.1 p.2 j start m} := by
  intro T
  exact RegionalC1_cleanupGate_measurable_of_fixed_paths T
    (fun qs => (RegionalC1_twoPhase_fixed_path_fibres d γ δ Z r w ord qs).1) j start m

private theorem RegionalC1_twoPhase_terminal_measurable {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (d : ι → ι → ℝ) (γ δ : ℝ) (Z : Finset ι) (r : ℝ)
    (w : ι → ℝ) (ord : List ι) :
    let T := twoPhase d γ δ Z r w ord
    MeasurableSet {p : T.Ξ × RegionalC1_Tape ι | ∃ n : ℕ, T.next p.1 (T.hist p.1 p.2 n) = none ∧
      T.accept p.1 (T.hist p.1 p.2 n) = true} := by
  intro T
  exact RegionalC1_measurable_terminal_decision_of_fixed_paths T
    (fun qs => (RegionalC1_twoPhase_fixed_path_fibres d γ δ Z r w ord qs).1)
    (fun qs => (RegionalC1_twoPhase_fixed_path_fibres d γ δ Z r w ord qs).2)

end MetricMinTest.Supplement
end

 
section
open MeasureTheory ProbabilityTheory

namespace MetricMinTest.Supplement



private theorem prod_gate_and_tape_event {Seed TapeSpace : Type}
    [MeasurableSpace Seed] [MeasurableSpace TapeSpace]
    (ν : Measure Seed) (μ : Measure TapeSpace) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (G : Set (Seed × TapeSpace)) (C : Set TapeSpace)
    (hG : MeasurableSet G) (hC : MeasurableSet C)
    (hind : ∀ s, μ ((Prod.mk s ⁻¹' G) ∩ C) = μ (Prod.mk s ⁻¹' G) * μ C) :
    (ν.prod μ) (G ∩ (Prod.snd ⁻¹' C)) = (ν.prod μ) G * (ν.prod μ) (Prod.snd ⁻¹' C) := by
  have hpre (s : Seed) : Prod.mk s ⁻¹' (Prod.snd ⁻¹' C) = C := rfl
  have hCprod : (ν.prod μ) (Prod.snd ⁻¹' C) = μ C := by
    rw [Measure.prod_apply (measurable_snd hC)]
    simp_rw [hpre, lintegral_const, measure_univ, mul_one]
  rw [hCprod, Measure.prod_apply (hG.inter (measurable_snd hC)), Measure.prod_apply hG]
  simp_rw [Set.preimage_inter, hpre, hind]
  exact lintegral_mul_const' (μ C) _ (measure_ne_top μ C)

private theorem cleanupGate_independent_crossing_on_tape {ι : Type} [DecidableEq ι] (T : Tester ι)
    (ξ : T.Ξ) (μ : Measure (RegionalC1_Tape ι))
    (hind : iIndepFun (fun (i : ι × ℕ) (ω : RegionalC1_Tape ι) => ω i.1 i.2) μ)
    (j : ι) (start m : ℕ) (a η β : ℝ)
    (hG : MeasurableSet {ω : RegionalC1_Tape ι | RegionalC1_cleanupGate T ξ ω j start m}) :
    let G : Set (RegionalC1_Tape ι) := {ω | RegionalC1_cleanupGate T ξ ω j start m}
    let C : Set (RegionalC1_Tape ι) := {ω | ∃ n : ℕ, 1 ≤ n ∧ β ≤
      oneStreamStat η a (fun t => ω j (m+t)) n}
    μ (G ∩ C) = μ G * μ C := by
  classical
  intro G C
  let R : Set (ι × ℕ) := {i | i.1 = j ∧ m ≤ i.2}
  let S := Rᶜ
  let fill (v : S → ℝ) (i : ι) (k : ℕ) := if h : (i,k) ∈ S then v ⟨(i,k),h⟩ else 0
  let suffix (v : R → ℝ) (t : ℕ) := v ⟨(j,m+t),rfl,Nat.le_add_right _ _⟩
  let A : Set (S → ℝ) := fill ⁻¹' G
  let B : Set (R → ℝ) := suffix ⁻¹' {xs | ∃ n : ℕ, 1 ≤ n ∧ β ≤ oneStreamStat η a xs n}
  have hfill : Measurable fill := by
    apply measurable_pi_lambda
    intro i
    apply measurable_pi_lambda
    intro k
    by_cases h : (i,k) ∈ S
    · simpa only [fill, dif_pos h] using (measurable_pi_apply (⟨(i,k),h⟩ : S))
    · simp [fill,h]
  have hsuffix : Measurable suffix := measurable_pi_lambda _ (fun _ => measurable_pi_apply _)
  have heG : G = (fun (ω : RegionalC1_Tape ι) (i : S) => ω i.1.1 i.1.2) ⁻¹' A := by
    ext ω
    change RegionalC1_cleanupGate T ξ ω j start m ↔ RegionalC1_cleanupGate T ξ (fill (fun i : S => ω i.1.1 i.1.2)) j start m
    apply RegionalC1_cleanupGate_congr_mask
    intro i c hi
    have hh : (i,c) ∈ S := by
      change ¬ (i = j ∧ m ≤ c)
      rintro ⟨he,hmc⟩
      rcases hi with hn | hl
      · exact hn he
      · omega
    simp [fill, hh]
  have heC : C = (fun (ω : RegionalC1_Tape ι) (i : R) => ω i.1.1 i.1.2) ⁻¹' B := rfl
  rw [heG,heC]
  exact RegionalC1_coordinate_blocks_event_product μ (fun (p : ι × ℕ) (ω : RegionalC1_Tape ι) => ω p.1 p.2)
    (fun p => (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)) hind
    S R disjoint_compl_left A B (hfill hG) (hsuffix (RegionalC1_stream_crossing_measurable η a β))

end MetricMinTest.Supplement
end

 
section
namespace MetricMinTest



private theorem labelled_prefix_count {ι : Type} [DecidableEq ι] (h : List (ι × ℝ))
    (j : ι) (start t : ℕ) (hbound : start + t ≤ h.length)
    (labels : ∀ k, k < t → ∀ hk : start + k < h.length, h[start + k].1 = j) :
    (h.take (start+t)).countP (fun p => decide (p.1 = j)) =
      (h.take start).countP (fun p => decide (p.1 = j)) + t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.add_succ, List.take_succ_eq_append_getElem (by omega), List.countP_append]
    rw [ih (by omega) (fun k hk hz => labels k (by omega) hz)]
    have hj := labels t (Nat.lt_succ_self t) (by omega)
    simp [hj, Nat.add_assoc]



private theorem hist_stream_segment {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ)
    (ω : ι → ℕ → ℝ) (N : ℕ) (j : ι) (start len : ℕ)
    (_hbound : start + len ≤ (T.hist ξ ω N).length)
    (labels : ∀ k, k < len → ∀ hk : start+k < (T.hist ξ ω N).length,
      (T.hist ξ ω N)[start+k].1 = j) :
    ∀ k, k < len → ∀ hk : start+k < (T.hist ξ ω N).length,
      (T.hist ξ ω N)[start+k].2 =
        ω j (((T.hist ξ ω N).take start).countP (fun p => decide (p.1 = j)) + k) := by
  intro k hk hkn
  have hh := RegionalC1_hist_coordinate T ξ ω N (start+k) hkn
  dsimp only at hh
  rw [labels k hk hkn] at hh
  rw [labelled_prefix_count _ j start k (by omega) (fun t ht hz => labels t (by omega) hz)] at hh
  exact hh

end MetricMinTest
end

 
section
namespace MetricMinTest



private theorem RegionalC1_hist_replay_label {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ)
    (ω : ι → ℕ → ℝ) (n k : ℕ) (hk : k < (T.hist ξ ω n).length) :
    let h := T.hist ξ ω n
    T.next ξ (h.take k) = some h[k].1 := by
  induction n with
  | zero => simp [Tester.hist] at hk
  | succ n ih =>
    generalize heq : T.hist ξ ω (n + 1) = hnext at hk ⊢
    cases hj : T.next ξ (T.hist ξ ω n) with
    | none =>
      rw [Tester.hist, hj] at heq
      subst hnext
      exact ih hk
    | some j =>
      rw [Tester.hist, hj] at heq
      subst hnext
      let h := T.hist ξ ω n
      let q := (j, ω j (h.countP (fun p => decide (p.1 = j))))
      change k < (h ++ [q]).length at hk
      by_cases hh : k < h.length
      · dsimp only
        rw [List.getElem_append_left hh, List.take_append_of_le_length hh.le]
        exact ih hh
      · have he : k = h.length := by
          simp [List.length_append] at hk
          omega
        subst k
        dsimp only
        rw [List.getElem_append_right (Nat.le_refl _), List.take_append_of_le_length (Nat.le_refl _)]
        simpa using hj

end MetricMinTest
end

 
section
namespace MetricMinTest.Supplement

open Classical in


private theorem twoPhase_accept_forces_labelled_crossing {ι : Type} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] (d : ι → ι → ℝ) (γ δ : ℝ) (Z : Finset ι) (r : ℝ)
    (w : ι → ℝ) (ord : List ι) (ξ : (twoPhase d γ δ Z r w ord).Ξ)
    (ω : ι → ℕ → ℝ) (N : ℕ) (z : ι) (hz : z ∈ Z) (hord : z ∈ ord)
    (hacc : (twoPhase d γ δ Z r w ord).accept ξ ((twoPhase d γ δ Z r w ord).hist ξ ω N) = true) :
  let h := (twoPhase d γ δ Z r w ord).hist ξ ω N
  let L' : ℝ := Real.log (2 / δ)
  let T1 : ℕ := ⌈(8 * L' + 16 * Real.log (regionRatio d γ Z r)) * regionWorkload d γ Z r⌉₊
  let stat : ι → List (ι × ℝ) → ℕ → ℝ := fun z h t =>
    ((h.take t).map (fun p => max (γ - r - d z p.1) 0 * (p.2 - r - d z p.1) -
      (max (γ - r - d z p.1) 0) ^ 2 / 2)).sum
  let survivors : List (ι × ℝ) → List ι := fun h =>
    ord.filter (fun z => decide (z ∈ Z ∧ ∀ t ≤ T1, stat z h t < L'))
  let tests : List (ι × ℝ) → List (ι × ℝ × ℝ × ℝ × ℕ) := fun h =>
    (survivors h).map (fun z => (z, r, γ - r, L',
      ⌈32 * ((γ - r) ^ 2)⁻¹ * (L' + Real.log ((survivors h).length : ℝ))⌉₊))
  (∃ t ≤ T1, L' ≤ stat z (h.take T1) t) ∨
  (∃ q ∈ tests (h.take T1), q.1 = z ∧ ∃ k n : ℕ,
    1 ≤ n ∧ n ≤ q.2.2.2.2 ∧ k+n ≤ ((h.drop T1).map Prod.snd).length ∧
    q.2.2.2.1 ≤ oneStreamStat q.2.2.1 q.2.1
      (fun t => (((h.drop T1).map Prod.snd).drop k).getD t 0) n ∧
    ∀ t, t < n → ∀ ht : T1+k+t < h.length, h[T1+k+t].1 = z) := by
  intro h L' T1 stat survivors tests
  by_cases hh : ∃ t ≤ T1, L' ≤ stat z (h.take T1) t
  · exact Or.inl hh
  · right
    have hzsurvive : z ∈ survivors (h.take T1) := by
      change z ∈ ord.filter _
      rw [List.mem_filter]
      refine ⟨hord, decide_eq_true ?_⟩
      exact ⟨hz, fun t ht => lt_of_not_ge (fun hx => hh ⟨t,ht,hx⟩)⟩
    let q : RegionalC1_Test ι := (z, r, γ - r, L',
      ⌈32 * ((γ - r)^2)⁻¹ * (L' + Real.log ((survivors (h.take T1)).length : ℝ))⌉₊)
    have hq : q ∈ tests (h.take T1) := List.mem_map.mpr ⟨z,hzsurvive,rfl⟩
    change (if h.length < T1 then false else
      (seqStatus (tests (h.take T1)) ((h.drop T1).map Prod.snd)).elim (fun _ => false) id)
      = true at hacc
    split at hacc
    · contradiction
    · have hrun : seqStatus (tests (h.take T1)) ((h.drop T1).map Prod.snd) = Sum.inr true := by
        cases hh : seqStatus (tests (h.take T1)) ((h.drop T1).map Prod.snd) with
        | inl j => simp only [hh, Sum.elim_inl, Bool.false_eq_true] at hacc
        | inr b => exact congrArg Sum.inr (by simpa only [hh, Sum.elim_inr, id_eq] using hacc)
      obtain ⟨k,n,hn,hN,hkn,hstat,hactive⟩ := seqStatus_accept_has_active_interval _ _ hrun q hq
      refine ⟨q,hq,rfl,k,n,hn,hN,hkn,hstat,?_⟩
      intro t ht hv
      have hreplay := RegionalC1_hist_replay_label (twoPhase d γ δ Z r w ord) ξ ω N (T1+k+t) hv
      change (twoPhase d γ δ Z r w ord).next ξ (h.take (T1+k+t)) = some h[T1+k+t].1 at hreplay
      change (if (h.take (T1+k+t)).length < T1 then some (ξ (h.take (T1+k+t)).length)
        else (seqStatus (tests ((h.take (T1+k+t)).take T1))
          (((h.take (T1+k+t)).drop T1).map Prod.snd)).elim some (fun _ => none)) = _ at hreplay
      have hlong : ¬ (h.take (T1+k+t)).length < T1 := by rw [List.length_take]; omega
      rw [if_neg hlong, List.take_take, min_eq_left (by omega : T1 ≤ T1+k+t),
        List.drop_take, List.map_take] at hreplay
      have he : T1+k+t-T1 = k+t := by omega
      rw [he, hactive t ht] at hreplay
      exact (Option.some.inj hreplay).symm

end MetricMinTest.Supplement
end

 
section
open scoped BigOperators

namespace MetricMinTest.Supplement



private theorem oneStreamStat_hist_tail {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ)
    (ω : ι → ℕ → ℝ) (N : ℕ) (j : ι) (start n : ℕ) (η a : ℝ)
    (hb : start+n ≤ (T.hist ξ ω N).length)
    (labels : ∀ t, t < n → ∀ ht : start+t < (T.hist ξ ω N).length,
      (T.hist ξ ω N)[start+t].1 = j) :
    oneStreamStat η a (fun t => (((T.hist ξ ω N).drop start).map Prod.snd).getD t 0) n =
      oneStreamStat η a (fun t => ω j (((T.hist ξ ω N).take start).countP (fun p => decide (p.1 = j)) + t)) n := by
  unfold oneStreamStat
  congr 2
  apply Finset.sum_congr rfl
  intro t ht
  have ht' := Finset.mem_range.mp ht
  have htlen : t < (((T.hist ξ ω N).drop start).map Prod.snd).length := by simp; omega
  dsimp only
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem htlen]
  simp only [Option.getD_some, List.getElem_map, List.getElem_drop]
  exact congrArg (fun x : ℝ => x-a) (hist_stream_segment T ξ ω N j start n hb labels t ht' (by omega))

end MetricMinTest.Supplement
end

 
section
namespace MetricMinTest.Supplement

private theorem seqStatus_accept_has_first_active_interval {ι : Type} (tests : List (RegionalC1_Test ι)) (xs : List ℝ)
    (h : seqStatus tests xs = Sum.inr true) (q : RegionalC1_Test ι) (hq : q ∈ tests)
    (hnd : (tests.map Prod.fst).Nodup) :
    ∃ k n : ℕ, 1 ≤ n ∧ n ≤ q.2.2.2.2 ∧ k+n ≤ xs.length ∧
      q.2.2.2.1 ≤ oneStreamStat q.2.2.1 q.2.1 (fun t => (xs.drop k).getD t 0) n ∧
      (∀ t, t < n → seqStatus tests (xs.take (k+t)) = Sum.inl q.1) ∧
      (∀ t, t < k → seqStatus tests (xs.take t) ≠ Sum.inl q.1) := by
  classical
  induction tests generalizing xs with
  | nil => simp at hq
  | cons p ps ih =>
    rcases p with ⟨j,a,η,β,N⟩
    cases hf : firstCrossing a η β N xs with
    | none =>
      change (match firstCrossing a η β N xs with
        | some m => seqStatus ps (xs.drop m)
        | none => if N ≤ xs.length then Sum.inr false else Sum.inl j) = Sum.inr true at h
      rw [hf] at h
      change (if N ≤ xs.length then Sum.inr false else Sum.inl j) = Sum.inr true at h
      split at h <;> cases h
    | some m =>
      have hres := List.find?_some hf
      have hb : m ≤ xs.length ∧ β ≤ oneStreamStat η a (fun t => xs.getD t 0) m :=
        of_decide_eq_true hres
      have hm := List.mem_range'_1.mp (List.mem_of_find?_eq_some hf)
      have hmN : m ≤ N := by omega
      rcases List.mem_cons.mp hq with he | hmem
      · subst q
        refine ⟨0,m,hm.1,hmN,by omega,by simpa using hb.2,?_,fun t ht => by omega⟩
        intro t ht
        rw [Nat.zero_add]
        have hnone := firstCrossing_take a η β N xs m t hf
        rw [if_neg (Nat.not_le.mpr ht)] at hnone
        exact seqStatus_cons_pending j a η β N ps _ hnone (by simp; omega)
      · rw [seqStatus_cons_crossing j a η β N ps xs m hf] at h
        have hnd' : j ∉ ps.map Prod.fst ∧ (ps.map Prod.fst).Nodup := by simpa using hnd
        have hne : j ≠ q.1 := fun hh => hnd'.1 (hh ▸ List.mem_map.mpr ⟨q,hmem,rfl⟩)
        obtain ⟨k,n,hn,hN,hkn,hex,hqs,hfirst⟩ := ih (xs.drop m) h hmem hnd'.2
        refine ⟨m+k,n,hn,hN,?_,?_,?_,?_⟩
        · simp only [List.length_drop] at hkn
          omega
        · simpa only [List.drop_drop, Nat.add_comm] using hex
        · intro t ht
          have hsome := firstCrossing_take a η β N xs m (m+k+t) hf
          rw [if_pos (by omega)] at hsome
          rw [seqStatus_cons_crossing j a η β N ps _ m hsome, List.drop_take]
          have he : m + k + t - m = k+t := by omega
          rw [he]
          exact hqs t ht
        · intro t ht
          by_cases htm : t < m
          · have hnone := firstCrossing_take a η β N xs m t hf
            rw [if_neg (Nat.not_le.mpr htm)] at hnone
            rw [seqStatus_cons_pending j a η β N ps _ hnone (by simp; omega)]
            exact fun he => hne (Sum.inl.inj he)
          · have hsome := firstCrossing_take a η β N xs m t hf
            rw [if_pos (by omega)] at hsome
            rw [seqStatus_cons_crossing j a η β N ps _ m hsome, List.drop_take]
            exact hfirst (t-m) (by omega)

end MetricMinTest.Supplement
end

 
section
namespace MetricMinTest

private theorem RegionalC1_hist_length_le_or_stopped {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ)
    (ω : ι → ℕ → ℝ) (n : ℕ) :
    (T.hist ξ ω n).length ≤ n ∧
      ((T.hist ξ ω n).length < n → T.next ξ (T.hist ξ ω n) = none) := by
  induction n with
  | zero => simp [Tester.hist]
  | succ n ih =>
    cases hq : T.next ξ (T.hist ξ ω n) with
    | none => simpa [Tester.hist, hq] using ih.1.trans (Nat.le_succ n)
    | some j =>
      have hlen : (T.hist ξ ω n).length = n := by
        by_contra hn
        have hstop := ih.2 (by omega)
        rw [hq] at hstop
        cases hstop
      simp [Tester.hist, hq, hlen]



private theorem RegionalC1_hist_take_eq_hist {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ)
    (ω : ι → ℕ → ℝ) (N k : ℕ) (hk : k ≤ (T.hist ξ ω N).length) :
    (T.hist ξ ω N).take k = T.hist ξ ω k := by
  induction N with
  | zero =>
    have : k = 0 := by simpa [Tester.hist] using hk
    subst k
    rfl
  | succ n ih =>
    cases hq : T.next ξ (T.hist ξ ω n) with
    | none =>
      simp only [Tester.hist, hq] at hk ⊢
      exact ih hk
    | some j =>
      have hh := RegionalC1_hist_length_le_or_stopped T ξ ω n
      have hlen : (T.hist ξ ω n).length = n := by
        by_contra hn
        have hstop := hh.2 (by omega)
        rw [hq] at hstop
        cases hstop
      by_cases hpre : k ≤ (T.hist ξ ω n).length
      · rw [Tester.hist, hq, List.take_append_of_le_length hpre]
        exact ih hpre
      · have : k = n+1 := by
          simp [Tester.hist, hq, hlen] at hk
          omega
        subst k
        exact List.take_of_length_le (RegionalC1_hist_length_le_or_stopped T ξ ω (n+1)).1

end MetricMinTest
end

 
section
namespace MetricMinTest.Supplement

open Classical in


private theorem twoPhase_accept_forces_gated_crossing {ι : Type} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] (d : ι → ι → ℝ) (γ δ : ℝ) (Z : Finset ι) (r : ℝ)
    (w : ι → ℝ) (ord : List ι) (ξ : (twoPhase d γ δ Z r w ord).Ξ)
    (ω : ι → ℕ → ℝ) (N : ℕ) (z : ι) (hz : z ∈ Z) (hord : z ∈ ord) (hnd : ord.Nodup)
    (hacc : (twoPhase d γ δ Z r w ord).accept ξ ((twoPhase d γ δ Z r w ord).hist ξ ω N) = true) :
  let h := (twoPhase d γ δ Z r w ord).hist ξ ω N
  let L' : ℝ := Real.log (2 / δ)
  let T1 : ℕ := ⌈(8 * L' + 16 * Real.log (regionRatio d γ Z r)) * regionWorkload d γ Z r⌉₊
  let stat : ι → List (ι × ℝ) → ℕ → ℝ := fun z h t =>
    ((h.take t).map (fun p => max (γ - r - d z p.1) 0 * (p.2 - r - d z p.1) -
      (max (γ - r - d z p.1) 0) ^ 2 / 2)).sum
  let survivors : List (ι × ℝ) → List ι := fun h =>
    ord.filter (fun z => decide (z ∈ Z ∧ ∀ t ≤ T1, stat z h t < L'))
  let tests : List (ι × ℝ) → List (ι × ℝ × ℝ × ℝ × ℕ) := fun h =>
    (survivors h).map (fun z => (z, r, γ - r, L',
      ⌈32 * ((γ - r) ^ 2)⁻¹ * (L' + Real.log ((survivors h).length : ℝ))⌉₊))
  (∃ t ≤ T1, L' ≤ stat z (h.take T1) t) ∨
  (∃ q ∈ tests (h.take T1), q.1 = z ∧ ∃ k n : ℕ,
    1 ≤ n ∧ n ≤ q.2.2.2.2 ∧ k+n ≤ ((h.drop T1).map Prod.snd).length ∧
    q.2.2.2.1 ≤ oneStreamStat q.2.2.1 q.2.1
      (fun t => (((h.drop T1).map Prod.snd).drop k).getD t 0) n ∧
    (∀ t, t < n → ∀ ht : T1+k+t < h.length, h[T1+k+t].1 = z) ∧
    RegionalC1_cleanupGate (twoPhase d γ δ Z r w ord) ξ ω z T1 (RegionalC1_streamCount z (h.take (T1+k)))) := by
  intro h L' T1 stat survivors tests
  by_cases hh : ∃ t ≤ T1, L' ≤ stat z (h.take T1) t
  · exact Or.inl hh
  · right
    have hzsurvive : z ∈ survivors (h.take T1) := by
      change z ∈ ord.filter _
      rw [List.mem_filter]
      refine ⟨hord, decide_eq_true ?_⟩
      exact ⟨hz, fun t ht => lt_of_not_ge (fun hx => hh ⟨t,ht,hx⟩)⟩
    let q : RegionalC1_Test ι := (z, r, γ - r, L',
      ⌈32 * ((γ - r)^2)⁻¹ * (L' + Real.log ((survivors (h.take T1)).length : ℝ))⌉₊)
    have hq : q ∈ tests (h.take T1) := List.mem_map.mpr ⟨z,hzsurvive,rfl⟩
    change (if h.length < T1 then false else
      (seqStatus (tests (h.take T1)) ((h.drop T1).map Prod.snd)).elim (fun _ => false) id)
      = true at hacc
    split at hacc
    · contradiction
    · have hrun : seqStatus (tests (h.take T1)) ((h.drop T1).map Prod.snd) = Sum.inr true := by
        cases hh : seqStatus (tests (h.take T1)) ((h.drop T1).map Prod.snd) with
        | inl j => simp only [hh, Sum.elim_inl, Bool.false_eq_true] at hacc
        | inr b => exact congrArg Sum.inr (by simpa only [hh, Sum.elim_inr, id_eq] using hacc)
      have htestnd : ((tests (h.take T1)).map Prod.fst).Nodup := by
        change ((survivors (h.take T1)).map _).map Prod.fst |>.Nodup
        rw [List.map_map]
        change ((survivors (h.take T1)).map id).Nodup
        rw [List.map_id]
        exact hnd.filter _
      obtain ⟨k,n,hn,hN,hkn,hstat,hactive,hfirst⟩ :=
        seqStatus_accept_has_first_active_interval _ _ hrun q hq htestnd
      refine ⟨q,hq,rfl,k,n,hn,hN,hkn,hstat,?_,?_⟩
      · intro t ht hv
        have hreplay := RegionalC1_hist_replay_label (twoPhase d γ δ Z r w ord) ξ ω N (T1+k+t) hv
        change (twoPhase d γ δ Z r w ord).next ξ (h.take (T1+k+t)) = some h[T1+k+t].1 at hreplay
        change (if (h.take (T1+k+t)).length < T1 then some (ξ (h.take (T1+k+t)).length)
          else (seqStatus (tests ((h.take (T1+k+t)).take T1))
            (((h.take (T1+k+t)).drop T1).map Prod.snd)).elim some (fun _ => none)) = _ at hreplay
        have hlong : ¬ (h.take (T1+k+t)).length < T1 := by rw [List.length_take]; omega
        rw [if_neg hlong, List.take_take, min_eq_left (by omega : T1 ≤ T1+k+t),
          List.drop_take, List.map_take] at hreplay
        have he : T1+k+t-T1 = k+t := by omega
        rw [he, hactive t ht] at hreplay
        exact (Option.some.inj hreplay).symm

      · have hk : T1+k ≤ h.length := by
          simp only [List.length_map, List.length_drop] at hkn
          omega
        have hnext (u : ℕ) (hu : T1+u ≤ h.length) :
            (twoPhase d γ δ Z r w ord).next ξ ((twoPhase d γ δ Z r w ord).hist ξ ω (T1+u)) =
            (seqStatus (tests (h.take T1)) (((h.drop T1).map Prod.snd).take u)).elim some (fun _ => none) := by
          rw [← RegionalC1_hist_take_eq_hist (twoPhase d γ δ Z r w ord) ξ ω N (T1+u) hu]
          change (if (h.take (T1+u)).length < T1 then some (ξ (h.take (T1+u)).length)
            else (seqStatus (tests ((h.take (T1+u)).take T1))
              (((h.take (T1+u)).drop T1).map Prod.snd)).elim some (fun _ => none)) = _
          have hr : ¬ (h.take (T1+u)).length < T1 := by rw [List.length_take]; omega
          rw [if_neg hr, List.take_take, min_eq_left (by omega : T1 ≤ T1+u),
            List.drop_take, List.map_take, Nat.add_sub_cancel_left]
        refine ⟨T1+k, by omega, ?_, ?_, ?_⟩
        · rw [hnext k hk]
          have hc := hactive 0 (by omega)
          simp only [Nat.add_zero] at hc
          rw [hc]
          rfl
        · rw [RegionalC1_hist_take_eq_hist (twoPhase d γ δ Z r w ord) ξ ω N (T1+k) hk]
        · intro v hv hlt hbad
          let u := v-T1
          have he : T1+u = v := by dsimp [u]; omega
          rw [← he, hnext u (by omega)] at hbad
          apply hfirst u (by omega)
          cases hx : seqStatus (tests (h.take T1)) (((h.drop T1).map Prod.snd).take u) with
          | inl i =>
            rw [hx] at hbad
            exact congrArg Sum.inl (Option.some.inj hbad)
          | inr b => rw [hx] at hbad; cases hbad

end MetricMinTest.Supplement
end

 
section
namespace MetricMinTest.Supplement

open Classical in


private theorem twoPhase_accept_subset_of_gated_stream_crossings {ι : Type} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] (d : ι → ι → ℝ) (γ δ : ℝ) (Z : Finset ι) (r : ℝ)
    (w : ι → ℝ) (ord : List ι) (ξ : (twoPhase d γ δ Z r w ord).Ξ)
    (ω : ι → ℕ → ℝ) (N : ℕ) (z : ι) (hz : z ∈ Z) (hord : z ∈ ord) (hnd : ord.Nodup)
    (hacc : (twoPhase d γ δ Z r w ord).accept ξ ((twoPhase d γ δ Z r w ord).hist ξ ω N) = true) :
  let h := (twoPhase d γ δ Z r w ord).hist ξ ω N
  let L' : ℝ := Real.log (2 / δ)
  let T1 : ℕ := ⌈(8 * L' + 16 * Real.log (regionRatio d γ Z r)) * regionWorkload d γ Z r⌉₊
  let stat : ι → List (ι × ℝ) → ℕ → ℝ := fun z h t =>
    ((h.take t).map (fun p => max (γ - r - d z p.1) 0 * (p.2 - r - d z p.1) -
      (max (γ - r - d z p.1) 0) ^ 2 / 2)).sum
  let survivors : List (ι × ℝ) → List ι := fun h =>
    ord.filter (fun z => decide (z ∈ Z ∧ ∀ t ≤ T1, stat z h t < L'))
  let _tests : List (ι × ℝ) → List (ι × ℝ × ℝ × ℝ × ℕ) := fun h =>
    (survivors h).map (fun z => (z, r, γ - r, L',
      ⌈32 * ((γ - r) ^ 2)⁻¹ * (L' + Real.log ((survivors h).length : ℝ))⌉₊))
  (∃ t ≤ T1, L' ≤ stat z (h.take T1) t) ∨
    (∃ m : ℕ, RegionalC1_cleanupGate (twoPhase d γ δ Z r w ord) ξ ω z T1 m ∧
      ∃ n : ℕ, 1 ≤ n ∧ L' ≤ oneStreamStat (γ-r) r (fun t => ω z (m+t)) n) := by
  intro h L' T1 stat survivors tests
  rcases twoPhase_accept_forces_gated_crossing d γ δ Z r w ord ξ ω N z hz hord hnd hacc with hs | hc
  · exact Or.inl hs
  · right
    obtain ⟨q,hq,hqz,k,n,hn,hN,hkn,he,hlabels,hgate⟩ := hc
    change q ∈ tests (h.take T1) at hq
    obtain ⟨qz,hmem,hqeq⟩ := List.mem_map.mp hq
    subst q
    change qz = z at hqz
    subst qz
    change L' ≤ oneStreamStat (γ-r) r
      (fun t => (((h.drop T1).map Prod.snd).drop k).getD t 0) n at he
    change k+n ≤ ((h.drop T1).map Prod.snd).length at hkn
    have hl : T1+k+n ≤ h.length := by
      simp only [List.length_map, List.length_drop] at hkn
      omega
    refine ⟨RegionalC1_streamCount z (h.take (T1+k)), hgate, n, hn, ?_⟩
    rw [← List.map_drop, List.drop_drop] at he
    have heq := oneStreamStat_hist_tail (twoPhase d γ δ Z r w ord) ξ ω N z (T1+k) n
      (γ-r) r hl hlabels
    exact heq ▸ he

end MetricMinTest.Supplement
end

 
section
open MeasureTheory ProbabilityTheory Function
open scoped ENNReal

namespace MetricMinTest.Supplement



private theorem twoPhase_null_bound_of_single_stage_bounds {ι : Type} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (d : ι → ι → ℝ) (γ δ : ℝ) (Z : Finset ι) (r : ℝ) (w : ι → ℝ) (ord : List ι)
    (j : ι) (hj : j ∈ Z) (hord : j ∈ ord) (hnd : ord.Nodup)
    (ν : ι → Measure ℝ) [∀ j, IsProbabilityMeasure (ν j)]
    (seed : Measure (ℕ → ι)) [IsProbabilityMeasure seed]
    (e₁ e₂ : ℝ≥0∞) :
    let T := twoPhase d γ δ Z r w ord
    let L' := Real.log (2 / δ)
    let T1 : ℕ := ⌈(8 * L' + 16 * Real.log (regionRatio d γ Z r)) * regionWorkload d γ Z r⌉₊
    let σ := Measure.infinitePi (fun j => Measure.infinitePi (fun _ : ℕ => ν j))
    let S : Set ((ℕ → ι) × RegionalC1_Tape ι) := {p | ∃ t ≤ T1, L' ≤
      (((T.hist p.1 p.2 T1).take t).map (fun q =>
      max (γ - r - d j q.1) 0 * (q.2 - r - d j q.1) -
      (max (γ - r - d j q.1) 0)^2 / 2)).sum}
    (seed.prod σ) S ≤ e₁ →
    Measure.infinitePi (fun _ : ℕ => ν j)
      {xs : ℕ → ℝ | ∃ n : ℕ, 1 ≤ n ∧ L' ≤ oneStreamStat (γ-r) r xs n} ≤ e₂ →
    (seed.prod σ) {p : (ℕ → ι) × RegionalC1_Tape ι | ∃ n : ℕ,
      T.accept p.1 (T.hist p.1 p.2 n) = true} ≤ e₁+e₂ := by
  classical
  intro T L' T1 σ S hs hc
  let G (m : ℕ) : Set ((ℕ → ι) × RegionalC1_Tape ι) := {p | RegionalC1_cleanupGate T p.1 p.2 j T1 m}
  let C₀ (m : ℕ) : Set (RegionalC1_Tape ι) := {ω | ∃ n : ℕ, 1 ≤ n ∧ L' ≤
    oneStreamStat (γ-r) r (fun t => ω j (m+t)) n}
  let C (m : ℕ) : Set ((ℕ → ι) × RegionalC1_Tape ι) := Prod.snd ⁻¹' C₀ m
  have hG (m : ℕ) : MeasurableSet (G m) := RegionalC1_twoPhase_cleanupGate_measurable d γ δ Z r w ord j T1 m
  have hGd : Pairwise (Disjoint on G) := by
    intro m n hne
    refine Set.disjoint_left.2 ?_
    intro p hm hn
    exact hne (RegionalC1_cleanupGate_offset_unique T p.1 p.2 j T1 m n hm hn)
  have hTape : iIndepFun (fun (i : ι × ℕ) (ω : RegionalC1_Tape ι) => ω i.1 i.2) σ :=
    iIndepFun_uncurry_infinitePi' (X := fun _ _ x => x) (fun j _ => ν j)
      (fun _ _ => measurable_id)
  have hC₀ (m : ℕ) : MeasurableSet (C₀ m) := by
    let f : RegionalC1_Tape ι → (ℕ → ℝ) := fun ω t => ω j (m+t)
    have hf : Measurable f := measurable_pi_lambda _
      (fun t => (measurable_pi_apply (m+t)).comp (measurable_pi_apply j))
    change MeasurableSet (f ⁻¹' {xs | ∃ n : ℕ, 1 ≤ n ∧ L' ≤ oneStreamStat (γ-r) r xs n})
    exact hf (RegionalC1_stream_crossing_measurable (γ-r) r L')
  have hind (k : ℕ) : (seed.prod σ) (G k ∩ C k) =
      (seed.prod σ) (G k) * (seed.prod σ) (C k) := by
    apply prod_gate_and_tape_event seed σ (G k) (C₀ k) (hG k) (hC₀ k)
    intro ξ
    exact cleanupGate_independent_crossing_on_tape T ξ σ hTape j T1 k r (γ-r) L'
      ((measurable_const.prodMk measurable_id) (hG k))
  have hcross (m : ℕ) : (seed.prod σ) (C m) ≤ e₂ := by
    rw [Measure.prod_apply (measurable_snd (hC₀ m))]
    change (∫⁻ _ : ℕ → ι, σ (C₀ m) ∂seed) ≤ e₂
    rw [lintegral_const, measure_univ, mul_one]
    let B : Set (ℕ → ℝ) := {xs | ∃ n : ℕ, 1 ≤ n ∧ L' ≤
      oneStreamStat (γ-r) r (fun t => xs (m+t)) n}
    have hB : MeasurableSet B := by
      let f : (ℕ → ℝ) → (ℕ → ℝ) := fun xs t => xs (m+t)
      have hf : Measurable f := measurable_pi_lambda _ (fun t => measurable_pi_apply (m+t))
      change MeasurableSet (f ⁻¹' {xs | ∃ n : ℕ, 1 ≤ n ∧ L' ≤ oneStreamStat (γ-r) r xs n})
      exact hf (RegionalC1_stream_crossing_measurable (γ-r) r L')
    change σ ((fun ω : RegionalC1_Tape ι => ω j) ⁻¹' B) ≤ e₂
    rw [← Measure.map_apply (measurable_pi_apply j) hB]
    change (Measure.infinitePi (fun k => Measure.infinitePi (fun _ : ℕ => ν k))).map
      (fun ω : RegionalC1_Tape ι => ω j) B ≤ e₂
    rw [Measure.infinitePi_map_eval, RegionalC1_iid_tail_crossing_measure]
    exact hc
  apply two_stage_false_acceptance_bound (seed.prod σ) (by simp) _ S G C _ _ _ hs hG hGd hind hcross
  intro p hp
  obtain ⟨N,hacc⟩ := hp
  have hlen : T1 ≤ (T.hist p.1 p.2 N).length := by
    by_contra hn
    change (if (T.hist p.1 p.2 N).length < T1 then false else _) = true at hacc
    rw [if_pos (Nat.lt_of_not_ge hn)] at hacc
    cases hacc
  rcases twoPhase_accept_subset_of_gated_stream_crossings d γ δ Z r w ord p.1 p.2 N
      j hj hord hnd hacc with hscreen | hcleanup
  · left
    obtain ⟨t,ht,he⟩ := hscreen
    refine ⟨t,ht,?_⟩
    change L' ≤ (((((T.hist p.1 p.2 N).take T1).take t).map (fun q =>
      max (γ - r - d j q.1) 0 * (q.2 - r - d j q.1) -
      (max (γ - r - d j q.1) 0)^2 / 2)).sum) at he
    rwa [RegionalC1_hist_take_eq_hist T p.1 p.2 N T1 hlen] at he
  · right
    obtain ⟨m,hm,hc'⟩ := hcleanup
    exact Set.mem_iUnion.2 ⟨m,hm,hc'⟩

end MetricMinTest.Supplement
end

 
section
open scoped BigOperators

namespace MetricMinTest.Supplement



private theorem screen_history_eq_stat {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    (d : ι → ι → ℝ) (γ δ : ℝ) (Z : Finset ι) (r : ℝ) (w : ι → ℝ) (ord : List ι)
    (ξ : (twoPhase d γ δ Z r w ord).Ξ) (ω : RegionalC1_Tape ι) (z : ι) :
    let T := twoPhase d γ δ Z r w ord
    let T1 : ℕ := ⌈(8 * Real.log (2 / δ) + 16 * Real.log (regionRatio d γ Z r)) *
      regionWorkload d γ Z r⌉₊
    ∀ t ≤ T1,
      ((((T.hist ξ ω T1).take t).map (fun q =>
      max (γ - r - d z q.1) 0 * (q.2 - r - d z q.1) -
      (max (γ - r - d z q.1) 0)^2 / 2)).sum) = screenStat d γ r z ξ ω t := by
  intro T T1
  let I : ℕ → ι := ξ
  let h (n : ℕ) := T.hist ξ ω n
  let score (q : ι × ℝ) : ℝ := max (γ - r - d z q.1) 0 * (q.2 - r - d z q.1) -
    (max (γ - r - d z q.1) 0)^2 / 2
  have step (n : ℕ) (hn : n < T1) (hl : (h n).length = n) :
      h (n+1) = h n ++ [(ξ n, ω (ξ n) (RegionalC1_streamCount (ξ n) (h n)))] := by
    have hnext : T.next ξ (h n) = some (ξ n) := by
      change ((twoPhase d γ δ Z r w ord).next ξ (h n)) = _
      unfold twoPhase
      dsimp only
      rw [hl, if_pos hn]
    change T.hist ξ ω (n+1) = _
    rw [Tester.hist, hnext]
    rfl
  have length_eq (n : ℕ) (hn : n ≤ T1) : (h n).length = n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [step n (by omega) (ih (by omega))]
      simp [ih (by omega : n ≤ T1)]
  have clock (n : ℕ) (hn : n ≤ T1) (i : ι) :
      RegionalC1_streamCount i (h n) = ((Finset.range n).filter (fun k => I k = i)).card := by
    induction n with
    | zero => simp [h, Tester.hist, RegionalC1_streamCount]
    | succ n ih =>
      rw [step n (by omega) (length_eq n (by omega))]
      simp only [RegionalC1_streamCount, List.countP_append, List.countP_cons, List.countP_nil, zero_add,
        decide_eq_true_eq]
      change RegionalC1_streamCount i (h n) + (if ξ n = i then 1 else 0) = _
      rw [ih (by omega), Finset.range_add_one, Finset.filter_insert]
      change _ + (if I n = i then 1 else 0) = _
      by_cases he : I n = i
      · simp [he]
      · simp [he]
  have hsum (t : ℕ) (ht : t ≤ T1) :
      ((h t).map score).sum = screenStat d γ r z ξ ω t := by
    induction t with
    | zero => simp [h, Tester.hist, screenStat]
    | succ t ih =>
      rw [step t (by omega) (length_eq t (by omega)), List.map_append, List.sum_append,
        ih (by omega), clock t (by omega)]
      simp only [screenStat, Finset.sum_range_succ, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero, screenObs, score]
      rfl
  intro t ht
  change (((h T1).take t).map score).sum = _
  rw [RegionalC1_hist_take_eq_hist T ξ ω T1 t (by simpa [h, length_eq T1 le_rfl] using ht)]
  exact hsum t ht

end MetricMinTest.Supplement
end

 
section
open MeasureTheory
open scoped ENNReal

namespace MetricMinTest.Supplement



private theorem crossing_probability_of_finite_horizons
    (μ : Measure (ℕ → ℝ)) (η a β : ℝ) (e : ℝ≥0∞)
    (hf : ∀ N : ℕ, μ {xs | oneStreamTime η a β xs ≤ (N : ℕ∞)} ≤ e) :
    μ {xs | ∃ n : ℕ, 1 ≤ n ∧ β ≤ oneStreamStat η a xs n} ≤ e := by
  let A (N : ℕ) : Set (ℕ → ℝ) := {xs | ∃ n ≤ N, 1 ≤ n ∧ β ≤ oneStreamStat η a xs n}
  have hm : Monotone A := fun _ _ hab _ ⟨n,hn,h⟩ => ⟨n,hn.trans hab,h⟩
  have he : {xs : ℕ → ℝ | ∃ n : ℕ, 1 ≤ n ∧ β ≤ oneStreamStat η a xs n} =
      ⋃ N, A N := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, A]
    exact ⟨fun ⟨n,hn⟩ => ⟨n,n,le_rfl,hn⟩, fun ⟨N,n,hn,h⟩ => ⟨n,h⟩⟩
  rw [he, hm.measure_iUnion]
  apply iSup_le
  intro N
  refine (measure_mono ?_).trans (hf N)
  rintro x ⟨n,hn,h⟩
  change oneStreamTime η a β x ≤ (N : ℕ∞)
  unfold oneStreamTime
  exact iInf_le_of_le n (iInf_le_of_le h (by exact_mod_cast hn))



private theorem twoPhase_null_of_paper_bounds {ι : Type} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (d : ι → ι → ℝ) (γ δ : ℝ) (Z : Finset ι) (r : ℝ) (w : ι → ℝ) (ord : List ι)
    (j : ι) (hj : j ∈ Z) (hord : j ∈ ord) (hnd : ord.Nodup) (P : Instance ι)
    (hδ : 0 < δ)
    [IsProbabilityMeasure (Measure.infinitePi (fun _ : ℕ => drawLaw w))]
    (hs : ((Measure.infinitePi (fun _ : ℕ => drawLaw w)).prod (streamLaw P))
      {p | (Real.log (2 / δ) : EReal) ≤ ⨆ t : ℕ, ((screenStat d γ r j p.1 p.2 t : ℝ) : EReal)}
      ≤ ENNReal.ofReal (Real.exp (-Real.log (2/δ))))
    (hc : ∀ N : ℕ, Measure.infinitePi (fun _ : ℕ => P.law j)
      {xs | oneStreamTime (γ-r) r (Real.log (2/δ)) xs ≤ (N : ℕ∞)}
      ≤ ENNReal.ofReal (Real.exp (-Real.log (2/δ)))) :
    let T := twoPhase d γ δ Z r w ord
    (T.μξ.prod (streamLaw P)) {p | T.Accepts p.1 p.2} ≤ ENNReal.ofReal δ := by
  intro T
  let E := ENNReal.ofReal (Real.exp (-Real.log (2/δ)))
  have ha := twoPhase_null_bound_of_single_stage_bounds d γ δ Z r w ord j hj hord hnd
    P.law (Measure.infinitePi (fun _ : ℕ => drawLaw w)) E E
  have hca := crossing_probability_of_finite_horizons _ (γ-r) r (Real.log (2/δ)) E hc
  have H := ha (by
    refine (measure_mono ?_).trans hs
    rintro p ⟨t,ht,he⟩
    rw [screen_history_eq_stat d γ δ Z r w ord p.1 p.2 j t ht] at he
    exact (EReal.coe_le_coe_iff.2 he).trans (le_iSup (fun t =>
      (screenStat d γ r j p.1 p.2 t : EReal)) t)) hca
  have hex : Real.exp (-Real.log (2/δ)) = δ / 2 := by
    rw [Real.exp_neg, Real.exp_log (by positivity)]
    simp [div_eq_mul_inv, mul_comm]
  have hE : E+E = ENNReal.ofReal δ := by
    unfold E
    rw [hex, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  rw [hE] at H
  have hsub : {p : T.Ξ × RegionalC1_Tape ι | T.Accepts p.1 p.2} ⊆
      {p : T.Ξ × RegionalC1_Tape ι | ∃ n : ℕ, T.accept p.1 (T.hist p.1 p.2 n) = true} := by
    rintro p ⟨n,hn,ha'⟩
    exact ⟨n,ha'⟩
  exact (measure_mono hsub).trans H

end MetricMinTest.Supplement
end

 
section
open scoped BigOperators ENNReal
open MeasureTheory

namespace MetricMinTest.Supplement

private theorem drawLaw_probability {ι : Type} [Fintype ι] [MeasurableSpace ι] (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hW : 0 < ∑ i, w i) : IsProbabilityMeasure (drawLaw w) := by
  classical
  apply isProbabilityMeasure_iff.2
  unfold drawLaw
  let f (i : ι) := ENNReal.ofReal (w i / ∑ j, w j) • Measure.dirac i
  have he (s : Finset ι) : (∑ i ∈ s, f i) Set.univ = ∑ i ∈ s, f i Set.univ := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => simp only [Finset.sum_insert hi, Measure.add_apply, ih]
  change (∑ i, f i) Set.univ = 1
  rw [he]
  simp only [f, Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => div_nonneg (hw i) hW.le),
    ← Finset.sum_div, div_self hW.ne', ENNReal.ofReal_one]

private theorem workload_allocation_positive {ι : Type} [Fintype ι] (w a : ι → ℝ)
    (hw : ∀ j, 0 ≤ w j) (hf : 1 ≤ ∑ j, w j * a j) : 0 < ∑ j, w j := by
  classical
  by_contra hW
  have hz : ∀ j, w j = 0 := by
    intro j
    have hle : w j ≤ ∑ k, w k := Finset.single_le_sum (fun k _ => hw k) (Finset.mem_univ j)
    exact le_antisymm (hle.trans (le_of_not_gt hW)) (hw j)
  simp [hz] at hf
  linarith

private theorem violating_cover_bad_center {ι : Type} (P : Instance ι) (d : ι → ι → ℝ)
    (Z : Finset ι) (r : ℝ) (hC : IsRCover d Z r) (hP : InClass d P)
    (hbad : IsViolating P) : ∃ j ∈ Z, P.mean j < r := by
  obtain ⟨i,hi⟩ := hbad
  obtain ⟨j,hj,hij⟩ := hC.2 i
  have h := (neg_abs_le (P.mean i - P.mean j)).trans' (neg_le_neg ((hP i j).trans hij))
  exact ⟨j,hj,by linarith⟩

end MetricMinTest.Supplement
end

 
section
open MeasureTheory
open scoped ENNReal

namespace MetricMinTest.Supplement

private theorem RegionalC1_measurable_stopTime_of_fixed_paths {ι : Type} [DecidableEq ι] [Countable ι]
    (T : Tester ι)
    (hnext : ∀ (qs : List (Option ι)) (q : Option ι),
      MeasurableSet {p : T.Ξ × RegionalC1_Tape ι | T.next p.1 (RegionalC1_fixedHistory p.2 qs) = q}) :
    Measurable (fun p : T.Ξ × RegionalC1_Tape ι => (T.stopTime p.1 p.2 : ℝ≥0∞)) := by
  classical
  simp only [Tester.stopTime, ENat.toENNReal_iInf]
  apply Measurable.iInf
  intro n
  let Ω := T.Ξ × RegionalC1_Tape ι
  have he : (fun p : Ω => ⨅ (_ : T.next p.1 (T.hist p.1 p.2 n) = none),
      ((n : ℕ∞) : ℝ≥0∞)) =
      (fun p : Ω => if T.next p.1 (T.hist p.1 p.2 n) = none then
        ((n : ℕ∞) : ℝ≥0∞) else ⊤) := by
    funext p
    by_cases h : T.next p.1 (T.hist p.1 p.2 n) = none <;> simp [h]
  rw [he]
  apply Measurable.ite _ measurable_const measurable_const
  exact RegionalC1_hist_event_measurable_of_fixed_paths T hnext (fun ξ _ h => T.next ξ h = none)
    (fun qs => hnext qs none) n

private theorem RegionalC1_twoPhase_stopTime_measurable {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (d : ι → ι → ℝ) (γ δ : ℝ) (Z : Finset ι) (r : ℝ)
    (w : ι → ℝ) (ord : List ι) :
    let T := twoPhase d γ δ Z r w ord
    Measurable (fun p : T.Ξ × RegionalC1_Tape ι => (T.stopTime p.1 p.2 : ℝ≥0∞)) := by
  intro T
  exact RegionalC1_measurable_stopTime_of_fixed_paths T
    (fun qs => (RegionalC1_twoPhase_fixed_path_fibres d γ δ Z r w ord qs).1)

end MetricMinTest.Supplement
end

 
section
open MeasureTheory
open scoped BigOperators ENNReal

namespace MetricMinTest.Supplement



private theorem twoPhase_null_for_violating {ι : Type} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (d : ι → ι → ℝ) (γ δ : ℝ) (Z : Finset ι) (r : ℝ) (w : ι → ℝ) (ord : List ι)
    (hord : ∀ j, j ∈ ord) (hnd : ord.Nodup) (P : Instance ι) (hP : InClass d P)
    (hδ : 0 < δ) (hC : IsRCover d Z r) (hbad : IsViolating P)
    (hw : ∀ i, 0 ≤ w i)
    (hf : ∀ z ∈ Z, 1 ≤ ∑ j, w j * (max (γ-r-d z j) 0)^2)
    (hB : ∀ j ∈ Z, P.mean j < r →
      ((Measure.infinitePi (fun _ : ℕ => drawLaw w)).prod (streamLaw P))
      {p | (Real.log (2 / δ) : EReal) ≤ ⨆ t : ℕ, ((screenStat d γ r j p.1 p.2 t : ℝ) : EReal)}
      ≤ ENNReal.ofReal (Real.exp (-Real.log (2/δ))))
    (hA : ∀ j ∈ Z, P.mean j < r → ∀ N : ℕ, Measure.infinitePi (fun _ : ℕ => P.law j)
      {xs | oneStreamTime (γ-r) r (Real.log (2/δ)) xs ≤ (N : ℕ∞)}
      ≤ ENNReal.ofReal (Real.exp (-Real.log (2/δ)))) :
    let T := twoPhase d γ δ Z r w ord
    (T.μξ.prod (streamLaw P)) {p | T.Accepts p.1 p.2} ≤ ENNReal.ofReal δ := by
  obtain ⟨j,hj,hjr⟩ := violating_cover_bad_center P d Z r hC hP hbad
  have hW : 0 < ∑ i,w i := workload_allocation_positive w _ hw (hf j hj)
  letI : IsProbabilityMeasure (drawLaw w) := drawLaw_probability w hw hW
  exact twoPhase_null_of_paper_bounds d γ δ Z r w ord j hj (hord j) hnd P hδ
    (hB j hj hjr) (hA j hj hjr)

end MetricMinTest.Supplement
end

 
section
namespace MetricMinTest.Supplement



private theorem screening_cleanup_cost_constants
    (H η L L' logρ : ℝ) (hH : 0 < H) (hη : η ∈ Set.Ioc (0 : ℝ) (1/4))
    (hHη : 1 ≤ H * η^2) (hL : 2 * Real.log 2 ≤ L)
    (hL' : L' = L + Real.log 2) :
    (8*L'+16*logρ)*H + 1 + 2*(L'+η)*H ≤ H*(15*L+16*logρ+1) := by
  have hηsq : η^2 ≤ 1/16 := by
    have hh := mul_le_mul hη.2 hη.2 hη.1.le (by norm_num : (0 : ℝ) ≤ 1/4)
    nlinarith
  have hH16 : 16 ≤ H := by
    have hh := mul_le_mul_of_nonneg_left hηsq hH.le
    linarith
  have hclean : 2*η*H + 1 ≤ H := by
    have hh := mul_le_mul_of_nonneg_right hη.2 hH.le
    nlinarith
  have hlog : 10*L' ≤ 15*L := by rw [hL']; linarith
  have hlog' := mul_le_mul_of_nonneg_right hlog hH.le
  nlinarith

end MetricMinTest.Supplement
end

 
section
namespace MetricMinTest.Supplement



private theorem twoPhase_screening_replay {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    (d : ι → ι → ℝ) (γ δ : ℝ) (Z : Finset ι) (r : ℝ) (w : ι → ℝ) (ord : List ι)
    (ξ : (twoPhase d γ δ Z r w ord).Ξ) (ω : ι → ℕ → ℝ) (N k : ℕ)
    (hk : k < ((twoPhase d γ δ Z r w ord).hist ξ ω N).length)
    (hs : k < ⌈(8 * Real.log (2 / δ) + 16 * Real.log (regionRatio d γ Z r)) *
      regionWorkload d γ Z r⌉₊) :
    let T := twoPhase d γ δ Z r w ord
    let h := T.hist ξ ω N
    h[k] = (ξ k, ω (ξ k) ((h.take k).countP (fun p => decide (p.1 = ξ k)))) := by
  intro T h
  have hreplay := RegionalC1_hist_replay_label T ξ ω N k hk
  dsimp only at hreplay
  have htake : (h.take k).length = k := by rw [List.length_take, min_eq_left hk.le]
  have hnext : T.next ξ (h.take k) = some (ξ k) := by
    change (twoPhase d γ δ Z r w ord).next ξ (h.take k) = _
    unfold twoPhase
    dsimp only
    rw [htake, if_pos hs]
  rw [hnext] at hreplay
  have hj : h[k].1 = ξ k := (Option.some.inj hreplay).symm
  have hsnd := RegionalC1_hist_coordinate T ξ ω N k hk
  change h[k].2 = ω h[k].1 ((h.take k).countP (fun p => decide (p.1 = h[k].1))) at hsnd
  rw [hj] at hsnd
  exact Prod.ext hj hsnd

end MetricMinTest.Supplement
end

 
section
namespace MetricMinTest.Supplement

open Classical in


private theorem twoPhase_accept_forces_stream_crossing {ι : Type} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] (d : ι → ι → ℝ) (γ δ : ℝ) (Z : Finset ι) (r : ℝ)
    (w : ι → ℝ) (ord : List ι) (ξ : (twoPhase d γ δ Z r w ord).Ξ)
    (ω : ι → ℕ → ℝ) (N : ℕ) (z : ι) (hz : z ∈ Z) (hord : z ∈ ord)
    (hacc : (twoPhase d γ δ Z r w ord).accept ξ ((twoPhase d γ δ Z r w ord).hist ξ ω N) = true) :
  let h := (twoPhase d γ δ Z r w ord).hist ξ ω N
  let L' : ℝ := Real.log (2 / δ)
  let T1 : ℕ := ⌈(8 * L' + 16 * Real.log (regionRatio d γ Z r)) * regionWorkload d γ Z r⌉₊
  let stat : ι → List (ι × ℝ) → ℕ → ℝ := fun z h t =>
    ((h.take t).map (fun p => max (γ - r - d z p.1) 0 * (p.2 - r - d z p.1) -
      (max (γ - r - d z p.1) 0) ^ 2 / 2)).sum
  let survivors : List (ι × ℝ) → List ι := fun h =>
    ord.filter (fun z => decide (z ∈ Z ∧ ∀ t ≤ T1, stat z h t < L'))
  let _tests : List (ι × ℝ) → List (ι × ℝ × ℝ × ℝ × ℕ) := fun h =>
    (survivors h).map (fun z => (z, r, γ - r, L',
      ⌈32 * ((γ - r) ^ 2)⁻¹ * (L' + Real.log ((survivors h).length : ℝ))⌉₊))
  (∃ t ≤ T1, L' ≤ stat z (h.take T1) t) ∨
    (∃ k n : ℕ, 1 ≤ n ∧ T1+k+n ≤ h.length ∧
      L' ≤ oneStreamStat (γ-r) r
        (fun t => ω z (((h.take (T1+k)).countP (fun p => decide (p.1 = z))) + t)) n) := by
  intro h L' T1 stat survivors tests
  rcases twoPhase_accept_forces_labelled_crossing d γ δ Z r w ord ξ ω N z hz hord hacc with hs | hc
  · exact Or.inl hs
  · right
    obtain ⟨q,hq,hqz,k,n,hn,hN,hkn,he,hlabels⟩ := hc
    change q ∈ tests (h.take T1) at hq
    obtain ⟨qz,hmem,hqeq⟩ := List.mem_map.mp hq
    subst q
    change qz = z at hqz
    subst qz
    change L' ≤ oneStreamStat (γ-r) r
      (fun t => (((h.drop T1).map Prod.snd).drop k).getD t 0) n at he
    change k+n ≤ ((h.drop T1).map Prod.snd).length at hkn
    have hl : T1+k+n ≤ h.length := by
      simp only [List.length_map, List.length_drop] at hkn
      omega
    refine ⟨k,n,hn,hl,?_⟩
    rw [← List.map_drop, List.drop_drop] at he
    have heq := oneStreamStat_hist_tail (twoPhase d γ δ Z r w ord) ξ ω N z (T1+k) n
      (γ-r) r hl hlabels
    exact heq ▸ he

end MetricMinTest.Supplement
end

 
section
open MeasureTheory
open scoped ENNReal BigOperators

namespace MetricMinTest.Supplement



private theorem screen_survival_of_moment {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (S : Ω → ℝ) (hm : Measurable S) (L H ρ : ℝ) (hH : 0 < H) (hρ : 0 < ρ)
    (t : ℕ) (ht : (8*L + 16*Real.log ρ)*H ≤ (t : ℝ))
    (hf : ∫⁻ p, ENNReal.ofReal (Real.exp (-(S p)/2)) ∂μ ≤
      ENNReal.ofReal (Real.exp (-(t : ℝ)/(16*H)))) :
    μ {p | S p < L} ≤ ENNReal.ofReal ρ⁻¹ := by
  let f (p : Ω) := ENNReal.ofReal (Real.exp (-(S p)/2))
  let a := ENNReal.ofReal (Real.exp (-L/2))
  have hm' : Measurable f := by unfold f; fun_prop
  have ha : a ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  have hatop : a ≠ ⊤ := ENNReal.ofReal_ne_top
  have hsub : {p | S p < L} ⊆ {p | a ≤ f p} := by
    intro p hp
    change S p < L at hp
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith))
  calc
    _ ≤ μ {p | a ≤ f p} := measure_mono hsub
    _ ≤ (∫⁻ p, f p ∂μ) / a := meas_ge_le_lintegral_div hm'.aemeasurable ha hatop
    _ ≤ ENNReal.ofReal (Real.exp (-(t : ℝ)/(16*H))) / a := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul' hf le_rfl
    _ ≤ _ := by
      dsimp only [a]
      rw [← ENNReal.ofReal_div_of_pos (Real.exp_pos _), ← Real.exp_sub]
      apply ENNReal.ofReal_le_ofReal
      have hr : Real.exp (-Real.log ρ) = ρ⁻¹ := by rw [Real.exp_neg, Real.exp_log hρ]
      rw [← hr, Real.exp_le_exp]
      have hh : L/2+Real.log ρ ≤ (t : ℝ)/(16*H) :=
        (le_div_iff₀ (by positivity)).2 (by nlinarith)
      simp only [neg_div]
      linarith

open Classical in


private theorem expected_survivor_count {Ω ι : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) (Z : Finset ι) (G : ι → Set Ω) (q : ℝ≥0∞)
    (hm : ∀ i ∈ Z, MeasurableSet (G i)) (hp : ∀ i ∈ Z, μ (G i) ≤ q) :
    (∫⁻ x, ((Z.filter (fun i => x ∈ G i)).card : ℝ≥0∞) ∂μ) ≤ (Z.card : ℝ≥0∞)*q := by
  classical
  have he (x : Ω) : ((Z.filter (fun i => x ∈ G i)).card : ℝ≥0∞) =
      ∑ i ∈ Z, (G i).indicator (fun _ => (1 : ℝ≥0∞)) x := by
    simp only [Set.indicator]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  simp_rw [he]
  rw [lintegral_finsetSum Z (fun i hi => measurable_const.indicator (hm i hi))]
  calc
    _ = ∑ i ∈ Z, μ (G i) := Finset.sum_congr rfl (fun i hi => lintegral_indicator_one (hm i hi))
    _ ≤ ∑ _i ∈ Z, q := Finset.sum_le_sum hp
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

end MetricMinTest.Supplement
end

 
section
open MeasureTheory
open scoped ENNReal BigOperators

namespace MetricMinTest.Supplement

open Classical in


private theorem expected_survivors_le_workload {Ω ι : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) (Z : Finset ι) (G : ι → Set Ω)
    (H η : ℝ) (hH : 0 < H) (hη : 0 < η) (hZ : Z.Nonempty)
    (hm : ∀ i ∈ Z, MeasurableSet (G i))
    (hp : ∀ i ∈ Z, μ (G i) ≤ ENNReal.ofReal ((Z.card : ℝ) * (η^2)⁻¹ / H)⁻¹) :
    (∫⁻ x, ((Z.filter (fun i => x ∈ G i)).card : ℝ≥0∞) ∂μ) ≤
      ENNReal.ofReal (H*η^2) := by
  classical
  let ρ := (Z.card : ℝ) * (η^2)⁻¹ / H
  have hc : 0 < (Z.card : ℝ) := by exact_mod_cast hZ.card_pos
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hreal : (Z.card : ℝ) * ρ⁻¹ = H * η^2 := by
    unfold ρ
    field_simp
  calc
    _ ≤ (Z.card : ℝ≥0∞) * ENNReal.ofReal ρ⁻¹ :=
      expected_survivor_count μ Z G _ hm hp
    _ = _ := by
      conv_lhs => lhs; rw [← ENNReal.ofReal_natCast]
      rw [← ENNReal.ofReal_mul hc.le, hreal]

end MetricMinTest.Supplement
end

 
section
namespace MetricMinTest.Supplement



private theorem cleanup_cap_meets_single_stream_bound (δ η : ℝ) (M : ℕ)
    (hδ : δ ∈ Set.Ioc (0 : ℝ) (1/4)) (hη : 0 < η) (hM : 0 < M) :
    let β := Real.log (2 / δ)
    let ε := δ / (2 * (M : ℝ))
    let N : ℕ := ⌈32 * (η^2)⁻¹ * (β + Real.log (M : ℝ))⌉₊
    0 < ε ∧ max (4*β) (32*Real.log (1/ε)) ≤ (N : ℝ)*η^2 := by
  intro β ε N
  have hδpos : 0 < δ := hδ.1
  have hm : 0 < (M : ℝ) := by exact_mod_cast hM
  have hm1 : 1 ≤ (M : ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hM.ne')
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hβ : 0 ≤ β := Real.log_nonneg ((le_div_iff₀ hδ.1).2 (by linarith [hδ.2]))
  have hlog : Real.log (1/ε) = β + Real.log (M : ℝ) := by
    have he : 1 / ε = (2/δ)*(M : ℝ) := by dsimp [ε]; field_simp
    rw [he, Real.log_mul (by positivity) hm.ne']
  have hη2 : 0 < η^2 := by positivity
  have hcap : 32 * (η^2)⁻¹ * (β+Real.log (M : ℝ)) ≤ (N : ℝ) := Nat.le_ceil _
  have hmul := mul_le_mul_of_nonneg_right hcap hη2.le
  have he : 32 * (η^2)⁻¹ * (β+Real.log (M : ℝ)) * η^2 =
      32*(β+Real.log (M : ℝ)) := by field_simp
  rw [he] at hmul
  refine ⟨hε, max_le ?_ ?_⟩
  · have hlogM := Real.log_nonneg hm1
    linarith
  · rw [hlog]
    exact hmul

end MetricMinTest.Supplement
end

 
section
namespace MetricMinTest.Supplement

private theorem firstCrossing_none_take (a η β : ℝ) (N : ℕ) (xs : List ℝ) (k : ℕ)
    (h : firstCrossing a η β N xs = none) :
    firstCrossing a η β N (xs.take k) = none := by
  classical
  unfold firstCrossing at h ⊢
  rw [List.find?_eq_none] at h ⊢
  intro t ht hb
  have hp : t ≤ (xs.take k).length ∧
      β ≤ oneStreamStat η a (fun s => (xs.take k).getD s 0) t := of_decide_eq_true hb
  have ht' : t ≤ k ∧ t ≤ xs.length := by simpa only [List.length_take, le_min_iff] using hp.1
  apply h t ht
  exact decide_eq_true ⟨ht'.2, (oneStreamStat_take xs k t ht'.1) ▸ hp.2⟩



private theorem seqStatus_reject_has_exhausted_interval {ι : Type} (tests : List (RegionalC1_Test ι)) (xs : List ℝ)
    (h : seqStatus tests xs = Sum.inr false) :
    ∃ q ∈ tests, ∃ k : ℕ, k + q.2.2.2.2 ≤ xs.length ∧
      firstCrossing q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 (xs.drop k) = none ∧
      ∀ t, t < q.2.2.2.2 → seqStatus tests (xs.take (k+t)) = Sum.inl q.1 := by
  classical
  induction tests generalizing xs with
  | nil => cases h
  | cons q qs ih =>
    rcases q with ⟨j,a,η,β,N⟩
    cases hf : firstCrossing a η β N xs with
    | none =>
      change (match firstCrossing a η β N xs with
        | some m => seqStatus qs (xs.drop m)
        | none => if N ≤ xs.length then Sum.inr false else Sum.inl j) = Sum.inr false at h
      rw [hf] at h
      change (if N ≤ xs.length then Sum.inr false else Sum.inl j) = Sum.inr false at h
      by_cases hN : N ≤ xs.length
      · refine ⟨(j,a,η,β,N), List.mem_cons_self, 0, by simpa, by simpa, ?_⟩
        intro t ht
        change t < N at ht
        rw [Nat.zero_add]
        exact seqStatus_cons_pending j a η β N qs _
          (firstCrossing_none_take a η β N xs t hf) (by simp; omega)
      · rw [if_neg hN] at h
        cases h
    | some m =>
      have hb := List.find?_some hf
      have hm : m ≤ xs.length := (of_decide_eq_true hb :
        m ≤ xs.length ∧ β ≤ oneStreamStat η a (fun t => xs.getD t 0) m).1
      rw [seqStatus_cons_crossing j a η β N qs xs m hf] at h
      obtain ⟨q,hq,k,hN,hcross,hactive⟩ := ih (xs.drop m) h
      refine ⟨q,List.mem_cons_of_mem _ hq,m+k,?_,?_,?_⟩
      · simp only [List.length_drop] at hN
        omega
      · simpa only [List.drop_drop, Nat.add_comm] using hcross
      · intro t ht
        have hsome := firstCrossing_take a η β N xs m (m+k+t) hf
        rw [if_pos (by omega)] at hsome
        rw [seqStatus_cons_crossing j a η β N qs _ m hsome, List.drop_take]
        have he : m+k+t-m = k+t := by omega
        rw [he]
        exact hactive t ht

 
private theorem firstCrossing_none_cap_lt_time (a η β : ℝ) (N : ℕ) (xs : List ℝ)
    (hlen : N ≤ xs.length) (h : firstCrossing a η β N xs = none) :
    (N : ℕ∞) < oneStreamTime η a β (fun t => xs.getD t 0) := by
  classical
  unfold firstCrossing at h
  have hn := List.find?_eq_none.mp h
  have hb : ((N+1 : ℕ) : ℕ∞) ≤ oneStreamTime η a β (fun t => xs.getD t 0) := by
    unfold oneStreamTime
    refine le_iInf (fun n => le_iInf (fun hn' => ?_))
    have hlt : N < n := by
      by_contra ht
      have hNn : n ≤ N := Nat.le_of_not_gt ht
      have hmem : n ∈ List.range' 1 N := List.mem_range'_1.mpr ⟨hn'.1, by omega⟩
      exact hn n hmem (decide_eq_true ⟨hNn.trans hlen,hn'.2⟩)
    exact_mod_cast hlt
  exact (by exact_mod_cast Nat.lt_succ_self N : (N : ℕ∞) < ((N+1 : ℕ) : ℕ∞)).trans_le hb

end MetricMinTest.Supplement
end

 
section
namespace MetricMinTest.Supplement



private theorem seqStatus_reject_has_first_exhausted_interval {ι : Type} (tests : List (RegionalC1_Test ι)) (xs : List ℝ)
    (h : seqStatus tests xs = Sum.inr false) (hnd : (tests.map Prod.fst).Nodup) :
    ∃ q ∈ tests, ∃ k : ℕ, k + q.2.2.2.2 ≤ xs.length ∧
      firstCrossing q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 (xs.drop k) = none ∧
      (∀ t, t < q.2.2.2.2 → seqStatus tests (xs.take (k+t)) = Sum.inl q.1) ∧
      (∀ t, t < k → seqStatus tests (xs.take t) ≠ Sum.inl q.1) := by
  classical
  induction tests generalizing xs with
  | nil => cases h
  | cons q qs ih =>
    rcases q with ⟨j,a,η,β,N⟩
    cases hf : firstCrossing a η β N xs with
    | none =>
      change (match firstCrossing a η β N xs with
        | some m => seqStatus qs (xs.drop m)
        | none => if N ≤ xs.length then Sum.inr false else Sum.inl j) = Sum.inr false at h
      rw [hf] at h
      change (if N ≤ xs.length then Sum.inr false else Sum.inl j) = Sum.inr false at h
      by_cases hN : N ≤ xs.length
      · refine ⟨(j,a,η,β,N), List.mem_cons_self, 0, by simpa, by simpa, ?_, fun t ht => by omega⟩
        intro t ht
        change t < N at ht
        rw [Nat.zero_add]
        exact seqStatus_cons_pending j a η β N qs _
          (firstCrossing_none_take a η β N xs t hf) (by simp; omega)
      · rw [if_neg hN] at h
        cases h
    | some m =>
      have hb := List.find?_some hf
      have hm : m ≤ xs.length := (of_decide_eq_true hb :
        m ≤ xs.length ∧ β ≤ oneStreamStat η a (fun t => xs.getD t 0) m).1
      rw [seqStatus_cons_crossing j a η β N qs xs m hf] at h
      have hnd' : j ∉ qs.map Prod.fst ∧ (qs.map Prod.fst).Nodup := by simpa using hnd
      obtain ⟨q,hq,k,hN,hcross,hactive,hfirst⟩ := ih (xs.drop m) h hnd'.2
      have hne : j ≠ q.1 := fun hh => hnd'.1 (hh ▸ List.mem_map.mpr ⟨q,hq,rfl⟩)
      have hmN : m ≤ N := by
        have hr := List.mem_range'_1.mp (List.mem_of_find?_eq_some hf)
        omega
      refine ⟨q,List.mem_cons_of_mem _ hq,m+k,?_,?_,?_,?_⟩
      · simp only [List.length_drop] at hN
        omega
      · simpa only [List.drop_drop, Nat.add_comm] using hcross
      · intro t ht
        have hsome := firstCrossing_take a η β N xs m (m+k+t) hf
        rw [if_pos (by omega)] at hsome
        rw [seqStatus_cons_crossing j a η β N qs _ m hsome, List.drop_take]
        have he : m+k+t-m = k+t := by omega
        rw [he]
        exact hactive t ht


      · intro t ht
        by_cases htm : t < m
        · have hnone := firstCrossing_take a η β N xs m t hf
          rw [if_neg (Nat.not_le.mpr htm)] at hnone
          rw [seqStatus_cons_pending j a η β N qs _ hnone (by simp; omega)]
          exact fun he => hne (Sum.inl.inj he)
        · have hsome := firstCrossing_take a η β N xs m t hf
          rw [if_pos (by omega)] at hsome
          rw [seqStatus_cons_crossing j a η β N qs _ m hsome, List.drop_take]
          exact hfirst (t-m) (by omega)

end MetricMinTest.Supplement
end

 
section
namespace MetricMinTest.Supplement

open Classical in


private theorem twoPhase_reject_forces_gated_exhaustion {ι : Type} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] (d : ι → ι → ℝ) (γ δ : ℝ) (Z : Finset ι) (r : ℝ)
    (w : ι → ℝ) (ord : List ι) (ξ : (twoPhase d γ δ Z r w ord).Ξ)
    (ω : ι → ℕ → ℝ) (N : ℕ) (hnd : ord.Nodup) (hγ : r < γ)
    (hδ : δ ∈ Set.Ioc (0 : ℝ) (1/4))
    (hstop : (twoPhase d γ δ Z r w ord).next ξ ((twoPhase d γ δ Z r w ord).hist ξ ω N) = none)
    (hreject : (twoPhase d γ δ Z r w ord).accept ξ ((twoPhase d γ δ Z r w ord).hist ξ ω N) = false) :
  let h := (twoPhase d γ δ Z r w ord).hist ξ ω N
  let L' : ℝ := Real.log (2 / δ)
  let T1 : ℕ := ⌈(8 * L' + 16 * Real.log (regionRatio d γ Z r)) * regionWorkload d γ Z r⌉₊
  let stat : ι → List (ι × ℝ) → ℕ → ℝ := fun z h t =>
    ((h.take t).map (fun p => max (γ - r - d z p.1) 0 * (p.2 - r - d z p.1) -
      (max (γ - r - d z p.1) 0) ^ 2 / 2)).sum
  let survivors : List (ι × ℝ) → List ι := fun h =>
    ord.filter (fun z => decide (z ∈ Z ∧ ∀ t ≤ T1, stat z h t < L'))
  let tests : List (ι × ℝ) → List (ι × ℝ × ℝ × ℝ × ℕ) := fun h =>
    (survivors h).map (fun z => (z, r, γ - r, L',
      ⌈32 * ((γ - r) ^ 2)⁻¹ * (L' + Real.log ((survivors h).length : ℝ))⌉₊))
  T1 ≤ h.length ∧
  ∃ q ∈ tests (h.take T1), ∃ k : ℕ,
    0 < q.2.2.2.2 ∧ k+q.2.2.2.2 ≤ ((h.drop T1).map Prod.snd).length ∧
    firstCrossing q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2
      (((h.drop T1).map Prod.snd).drop k) = none ∧
    (∀ t, t < q.2.2.2.2 → ∀ ht : T1+k+t < h.length, h[T1+k+t].1 = q.1) ∧
    RegionalC1_cleanupGate (twoPhase d γ δ Z r w ord) ξ ω q.1 T1
      (RegionalC1_streamCount q.1 (h.take (T1+k))) := by
  intro h L' T1 stat survivors tests
  change (if h.length < T1 then some (ξ h.length) else
    (seqStatus (tests (h.take T1)) ((h.drop T1).map Prod.snd)).elim some (fun _ => none))
    = none at hstop
  change (if h.length < T1 then false else
    (seqStatus (tests (h.take T1)) ((h.drop T1).map Prod.snd)).elim (fun _ => false) id)
    = false at hreject
  have hh : ¬ h.length < T1 := by
    intro ht
    rw [if_pos ht] at hstop
    cases hstop
  rw [if_neg hh] at hstop hreject
  have hrun : seqStatus (tests (h.take T1)) ((h.drop T1).map Prod.snd) = Sum.inr false := by
    cases he : seqStatus (tests (h.take T1)) ((h.drop T1).map Prod.snd) with
    | inl j => rw [he] at hstop; cases hstop
    | inr b => exact congrArg Sum.inr (by simpa only [he, Sum.elim_inr, id_eq] using hreject)
  have htestnd : ((tests (h.take T1)).map Prod.fst).Nodup := by
    change ((survivors (h.take T1)).map _).map Prod.fst |>.Nodup
    rw [List.map_map]
    change ((survivors (h.take T1)).map id).Nodup
    rw [List.map_id]
    exact hnd.filter _
  obtain ⟨q,hq,k,hkn,hcross,hactive,hfirst⟩ :=
    seqStatus_reject_has_first_exhausted_interval _ _ hrun htestnd
  have hcap : 0 < q.2.2.2.2 := by
    obtain ⟨z,hz,he⟩ := List.mem_map.mp hq
    subst q
    change 0 < ⌈32 * ((γ-r)^2)⁻¹ * (L' + Real.log ((survivors (h.take T1)).length : ℝ))⌉₊
    apply Nat.ceil_pos.mpr
    have hL : 0 < L' := Real.log_pos ((lt_div_iff₀ hδ.1).2 (by linarith [hδ.2]))
    have hLen : 1 ≤ ((survivors (h.take T1)).length : ℝ) := by
      exact_mod_cast List.length_pos_of_mem hz
    have hln := Real.log_nonneg hLen
    have hη : 0 < γ-r := sub_pos.mpr hγ
    positivity
  refine ⟨by omega,q,hq,k,hcap,hkn,hcross,?_,?_⟩
  · intro t ht hv
    have hreplay := RegionalC1_hist_replay_label (twoPhase d γ δ Z r w ord) ξ ω N (T1+k+t) hv
    change (twoPhase d γ δ Z r w ord).next ξ (h.take (T1+k+t)) = some h[T1+k+t].1 at hreplay
    change (if (h.take (T1+k+t)).length < T1 then some (ξ (h.take (T1+k+t)).length)
      else (seqStatus (tests ((h.take (T1+k+t)).take T1))
        (((h.take (T1+k+t)).drop T1).map Prod.snd)).elim some (fun _ => none)) = _ at hreplay
    have hlong : ¬ (h.take (T1+k+t)).length < T1 := by rw [List.length_take]; omega
    rw [if_neg hlong, List.take_take, min_eq_left (by omega : T1 ≤ T1+k+t),
      List.drop_take, List.map_take] at hreplay
    have he : T1+k+t-T1 = k+t := by omega
    rw [he, hactive t ht] at hreplay
    exact (Option.some.inj hreplay).symm

  · have hk : T1+k ≤ h.length := by
      simp only [List.length_map, List.length_drop] at hkn
      omega
    have hnext (u : ℕ) (hu : T1+u ≤ h.length) :
        (twoPhase d γ δ Z r w ord).next ξ ((twoPhase d γ δ Z r w ord).hist ξ ω (T1+u)) =
        (seqStatus (tests (h.take T1)) (((h.drop T1).map Prod.snd).take u)).elim some (fun _ => none) := by
      rw [← RegionalC1_hist_take_eq_hist (twoPhase d γ δ Z r w ord) ξ ω N (T1+u) hu]
      change (if (h.take (T1+u)).length < T1 then some (ξ (h.take (T1+u)).length)
        else (seqStatus (tests ((h.take (T1+u)).take T1))
          (((h.take (T1+u)).drop T1).map Prod.snd)).elim some (fun _ => none)) = _
      have hr : ¬ (h.take (T1+u)).length < T1 := by rw [List.length_take]; omega
      rw [if_neg hr, List.take_take, min_eq_left (by omega : T1 ≤ T1+u),
        List.drop_take, List.map_take, Nat.add_sub_cancel_left]
    refine ⟨T1+k, by omega, ?_, ?_, ?_⟩
    · rw [hnext k hk]
      have hc := hactive 0 hcap
      simp only [Nat.add_zero] at hc
      rw [hc]
      rfl
    · rw [RegionalC1_hist_take_eq_hist (twoPhase d γ δ Z r w ord) ξ ω N (T1+k) hk]
    · intro v hv hlt hbad
      let u := v-T1
      have he : T1+u = v := by dsimp [u]; omega
      rw [← he, hnext u (by omega)] at hbad
      apply hfirst u (by omega)
      cases hx : seqStatus (tests (h.take T1)) (((h.drop T1).map Prod.snd).take u) with
      | inl i =>
        rw [hx] at hbad
        exact congrArg Sum.inl (Option.some.inj hbad)
      | inr b => rw [hx] at hbad; cases hbad

end MetricMinTest.Supplement
end

 
section
namespace MetricMinTest.Supplement

open Classical in


private theorem twoPhase_reject_subset_of_counted_stream_failures {ι : Type} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] (d : ι → ι → ℝ) (γ δ : ℝ) (Z : Finset ι) (r : ℝ)
    (w : ι → ℝ) (ord : List ι) (ξ : (twoPhase d γ δ Z r w ord).Ξ)
    (ω : ι → ℕ → ℝ) (N : ℕ) (hnd : ord.Nodup) (hγ : r < γ)
    (hδ : δ ∈ Set.Ioc (0 : ℝ) (1/4))
    (hstop : (twoPhase d γ δ Z r w ord).next ξ ((twoPhase d γ δ Z r w ord).hist ξ ω N) = none)
    (hreject : (twoPhase d γ δ Z r w ord).accept ξ ((twoPhase d γ δ Z r w ord).hist ξ ω N) = false) :
  let h := (twoPhase d γ δ Z r w ord).hist ξ ω N
  let L' : ℝ := Real.log (2 / δ)
  let T1 : ℕ := ⌈(8 * L' + 16 * Real.log (regionRatio d γ Z r)) * regionWorkload d γ Z r⌉₊
  let stat : ι → List (ι × ℝ) → ℕ → ℝ := fun z h t =>
    ((h.take t).map (fun p => max (γ - r - d z p.1) 0 * (p.2 - r - d z p.1) -
      (max (γ - r - d z p.1) 0) ^ 2 / 2)).sum
  let survivors : List (ι × ℝ) → List ι := fun h =>
    ord.filter (fun z => decide (z ∈ Z ∧ ∀ t ≤ T1, stat z h t < L'))
  let _tests : List (ι × ℝ) → List (ι × ℝ × ℝ × ℝ × ℕ) := fun h =>
    (survivors h).map (fun z => (z, r, γ - r, L',
      ⌈32 * ((γ - r) ^ 2)⁻¹ * (L' + Real.log ((survivors h).length : ℝ))⌉₊))
  let M := (survivors ((twoPhase d γ δ Z r w ord).hist ξ ω T1)).length
  let cap : ℕ := ⌈32 * ((γ-r)^2)⁻¹ * (L' + Real.log (M : ℝ))⌉₊
  ∃ z ∈ survivors ((twoPhase d γ δ Z r w ord).hist ξ ω T1), ∃ m : ℕ,
    RegionalC1_cleanupGate (twoPhase d γ δ Z r w ord) ξ ω z T1 m ∧
    (cap : ℕ∞) < oneStreamTime (γ-r) r L' (fun t => ω z (m+t)) := by
  intro h L' T1 stat survivors tests M cap
  obtain ⟨hT,q,hq,k,hcap,hkn,hcross,hlabels,hgate⟩ :=
    twoPhase_reject_forces_gated_exhaustion d γ δ Z r w ord ξ ω N hnd hγ hδ hstop hreject
  change q ∈ tests (h.take T1) at hq
  obtain ⟨z,hz,he⟩ := List.mem_map.mp hq
  subst q
  have hh : h.take T1 = (twoPhase d γ δ Z r w ord).hist ξ ω T1 :=
    RegionalC1_hist_take_eq_hist (twoPhase d γ δ Z r w ord) ξ ω N T1 hT
  have hz' : z ∈ survivors ((twoPhase d γ δ Z r w ord).hist ξ ω T1) := by
    rwa [← hh]
  let m := RegionalC1_streamCount z (h.take (T1+k))
  refine ⟨z,hz',m,hgate,?_⟩
  let B := ((h.drop (T1+k)).map Prod.snd)
  have hlen : T1+k+cap ≤ h.length := by
    change T1 ≤ h.length at hT
    change k+⌈32 * ((γ-r)^2)⁻¹ * (L' + Real.log ((survivors (h.take T1)).length : ℝ))⌉₊
      ≤ ((h.drop T1).map Prod.snd).length at hkn
    rw [hh] at hkn
    change k+cap ≤ ((h.drop T1).map Prod.snd).length at hkn
    simp only [List.length_map, List.length_drop] at hkn
    omega
  have hcross' : firstCrossing r (γ-r) L' cap B = none := by
    change firstCrossing r (γ-r) L'
      ⌈32 * ((γ-r)^2)⁻¹ * (L' + Real.log ((survivors (h.take T1)).length : ℝ))⌉₊
      (((h.drop T1).map Prod.snd).drop k) = none at hcross
    rw [hh, ← List.map_drop, List.drop_drop] at hcross
    simpa only [B, Nat.add_comm] using hcross
  have hb : ((cap+1 : ℕ) : ℕ∞) ≤ oneStreamTime (γ-r) r L' (fun t => ω z (m+t)) := by
    unfold oneStreamTime
    refine le_iInf (fun n => le_iInf (fun hn => ?_))
    have hn' : cap < n := by
      by_contra ht
      have hncap : n ≤ cap := Nat.le_of_not_gt ht
      have hB : n ≤ B.length := by simp only [B,List.length_map,List.length_drop]; omega
      have hlab (t : ℕ) (htn : t < n) (hv : T1+k+t < h.length) :
          h[T1+k+t].1 = z := by
        apply hlabels t _ hv
        change t < ⌈32 * ((γ-r)^2)⁻¹ * (L' + Real.log ((survivors (h.take T1)).length : ℝ))⌉₊
        rw [hh]
        exact htn.trans_le hncap
      have heq := oneStreamStat_hist_tail (twoPhase d γ δ Z r w ord) ξ ω N z
        (T1+k) n (γ-r) r (by change T1+k+n ≤ h.length; omega) hlab
      change oneStreamStat (γ-r) r (fun t => B.getD t 0) n =
        oneStreamStat (γ-r) r (fun t => ω z (m+t)) n at heq
      have hmem : n ∈ List.range' 1 cap := List.mem_range'_1.mpr ⟨hn.1,by omega⟩
      unfold firstCrossing at hcross'
      exact List.find?_eq_none.mp hcross' n hmem
        (decide_eq_true ⟨hB, heq ▸ hn.2⟩)
    exact_mod_cast hn'
  exact (by exact_mod_cast Nat.lt_succ_self cap : (cap : ℕ∞) < ((cap+1 : ℕ) : ℕ∞)).trans_le hb

end MetricMinTest.Supplement
end

 
section
namespace MetricMinTest



private theorem cleanupGate_counted_congr_mask {ι : Type} [DecidableEq ι] (T : Tester ι)
    (ξ : T.Ξ) (ω ω' : ι → ℕ → ℝ) (j : ι) (start m M : ℕ)
    (F : List (ι × ℝ) → ℕ)
    (hagree : ∀ i c, i ≠ j ∨ c < m → ω i c = ω' i c) :
    (RegionalC1_cleanupGate T ξ ω j start m ∧ F (T.hist ξ ω start) = M) ↔
      (RegionalC1_cleanupGate T ξ ω' j start m ∧ F (T.hist ξ ω' start) = M) := by
  have move (v v' : ι → ℕ → ℝ)
      (ha : ∀ i c, i ≠ j ∨ c < m → v i c = v' i c)
      (h : RegionalC1_cleanupGate T ξ v j start m ∧ F (T.hist ξ v start) = M) :
      RegionalC1_cleanupGate T ξ v' j start m ∧ F (T.hist ξ v' start) = M := by
    refine ⟨(RegionalC1_cleanupGate_congr_mask T ξ v v' j start m ha).mp h.1, ?_⟩
    obtain ⟨n,hs,_,hc,_⟩ := h.1
    have hh : T.hist ξ v start = T.hist ξ v' start := by
      apply RegionalC1_hist_eq_of_masked_stream T ξ v v' j m start ha
      change RegionalC1_streamCount j (T.hist ξ v start) ≤ m
      rw [← hc]
      exact RegionalC1_hist_streamCount_mono T ξ v j hs
    rw [← hh]
    exact h.2
  exact ⟨move ω ω' hagree, move ω' ω (fun i c hc => (hagree i c hc).symm)⟩

end MetricMinTest
end

 
section
open MeasureTheory ProbabilityTheory

namespace MetricMinTest.Supplement



private theorem countedGate_independent_suffix_event {ι : Type} [DecidableEq ι] (T : Tester ι)
    (ξ : T.Ξ) (μ : Measure (RegionalC1_Tape ι))
    (hind : iIndepFun (fun (i : ι × ℕ) (ω : RegionalC1_Tape ι) => ω i.1 i.2) μ)
    (j : ι) (start m M : ℕ) (F : List (ι × ℝ) → ℕ)
    (E : Set (ℕ → ℝ)) (hE : MeasurableSet E)
    (hG : MeasurableSet {ω : RegionalC1_Tape ι | RegionalC1_cleanupGate T ξ ω j start m ∧ F (T.hist ξ ω start) = M}) :
    let G : Set (RegionalC1_Tape ι) := {ω | RegionalC1_cleanupGate T ξ ω j start m ∧ F (T.hist ξ ω start) = M}
    let C : Set (RegionalC1_Tape ι) := {ω | (fun t => ω j (m+t)) ∈ E}
    μ (G ∩ C) = μ G * μ C := by
  classical
  intro G C
  let R : Set (ι × ℕ) := {i | i.1 = j ∧ m ≤ i.2}
  let S := Rᶜ
  let fill (v : S → ℝ) (i : ι) (k : ℕ) := if h : (i,k) ∈ S then v ⟨(i,k),h⟩ else 0
  let suffix (v : R → ℝ) (t : ℕ) := v ⟨(j,m+t),rfl,Nat.le_add_right _ _⟩
  let A : Set (S → ℝ) := fill ⁻¹' G
  let B : Set (R → ℝ) := suffix ⁻¹' E
  have hfill : Measurable fill := by
    apply measurable_pi_lambda
    intro i
    apply measurable_pi_lambda
    intro k
    by_cases h : (i,k) ∈ S
    · simpa only [fill, dif_pos h] using (measurable_pi_apply (⟨(i,k),h⟩ : S))
    · simp [fill,h]
  have hsuffix : Measurable suffix := measurable_pi_lambda _ (fun _ => measurable_pi_apply _)
  have heG : G = (fun (ω : RegionalC1_Tape ι) (i : S) => ω i.1.1 i.1.2) ⁻¹' A := by
    ext ω
    apply cleanupGate_counted_congr_mask T ξ ω _ j start m M F
    intro i c hi
    have hh : (i,c) ∈ S := by
      change ¬ (i = j ∧ m ≤ c)
      rintro ⟨he,hmc⟩
      rcases hi with hn | hl
      · exact hn he
      · omega
    simp [fill, hh]
  have heC : C = (fun (ω : RegionalC1_Tape ι) (i : R) => ω i.1.1 i.1.2) ⁻¹' B := rfl
  rw [heG,heC]
  exact RegionalC1_coordinate_blocks_event_product μ (fun (p : ι × ℕ) (ω : RegionalC1_Tape ι) => ω p.1 p.2)
    (fun p => (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)) hind
    S R disjoint_compl_left A B (hfill hG) (hsuffix hE)

end MetricMinTest.Supplement
end

 
section
open scoped ENNReal BigOperators

namespace MetricMinTest.Supplement

open Classical in


private theorem sum_survivor_error_shares_le_one {ι : Type} (S : Finset ι) (active : ι → Prop) :
    (∑ z ∈ S, if active z then (S.card : ℝ≥0∞)⁻¹ else 0) ≤ 1 := by
  classical
  by_cases hem : S = ∅
  · simp [hem]
  have hc : S.card ≠ 0 := Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hem)
  have hc' : (S.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hc
  calc
    _ ≤ ∑ _z ∈ S, (S.card : ℝ≥0∞)⁻¹ := by
      apply Finset.sum_le_sum
      intro z _
      split <;> simp
    _ = 1 := by
      rw [Finset.sum_const, nsmul_eq_mul, ENNReal.mul_inv_cancel hc' (by simp)]

end MetricMinTest.Supplement
end

 
section
namespace MetricMinTest.Supplement

open Classical in
private theorem twoPhase_counted_gate_measurable {ι : Type} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (d : ι → ι → ℝ) (γ δ : ℝ) (Z : Finset ι) (r : ℝ)
    (w : ι → ℝ) (ord : List ι) (j : ι) (m M : ℕ) :
  let T := twoPhase d γ δ Z r w ord
  let T1 : ℕ := ⌈(8 * Real.log (2 / δ) + 16 * Real.log (regionRatio d γ Z r)) *
    regionWorkload d γ Z r⌉₊
  let F : List (ι × ℝ) → ℕ := fun h =>
    (ord.filter (fun z => decide (z ∈ Z ∧ ∀ t ≤ T1,
      (((h.take T1).take t).map (fun p =>
        max (γ - r - d z p.1) 0 * (p.2 - r - d z p.1) -
        (max (γ - r - d z p.1) 0)^2 / 2)).sum < Real.log (2 / δ)))).length
  MeasurableSet {p : T.Ξ × RegionalC1_Tape ι |
    RegionalC1_cleanupGate T p.1 p.2 j T1 m ∧ F (T.hist p.1 p.2 T1) = M} := by
  intro T Tstart F
  apply (RegionalC1_twoPhase_cleanupGate_measurable d γ δ Z r w ord j Tstart m).inter
  apply RegionalC1_hist_event_measurable_of_fixed_paths T
    (fun qs => (RegionalC1_twoPhase_fixed_path_fibres d γ δ Z r w ord qs).1)
    (fun _ _ h => F h = M) _ Tstart
  intro qs
  let Ω := (ℕ → ι) × RegionalC1_Tape ι
  let h (p : Ω) := RegionalC1_fixedHistory p.2 qs
  let L' : ℝ := Real.log (2 / δ)
  let T1 : ℕ := ⌈(8 * L' + 16 * Real.log (regionRatio d γ Z r)) * regionWorkload d γ Z r⌉₊
  let score (z j : ι) (x : ℝ) :=
    max (γ - r - d z j) 0 * (x - r - d z j) - (max (γ - r - d z j) 0)^2 / 2
  let stat (z : ι) (h : List (ι × ℝ)) (t : ℕ) :=
    ((h.take t).map (fun p => score z p.1 p.2)).sum
  let pass (p : Ω) (z : ι) := decide (z ∈ Z ∧ ∀ t ≤ T1, stat z ((h p).take T1) t < L')
  let survivors (p : Ω) := ord.filter (pass p)
  have ht (z : ι) : MeasurableSet {p : Ω | pass p z = true} := by
    have he : {p : Ω | pass p z = true} =
        {_p : Ω | z ∈ Z} ∩ (⋂ t : ℕ, {p : Ω |
          t ≤ T1 → stat z ((h p).take T1) t < L'}) := by
      ext p
      simp [pass]
    rw [he]
    refine (MeasurableSet.const _).inter (MeasurableSet.iInter (fun t => ?_))
    by_cases hT : t ≤ T1
    · have hM : Measurable (fun p : Ω => stat z ((h p).take T1) t) := by
        change Measurable (fun p : Ω => ((((h p).take T1).take t).map
          (fun p => score z p.1 p.2)).sum)
        simp only [List.take_take]
        exact RegionalC1_fixedHistory_score_measurable Prod.snd measurable_snd qs (min t T1) (score z)
          (fun j => by unfold score; fun_prop)
      simpa only [hT, true_implies] using measurableSet_lt hM measurable_const
    · simp [hT]
  change MeasurableSet {p : Ω | (survivors p).length = M}
  exact RegionalC1_fibre_measurable_comp survivors List.length
    (RegionalC1_filter_fibre_measurable ord pass ht) M

end MetricMinTest.Supplement
end

 
section
open MeasureTheory ProbabilityTheory

namespace MetricMinTest.Supplement

 
private theorem stream_failure_measurable (η a β : ℝ) (N : ℕ) :
    MeasurableSet {xs : ℕ → ℝ | (N : ℕ∞) < oneStreamTime η a β xs} := by
  classical
  have he : {xs : ℕ → ℝ | (N : ℕ∞) < oneStreamTime η a β xs} =
      (⋃ n : ℕ, {xs : ℕ → ℝ | n ≤ N ∧ 1 ≤ n ∧ β ≤ oneStreamStat η a xs n})ᶜ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion]
    constructor
    · rintro h ⟨n,hn,hn1,hβ⟩
      have hb : oneStreamTime η a β x ≤ (N : ℕ∞) := by
        unfold oneStreamTime
        exact iInf_le_of_le n (iInf_le_of_le ⟨hn1,hβ⟩ (by exact_mod_cast hn))
      exact (not_lt_of_ge hb) h
    · intro h
      have hb : ((N+1 : ℕ) : ℕ∞) ≤ oneStreamTime η a β x := by
        unfold oneStreamTime
        refine le_iInf (fun n => le_iInf (fun hn => ?_))
        have hn' : N < n := by
          by_contra ht
          exact h ⟨n, Nat.le_of_not_gt ht, hn.1, hn.2⟩
        exact_mod_cast hn'
      exact (by exact_mod_cast Nat.lt_succ_self N : (N : ℕ∞) < ((N+1 : ℕ) : ℕ∞)).trans_le hb
  rw [he]
  apply MeasurableSet.compl
  apply MeasurableSet.iUnion
  intro n
  by_cases hn : n ≤ N ∧ 1 ≤ n
  · have hm : Measurable (fun xs => oneStreamStat η a xs n) := by
      unfold oneStreamStat
      fun_prop
    simpa only [hn.1,hn.2,true_and] using measurableSet_le measurable_const hm
  · simp [← and_assoc,hn]

end MetricMinTest.Supplement
end

 
section
namespace MetricMinTest.Supplement

private theorem seqStatus_pending_label_mem {ι : Type} (tests : List (RegionalC1_Test ι))
    (xs : List ℝ) (z : ι) (h : seqStatus tests xs = Sum.inl z) :
    z ∈ tests.map Prod.fst := by
  induction tests generalizing xs with
  | nil => cases h
  | cons q qs ih =>
    rcases q with ⟨j,a,η,β,N⟩
    change (match firstCrossing a η β N xs with
      | some m => seqStatus qs (xs.drop m)
      | none => if N ≤ xs.length then Sum.inr false else Sum.inl j) = Sum.inl z at h
    cases hf : firstCrossing a η β N xs with
    | none =>
      rw [hf] at h
      change (if N ≤ xs.length then Sum.inr false else Sum.inl j) = Sum.inl z at h
      split at h
      · cases h
      · simp [(Sum.inl.inj h : j = z)]
    | some m =>
      rw [hf] at h
      exact List.mem_cons_of_mem _ (ih _ h)

open Classical in


private theorem twoPhase_gated_label_is_survivor {ι : Type} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] (d : ι → ι → ℝ) (γ δ : ℝ) (Z : Finset ι) (r : ℝ)
    (w : ι → ℝ) (ord : List ι) (ξ : (twoPhase d γ δ Z r w ord).Ξ)
    (ω : ι → ℕ → ℝ) (z : ι) (m : ℕ) :
  let L' : ℝ := Real.log (2 / δ)
  let T1 : ℕ := ⌈(8 * L' + 16 * Real.log (regionRatio d γ Z r)) * regionWorkload d γ Z r⌉₊
  let stat : ι → List (ι × ℝ) → ℕ → ℝ := fun z h t =>
    ((h.take t).map (fun p => max (γ - r - d z p.1) 0 * (p.2 - r - d z p.1) -
      (max (γ - r - d z p.1) 0) ^ 2 / 2)).sum
  let survivors : List (ι × ℝ) → List ι := fun h =>
    ord.filter (fun z => decide (z ∈ Z ∧ ∀ t ≤ T1, stat z h t < L'))
  let tests : List (ι × ℝ) → List (ι × ℝ × ℝ × ℝ × ℕ) := fun h =>
    (survivors h).map (fun z => (z, r, γ - r, L',
      ⌈32 * ((γ - r) ^ 2)⁻¹ * (L' + Real.log ((survivors h).length : ℝ))⌉₊))
  RegionalC1_cleanupGate (twoPhase d γ δ Z r w ord) ξ ω z T1 m →
    z ∈ survivors ((twoPhase d γ δ Z r w ord).hist ξ ω T1) := by
  intro L' T1 stat survivors tests ⟨n,hs,hq,_,_⟩
  let T := twoPhase d γ δ Z r w ord
  let h := T.hist ξ ω n
  have hh := RegionalC1_hist_length_le_or_stopped T ξ ω n
  have hn : h.length = n := by
    by_contra ht
    have hle : h.length ≤ n := hh.1
    have hc := hh.2 (show h.length < n by omega)
    rw [hq] at hc
    cases hc
  change (if h.length < T1 then some (ξ h.length) else
    (seqStatus (tests (h.take T1)) ((h.drop T1).map Prod.snd)).elim some (fun _ => none))
    = some z at hq
  rw [if_neg (by omega)] at hq
  have he : seqStatus (tests (h.take T1)) ((h.drop T1).map Prod.snd) = Sum.inl z := by
    cases hx : seqStatus (tests (h.take T1)) ((h.drop T1).map Prod.snd) with
    | inl i => rw [hx] at hq; exact congrArg Sum.inl (Option.some.inj hq)
    | inr b => rw [hx] at hq; cases hq
  have hmem := seqStatus_pending_label_mem _ _ z he
  change z ∈ ((survivors (h.take T1)).map _).map Prod.fst at hmem
  rw [List.map_map] at hmem
  change z ∈ (survivors (h.take T1)).map id at hmem
  rw [List.map_id, RegionalC1_hist_take_eq_hist T ξ ω n T1 (show T1 ≤ h.length by omega)] at hmem
  exact hmem

end MetricMinTest.Supplement
end

 
section
open MeasureTheory
open scoped ENNReal BigOperators

namespace MetricMinTest.Supplement

open Classical in


private theorem counted_gate_weighted_union {Ω ι : Type} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (S : Ω → Finset ι)
    (G C : ι × (ℕ × ℕ) → Set Ω) (e : ℝ≥0∞)
    (hG : ∀ i, MeasurableSet (G i))
    (hcard : ∀ z m M x, x ∈ G (z,m,M) → z ∈ S x ∧ M = (S x).card)
    (hunique : ∀ z (a b : ℕ × ℕ) x, x ∈ G (z,a) → x ∈ G (z,b) → a = b)
    (hp : ∀ i, μ (G i ∩ C i) ≤ (e * (i.2.2 : ℝ≥0∞)⁻¹) * μ (G i)) :
    μ (⋃ i, G i ∩ C i) ≤ e := by
  classical
  let f (i : ι × (ℕ × ℕ)) : Ω → ℝ≥0∞ :=
    (G i).indicator (fun _ => e * (i.2.2 : ℝ≥0∞)⁻¹)
  have hf (i : ι × (ℕ × ℕ)) : Measurable (f i) :=
    measurable_const.indicator (hG i)
  have hsum (x : Ω) : (∑' i, f i x) ≤ e := by
    let active (z : ι) := ∃ a : ℕ × ℕ, x ∈ G (z,a)
    have hsingle (z : ι) : (∑' a : ℕ × ℕ, f (z,a) x) =
        if active z then e * ((S x).card : ℝ≥0∞)⁻¹ else 0 := by
      by_cases ha : active z
      · obtain ⟨a,hax⟩ := ha
        rw [if_pos ⟨a,hax⟩, tsum_eq_single a]
        · unfold f
          rw [Set.indicator_of_mem hax, (hcard z a.1 a.2 x hax).2]
        · intro b hb
          exact Set.indicator_of_notMem (fun hbx => hb (hunique z b a x hbx hax)) _
      · rw [if_neg ha]
        have he : (fun a : ℕ × ℕ => f (z,a) x) = fun _ => 0 := by
          funext a
          exact Set.indicator_of_notMem (fun hh => ha ⟨a,hh⟩) _
        rw [he, tsum_zero]
    rw [ENNReal.tsum_prod', tsum_fintype]
    simp_rw [hsingle]
    have heq : (∑ z : ι, if active z then e * ((S x).card : ℝ≥0∞)⁻¹ else 0) =
        ∑ z ∈ S x, if active z then e * ((S x).card : ℝ≥0∞)⁻¹ else 0 := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro z _ hnot
      exact if_neg (fun ⟨a,ha⟩ => hnot (hcard z a.1 a.2 x ha).1)
    rw [heq]
    have heq' : (∑ z ∈ S x, if active z then e * ((S x).card : ℝ≥0∞)⁻¹ else 0) =
        e * (∑ z ∈ S x, if active z then ((S x).card : ℝ≥0∞)⁻¹ else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      split <;> simp
    rw [heq']
    exact (mul_le_mul' le_rfl (sum_survivor_error_shares_le_one (S x) active)).trans_eq (mul_one e)
  calc
    _ ≤ ∑' i, μ (G i ∩ C i) := measure_iUnion_le _
    _ ≤ ∑' i, (e * (i.2.2 : ℝ≥0∞)⁻¹) * μ (G i) := ENNReal.tsum_le_tsum hp
    _ = ∑' i, ∫⁻ x, f i x ∂μ := by simp_rw [f, lintegral_indicator_const (hG _)]
    _ = ∫⁻ x, ∑' i, f i x ∂μ := (lintegral_tsum (fun i => (hf i).aemeasurable)).symm
    _ ≤ ∫⁻ _ : Ω, e ∂μ := lintegral_mono hsum
    _ = e := by rw [lintegral_const, measure_univ, mul_one]

end MetricMinTest.Supplement
end

 
section
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace MetricMinTest.Supplement

open Classical in


private theorem twoPhase_positive_error_from_capped_streams {ι : Type} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (d : ι → ι → ℝ) (γ δ : ℝ) (Z : Finset ι) (r : ℝ)
    (w : ι → ℝ) (ord : List ι) (hnd : ord.Nodup) (hγ : r < γ)
    (hδ : δ ∈ Set.Ioc (0 : ℝ) (1/4))
    (ν : ι → Measure ℝ) [∀ j, IsProbabilityMeasure (ν j)]
    (seed : Measure (ℕ → ι)) [IsProbabilityMeasure seed] (e : ℝ≥0∞) :
  let T := twoPhase d γ δ Z r w ord
  let L' : ℝ := Real.log (2 / δ)
  let T1 : ℕ := ⌈(8 * L' + 16 * Real.log (regionRatio d γ Z r)) * regionWorkload d γ Z r⌉₊
  let stat : ι → List (ι × ℝ) → ℕ → ℝ := fun z h t =>
    ((h.take t).map (fun p => max (γ - r - d z p.1) 0 * (p.2 - r - d z p.1) -
      (max (γ - r - d z p.1) 0) ^ 2 / 2)).sum
  let survivors : List (ι × ℝ) → List ι := fun h =>
    ord.filter (fun z => decide (z ∈ Z ∧ ∀ t ≤ T1, stat z h t < L'))
  let cap (M : ℕ) : ℕ := ⌈32 * ((γ-r)^2)⁻¹ * (L' + Real.log (M : ℝ))⌉₊
  let σ := Measure.infinitePi (fun j => Measure.infinitePi (fun _ : ℕ => ν j))
  (∀ j ∈ Z, ∀ M : ℕ, 0 < M →
    Measure.infinitePi (fun _ : ℕ => ν j) {xs | (cap M : ℕ∞) <
      oneStreamTime (γ-r) r L' xs} ≤ e * (M : ℝ≥0∞)⁻¹) →
  (seed.prod σ) {p : T.Ξ × RegionalC1_Tape ι | ∃ n : ℕ, T.next p.1 (T.hist p.1 p.2 n) = none ∧
    T.accept p.1 (T.hist p.1 p.2 n) = false} ≤ e := by
  intro T L' T1 stat survivors cap σ hstream
  let μ := seed.prod σ
  let Ω := (ℕ → ι) × RegionalC1_Tape ι
  let I := ι × (ℕ × ℕ)
  let F (h : List (ι × ℝ)) := (survivors (h.take T1)).length
  let S (p : Ω) : Finset ι := (survivors ((T.hist p.1 p.2 T1).take T1)).toFinset
  let G (i : I) : Set Ω := {p |
    RegionalC1_cleanupGate T p.1 p.2 i.1 T1 i.2.1 ∧ F (T.hist p.1 p.2 T1) = i.2.2}
  let E (M : ℕ) : Set (ℕ → ℝ) := {xs | (cap M : ℕ∞) < oneStreamTime (γ-r) r L' xs}
  let shift (i : I) (ω : RegionalC1_Tape ι) (t : ℕ) := ω i.1 (i.2.1+t)
  let C₀ (i : I) := shift i ⁻¹' E i.2.2
  let C (i : I) : Set Ω := Prod.snd ⁻¹' C₀ i
  have ht (p : Ω) : (T.hist p.1 p.2 T1).take T1 = T.hist p.1 p.2 T1 :=
    List.take_of_length_le (RegionalC1_hist_length_le_or_stopped T p.1 p.2 T1).1
  have hG (i : I) : MeasurableSet (G i) :=
    twoPhase_counted_gate_measurable d γ δ Z r w ord i.1 i.2.1 i.2.2
  have hcard (z m M) (p : Ω) (h : p ∈ G (z,m,M)) : z ∈ S p ∧ M = (S p).card := by
    obtain ⟨hg,hM⟩ := h
    change F (T.hist p.1 p.2 T1) = M at hM
    unfold S
    rw [ht p, List.toFinset_card_of_nodup (hnd.filter _)]
    refine ⟨List.mem_toFinset.mpr
      (twoPhase_gated_label_is_survivor d γ δ Z r w ord p.1 p.2 z m hg), ?_⟩
    simpa only [F, ht p] using hM.symm
  have hu (z) (a b : ℕ × ℕ) (p : Ω) (ha : p ∈ G (z,a)) (hb : p ∈ G (z,b)) : a = b :=
    Prod.ext (RegionalC1_cleanupGate_offset_unique T p.1 p.2 z T1 a.1 b.1 ha.1 hb.1)
      (ha.2.symm.trans hb.2)
  have hE (M : ℕ) : MeasurableSet (E M) := stream_failure_measurable (γ-r) r L' (cap M)
  have hC₀ (i : I) : MeasurableSet (C₀ i) :=
    (measurable_pi_lambda _ (fun t =>
      (measurable_pi_apply (i.2.1+t)).comp (measurable_pi_apply i.1))) (hE i.2.2)
  have hTape : iIndepFun (fun (i : ι × ℕ) (ω : RegionalC1_Tape ι) => ω i.1 i.2) σ :=
    iIndepFun_uncurry_infinitePi' (X := fun _ _ x => x) (fun j _ => ν j)
      (fun _ _ => measurable_id)
  have hp (i : I) : μ (G i ∩ C i) ≤ (e * (i.2.2 : ℝ≥0∞)⁻¹) * μ (G i) := by
    by_cases hem : (G i).Nonempty
    · obtain ⟨p,hp⟩ := hem
      have hz := twoPhase_gated_label_is_survivor d γ δ Z r w ord p.1 p.2 i.1 i.2.1 hp.1
      have hzZ : i.1 ∈ Z := by
        change i.1 ∈ ord.filter _ at hz
        exact (of_decide_eq_true (List.mem_filter.mp hz).2 :
          i.1 ∈ Z ∧ ∀ t ≤ T1, stat i.1 (T.hist p.1 p.2 T1) t < L').1
      have hM : 0 < i.2.2 := by
        have hh : F (T.hist p.1 p.2 T1) = i.2.2 := hp.2
        rw [← hh]
        change 0 < (survivors ((T.hist p.1 p.2 T1).take T1)).length
        rw [ht p]
        exact List.length_pos_of_mem hz
      have hind : μ (G i ∩ C i) = μ (G i) * μ (C i) := by
        apply prod_gate_and_tape_event seed σ (G i) (C₀ i) (hG i) (hC₀ i)
        intro ξ
        exact countedGate_independent_suffix_event T ξ σ hTape i.1 T1 i.2.1 i.2.2 F
          (E i.2.2) (hE i.2.2) ((measurable_const.prodMk measurable_id) (hG i))
      have hc : μ (C i) ≤ e * (i.2.2 : ℝ≥0∞)⁻¹ := by
        change (seed.prod σ) (Prod.snd ⁻¹' C₀ i) ≤ _
        rw [Measure.prod_apply (measurable_snd (hC₀ i))]
        change (∫⁻ _ : ℕ → ι, σ (C₀ i) ∂seed) ≤ _
        rw [lintegral_const, measure_univ, mul_one]
        let tail : (ℕ → ℝ) → (ℕ → ℝ) := fun xs t => xs (i.2.1+t)
        have htail : Measurable tail := measurable_pi_lambda _ (fun t => measurable_pi_apply _)
        change σ ((fun ω : RegionalC1_Tape ι => ω i.1) ⁻¹' (tail ⁻¹' E i.2.2)) ≤ _
        rw [← Measure.map_apply (measurable_pi_apply i.1) (htail (hE i.2.2))]
        change ((Measure.infinitePi (fun j => Measure.infinitePi (fun _ : ℕ => ν j))).map
          (fun ω : RegionalC1_Tape ι => ω i.1)) (tail ⁻¹' E i.2.2) ≤ _
        rw [Measure.infinitePi_map_eval, ← Measure.map_apply htail (hE i.2.2)]
        change ((Measure.infinitePi (fun _ : ℕ => ν i.1)).map
          (fun xs (t : ℕ) => xs (i.2.1+t))) (E i.2.2) ≤ _
        rw [RegionalC1_iid_tail_map]
        exact hstream i.1 hzZ i.2.2 hM
      rw [hind, mul_comm (μ (G i))]
      exact mul_le_mul' hc le_rfl
    · have hzero : G i = ∅ := Set.not_nonempty_iff_eq_empty.mp hem
      simp [hzero]
  refine (measure_mono ?_).trans (counted_gate_weighted_union μ S G C e hG hcard hu hp)
  rintro p ⟨N,hstop,hrej⟩
  obtain ⟨z,hz,m,hgate,hfail⟩ :=
    twoPhase_reject_subset_of_counted_stream_failures d γ δ Z r w ord p.1 p.2 N hnd hγ hδ hstop hrej
  let M := (survivors (T.hist p.1 p.2 T1)).length
  refine Set.mem_iUnion.2 ⟨(z,m,M), ⟨?_,hfail⟩⟩
  refine ⟨hgate,?_⟩
  change F (T.hist p.1 p.2 T1) = M
  change (survivors ((T.hist p.1 p.2 T1).take T1)).length = M
  exact congrArg (fun h => (survivors h).length) (ht p)

end MetricMinTest.Supplement
end

 
section
open MeasureTheory
open scoped ENNReal BigOperators

namespace MetricMinTest.Supplement



private theorem twoPhase_positive_of_paper_bound {ι : Type} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (d : ι → ι → ℝ) (γ δ : ℝ) (Z : Finset ι) (r : ℝ) (w : ι → ℝ) (ord : List ι)
    (hnd : ord.Nodup) (P : Instance ι) (hP : IsPositive d γ P)
    (hδ : δ ∈ Set.Ioc (0 : ℝ) (1/4)) (hγ : r < γ)
    (hw : ∀ i, 0 ≤ w i) (hW : 0 < ∑ i,w i)
    (hA : ∀ j ∈ Z, γ ≤ P.mean j → ∀ (ε : ℝ) (N : ℕ),
      0 < ε → max (4*Real.log (2/δ)) (32*Real.log (1/ε)) ≤ (N : ℝ)*(γ-r)^2 →
      Measure.infinitePi (fun _ : ℕ => P.law j)
        {xs | (N : ℕ∞) < oneStreamTime (γ-r) r (Real.log (2/δ)) xs} ≤ ENNReal.ofReal ε) :
    let T := twoPhase d γ δ Z r w ord
    ENNReal.ofReal (1 - δ) ≤ (T.μξ.prod (streamLaw P)) {p | T.Accepts p.1 p.2} := by
  classical
  intro T
  letI : IsProbabilityMeasure (drawLaw w) := drawLaw_probability w hw hW
  let seed := Measure.infinitePi (fun _ : ℕ => drawLaw w)
  let μ := seed.prod (streamLaw P)
  let A : Set ((ℕ → ι) × RegionalC1_Tape ι) := {p | T.Accepts p.1 p.2}
  let R : Set ((ℕ → ι) × RegionalC1_Tape ι) := {p | ∃ n : ℕ, T.next p.1 (T.hist p.1 p.2 n) = none ∧
    T.accept p.1 (T.hist p.1 p.2 n) = false}
  have hr : μ R ≤ ENNReal.ofReal (δ/2) := by
    apply twoPhase_positive_error_from_capped_streams d γ δ Z r w ord hnd hγ hδ
      P.law seed (ENNReal.ofReal (δ/2))
    intro j hj M hM
    let N : ℕ := ⌈32 * ((γ-r)^2)⁻¹ * (Real.log (2/δ) + Real.log (M : ℝ))⌉₊
    obtain ⟨he,hcap⟩ := cleanup_cap_meets_single_stream_bound δ (γ-r) M hδ (sub_pos.mpr hγ) hM
    have H := hA j hj (hP.2 j) (δ/(2*(M : ℝ))) N he hcap
    have hm : 0 < (M : ℝ) := by exact_mod_cast hM
    have hid : δ/(2*(M : ℝ)) = (δ/2)/(M : ℝ) := by ring
    rw [hid, ENNReal.ofReal_div_of_pos hm, ENNReal.ofReal_natCast, div_eq_mul_inv] at H
    exact H
  have hsub : Aᶜ ⊆ R := by
    intro p hp
    have hex : ∃ n : ℕ, T.next p.1 (T.hist p.1 p.2 n) = none := by
      by_contra ht
      apply twoPhase_stops_on_every_input d γ δ Z r w ord p.1 p.2
      change T.stopTime p.1 p.2 = ⊤
      unfold Tester.stopTime
      apply top_unique
      exact le_iInf (fun n => le_iInf (fun hn => (ht ⟨n,hn⟩).elim))
    obtain ⟨n,hn⟩ := hex
    refine ⟨n,hn,?_⟩
    cases he : T.accept p.1 (T.hist p.1 p.2 n)
    · rfl
    · exact (hp ⟨n,hn,he⟩).elim
  have hAmeas : MeasurableSet A := RegionalC1_twoPhase_terminal_measurable d γ δ Z r w ord
  have hbad : μ Aᶜ ≤ ENNReal.ofReal δ :=
    (measure_mono hsub).trans (hr.trans (ENNReal.ofReal_le_ofReal (by linarith [hδ.1])))
  have heq : μ A = 1 - μ Aᶜ := by
    calc
      μ A = μ (Aᶜ)ᶜ := by rw [compl_compl]
      _ = 1 - μ Aᶜ := by rw [measure_compl hAmeas.compl (measure_ne_top μ _), measure_univ]
  change ENNReal.ofReal (1 - δ) ≤ μ A
  rw [ENNReal.ofReal_sub 1 hδ.1.le, ENNReal.ofReal_one, heq]
  exact tsub_le_tsub_left hbad 1

end MetricMinTest.Supplement
end

 
section
open MeasureTheory
open scoped ENNReal BigOperators

namespace MetricMinTest.Supplement



private theorem twoPhase_valid_of_single_stage_bounds {ι : Type} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (d : ι → ι → ℝ) (γ δ : ℝ) (Z : Finset ι) (r : ℝ) (w : ι → ℝ) (ord : List ι)
    (hord : ∀ j, j ∈ ord) (hnd : ord.Nodup) (hC : IsRCover d Z r)
    (hδ : δ ∈ Set.Ioc (0 : ℝ) (1/4)) (hγ : r < γ)
    (hw : ∀ i, 0 ≤ w i) (hW : 0 < ∑ i,w i)
    (hf : ∀ z ∈ Z, 1 ≤ ∑ j, w j * (max (γ-r-d z j) 0)^2)
    (hB : ∀ (P : Instance ι), InClass d P → ∀ j ∈ Z, P.mean j < r →
      ((Measure.infinitePi (fun _ : ℕ => drawLaw w)).prod (streamLaw P))
      {p | (Real.log (2 / δ) : EReal) ≤ ⨆ t : ℕ, ((screenStat d γ r j p.1 p.2 t : ℝ) : EReal)}
      ≤ ENNReal.ofReal (Real.exp (-Real.log (2/δ))))
    (hA₀ : ∀ (P : Instance ι), InClass d P → ∀ j ∈ Z, P.mean j < r →
      ∀ N : ℕ, Measure.infinitePi (fun _ : ℕ => P.law j)
      {xs | oneStreamTime (γ-r) r (Real.log (2/δ)) xs ≤ (N : ℕ∞)}
      ≤ ENNReal.ofReal (Real.exp (-Real.log (2/δ))))
    (hA₁ : ∀ (P : Instance ι), IsPositive d γ P → ∀ j ∈ Z, γ ≤ P.mean j →
      ∀ (ε : ℝ) (N : ℕ), 0 < ε →
      max (4*Real.log (2/δ)) (32*Real.log (1/ε)) ≤ (N : ℝ)*(γ-r)^2 →
      Measure.infinitePi (fun _ : ℕ => P.law j)
        {xs | (N : ℕ∞) < oneStreamTime (γ-r) r (Real.log (2/δ)) xs} ≤ ENNReal.ofReal ε) :
    (twoPhase d γ δ Z r w ord).IsValid d γ δ := by
  let T := twoPhase d γ δ Z r w ord
  letI : IsProbabilityMeasure (drawLaw w) := drawLaw_probability w hw hW
  have hprob : IsProbabilityMeasure T.μξ :=
    inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi (fun _ : ℕ => drawLaw w)))
  refine ⟨hprob, RegionalC1_twoPhase_terminal_measurable d γ δ Z r w ord,
    RegionalC1_twoPhase_stopTime_measurable d γ δ Z r w ord, fun P hP => ⟨?_,?_,?_⟩⟩
  · have he : {p : T.Ξ × RegionalC1_Tape ι | T.stopTime p.1 p.2 = ⊤} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      exact fun p => twoPhase_stops_on_every_input d γ δ Z r w ord p.1 p.2
    change (T.μξ.prod (streamLaw P)) {p : T.Ξ × RegionalC1_Tape ι | T.stopTime p.1 p.2 = ⊤} = 0
    rw [he, measure_empty]
  · intro hbad
    exact twoPhase_null_for_violating d γ δ Z r w ord hord hnd P hP hδ.1 hC hbad hw hf
      (hB P hP) (hA₀ P hP)
  · intro hpos
    exact twoPhase_positive_of_paper_bound d γ δ Z r w ord hnd P hpos hδ hγ hw hW (hA₁ P hpos)

end MetricMinTest.Supplement
end

 
section
namespace MetricMinTest.Supplement



private noncomputable def seqConsumed {ι : Type} : List (RegionalC1_Test ι) → List ℝ → ℕ
  | [], _ => 0
  | q :: qs, xs =>
    match firstCrossing q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 xs with
    | some m => m + seqConsumed qs (xs.drop m)
    | none => min q.2.2.2.2 xs.length

private theorem seqConsumed_le_length {ι : Type} (tests : List (RegionalC1_Test ι)) (xs : List ℝ) :
    seqConsumed tests xs ≤ xs.length := by
  classical
  induction tests generalizing xs with
  | nil => simp [seqConsumed]
  | cons q qs ih =>
    rcases q with ⟨j,a,η,β,N⟩
    cases hf : firstCrossing a η β N xs with
    | none => simp [seqConsumed,hf]
    | some m =>
      have hb := List.find?_some hf
      have hm : m ≤ xs.length := (of_decide_eq_true hb :
        m ≤ xs.length ∧ β ≤ oneStreamStat η a (fun t => xs.getD t 0) m).1
      have hh := ih (xs.drop m)
      simp only [List.length_drop] at hh
      simp only [seqConsumed,hf]
      omega

 
private theorem seqStatus_terminal_at_consumed {ι : Type} (tests : List (RegionalC1_Test ι)) (xs : List ℝ)
    (b : Bool) (h : seqStatus tests xs = Sum.inr b) :
    seqStatus tests (xs.take (seqConsumed tests xs)) = Sum.inr b := by
  classical
  induction tests generalizing xs with
  | nil => exact h
  | cons q qs ih =>
    rcases q with ⟨j,a,η,β,N⟩
    cases hf : firstCrossing a η β N xs with
    | none =>
      change (match firstCrossing a η β N xs with
        | some m => seqStatus qs (xs.drop m)
        | none => if N ≤ xs.length then Sum.inr false else Sum.inl j) = Sum.inr b at h
      rw [hf] at h
      change (if N ≤ xs.length then Sum.inr false else Sum.inl j) = Sum.inr b at h
      by_cases hN : N ≤ xs.length
      · have ht := firstCrossing_none_take a η β N xs N hf
        rw [if_pos hN] at h
        have hb := Sum.inr.inj h
        subst b
        simp only [seqConsumed,hf,min_eq_left hN]
        change (match firstCrossing a η β N (xs.take N) with
          | some m => seqStatus qs ((xs.take N).drop m)
          | none => if N ≤ (xs.take N).length then Sum.inr false else Sum.inl j) = Sum.inr false
        rw [ht]
        change (if N ≤ (xs.take N).length then Sum.inr false else Sum.inl j) = _
        simp [hN]
      · rw [if_neg hN] at h
        cases h
    | some m =>
      rw [seqStatus_cons_crossing j a η β N qs xs m hf] at h
      have hp := ih (xs.drop m) h
      let k := seqConsumed qs (xs.drop m)
      simp only [seqConsumed,hf]
      change seqStatus ((j,a,η,β,N) :: qs) (xs.take (m+k)) = Sum.inr b
      have hsome := firstCrossing_take a η β N xs m (m+k) hf
      rw [if_pos (Nat.le_add_right _ _)] at hsome
      rw [seqStatus_cons_crossing j a η β N qs _ m hsome, List.drop_take, Nat.add_sub_cancel_left]
      exact hp

end MetricMinTest.Supplement
end

 
section
namespace MetricMinTest.Supplement

open Classical in


private theorem twoPhase_stopTime_le_screen_plus_consumed {ι : Type} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] (d : ι → ι → ℝ) (γ δ : ℝ) (Z : Finset ι) (r : ℝ)
    (w : ι → ℝ) (ord : List ι) (ξ : (twoPhase d γ δ Z r w ord).Ξ)
    (ω : ι → ℕ → ℝ) (N : ℕ)
    (hstop : (twoPhase d γ δ Z r w ord).next ξ ((twoPhase d γ δ Z r w ord).hist ξ ω N) = none) :
  let h := (twoPhase d γ δ Z r w ord).hist ξ ω N
  let L' : ℝ := Real.log (2 / δ)
  let T1 : ℕ := ⌈(8 * L' + 16 * Real.log (regionRatio d γ Z r)) * regionWorkload d γ Z r⌉₊
  let stat : ι → List (ι × ℝ) → ℕ → ℝ := fun z h t =>
    ((h.take t).map (fun p => max (γ - r - d z p.1) 0 * (p.2 - r - d z p.1) -
      (max (γ - r - d z p.1) 0) ^ 2 / 2)).sum
  let survivors : List (ι × ℝ) → List ι := fun h =>
    ord.filter (fun z => decide (z ∈ Z ∧ ∀ t ≤ T1, stat z h t < L'))
  let tests : List (ι × ℝ) → List (ι × ℝ × ℝ × ℝ × ℕ) := fun h =>
    (survivors h).map (fun z => (z, r, γ - r, L',
      ⌈32 * ((γ - r) ^ 2)⁻¹ * (L' + Real.log ((survivors h).length : ℝ))⌉₊))
  (twoPhase d γ δ Z r w ord).stopTime ξ ω ≤
    ((T1 + seqConsumed (tests (h.take T1)) ((h.drop T1).map Prod.snd) : ℕ) : ℕ∞) := by
  intro h L' T1 stat survivors tests
  let T := twoPhase d γ δ Z r w ord
  let k := seqConsumed (tests (h.take T1)) ((h.drop T1).map Prod.snd)
  change (if h.length < T1 then some (ξ h.length) else
    (seqStatus (tests (h.take T1)) ((h.drop T1).map Prod.snd)).elim some (fun _ => none))
    = none at hstop
  have hh : ¬ h.length < T1 := by
    intro ht
    rw [if_pos ht] at hstop
    cases hstop
  rw [if_neg hh] at hstop
  have hterm : ∃ b, seqStatus (tests (h.take T1)) ((h.drop T1).map Prod.snd) = Sum.inr b := by
    cases he : seqStatus (tests (h.take T1)) ((h.drop T1).map Prod.snd) with
    | inl j => rw [he] at hstop; cases hstop
    | inr b => exact ⟨b,rfl⟩
  obtain ⟨b,hb⟩ := hterm
  have hk : T1+k ≤ h.length := by
    have hc : k ≤ ((h.drop T1).map Prod.snd).length := seqConsumed_le_length _ _
    simp only [List.length_map, List.length_drop] at hc
    omega
  have hshort := seqStatus_terminal_at_consumed _ _ b hb
  change seqStatus (tests (h.take T1)) (((h.drop T1).map Prod.snd).take k) = Sum.inr b at hshort
  have hq : T.next ξ (T.hist ξ ω (T1+k)) = none := by
    rw [← RegionalC1_hist_take_eq_hist T ξ ω N (T1+k) hk]
    change (if (h.take (T1+k)).length < T1 then some (ξ (h.take (T1+k)).length)
      else (seqStatus (tests ((h.take (T1+k)).take T1))
        (((h.take (T1+k)).drop T1).map Prod.snd)).elim some (fun _ => none)) = none
    have hr : ¬ (h.take (T1+k)).length < T1 := by rw [List.length_take]; omega
    rw [if_neg hr, List.take_take, min_eq_left (by omega : T1 ≤ T1+k),
      List.drop_take, List.map_take, Nat.add_sub_cancel_left, hshort]
    rfl
  change T.stopTime ξ ω ≤ ((T1+k : ℕ) : ℕ∞)
  unfold Tester.stopTime
  exact iInf_le_of_le (T1+k) (iInf_le _ hq)

end MetricMinTest.Supplement
end

 
section
namespace MetricMinTest.Supplement



private theorem capped_time_eq_of_certificate (a η β : ℝ) (N n : ℕ) (X : ℕ → ℝ)
    (hnN : n ≤ N)
    (hno : ∀ t, 1 ≤ t → t < n → oneStreamStat η a X t < β)
    (hstop : n = N ∨ (1 ≤ n ∧ β ≤ oneStreamStat η a X n)) :
    min (N : ℕ∞) (oneStreamTime η a β X) = (n : ℕ∞) := by
  apply le_antisymm
  · rcases hstop with he | hc
    · rw [he]
      exact min_le_left _ _
    · apply (min_le_right _ _).trans
      unfold oneStreamTime
      exact iInf_le_of_le n (iInf_le _ hc)
  · apply le_min (by exact_mod_cast hnN)
    unfold oneStreamTime
    refine le_iInf (fun t => le_iInf (fun ht => ?_))
    have ht' : n ≤ t := by
      by_contra hb
      exact not_lt_of_ge ht.2 (hno t ht.1 (Nat.lt_of_not_ge hb))
    exact_mod_cast ht'



private theorem firstCrossing_some_certificate (a η β : ℝ) (N n : ℕ) (xs : List ℝ)
    (h : firstCrossing a η β N xs = some n) :
    n ≤ N ∧ n ≤ xs.length ∧
    (∀ t, 1 ≤ t → t < n → oneStreamStat η a (fun s => xs.getD s 0) t < β) ∧
    1 ≤ n ∧ β ≤ oneStreamStat η a (fun s => xs.getD s 0) n := by
  classical
  have hn := List.mem_range'_1.mp (List.mem_of_find?_eq_some h)
  have hc := List.find?_some h
  have hc' : n ≤ xs.length ∧ β ≤ oneStreamStat η a (fun s => xs.getD s 0) n :=
    of_decide_eq_true hc
  refine ⟨by omega,hc'.1,?_,hn.1,hc'.2⟩
  intro t ht1 htn
  have hnone := firstCrossing_take a η β N xs n t h
  rw [if_neg (Nat.not_le.mpr htn)] at hnone
  by_contra he
  have hstat := le_of_not_gt he
  unfold firstCrossing at hnone
  have htN : t < 1+N := by omega
  have htlen : t ≤ (xs.take t).length := by simp; omega
  exact List.find?_eq_none.mp hnone t (List.mem_range'_1.mpr ⟨ht1,htN⟩)
    (decide_eq_true ⟨htlen, (oneStreamStat_take xs t t le_rfl) ▸ hstat⟩)



private theorem firstCrossing_none_certificate (a η β : ℝ) (N : ℕ) (xs : List ℝ)
    (hlen : N ≤ xs.length) (h : firstCrossing a η β N xs = none) :
    ∀ t, 1 ≤ t → t ≤ N → oneStreamStat η a (fun s => xs.getD s 0) t < β := by
  classical
  unfold firstCrossing at h
  intro t ht1 ht
  by_contra he
  exact List.find?_eq_none.mp h t (List.mem_range'_1.mpr ⟨ht1,by omega⟩)
    (decide_eq_true ⟨ht.trans hlen,le_of_not_gt he⟩)

end MetricMinTest.Supplement
end

 
section
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace MetricMinTest.Supplement



private theorem lintegral_gate_of_event_product {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (μ : Measure Ω) (G : Set Ω) (hG : MeasurableSet G) (f : Ω → E) (hf : Measurable f)
    (cost : E → ℝ≥0∞) (hc : Measurable cost)
    (hind : ∀ B : Set E, MeasurableSet B → μ (G ∩ f ⁻¹' B) = μ G * μ (f ⁻¹' B)) :
    (∫⁻ x, G.indicator (cost ∘ f) x ∂μ) = μ G * (∫⁻ x, cost (f x) ∂μ) := by
  have he : (μ.restrict G).map f = μ G • μ.map f := by
    ext B hB
    rw [Measure.map_apply hf hB, Measure.restrict_apply (hf hB), Set.inter_comm, hind B hB,
      Measure.smul_apply, Measure.map_apply hf hB]
    rfl
  calc
    _ = ∫⁻ x in G, cost (f x) ∂μ := lintegral_indicator hG _
    _ = ∫⁻ y, cost y ∂((μ.restrict G).map f) := (lintegral_map hc hf).symm
    _ = μ G * (∫⁻ y, cost y ∂(μ.map f)) := by rw [he, lintegral_smul_measure]; rfl
    _ = _ := congrArg (fun x => μ G * x) (lintegral_map hc hf)

end MetricMinTest.Supplement
end

 
section
open MeasureTheory
open scoped ENNReal

namespace MetricMinTest.Supplement

private theorem oneStreamTime_measurable (η a β : ℝ) :
    Measurable (fun xs : ℕ → ℝ => (oneStreamTime η a β xs : ℝ≥0∞)) := by
  classical
  simp only [oneStreamTime, ENat.toENNReal_iInf]
  apply Measurable.iInf
  intro n
  have he : (fun xs : ℕ → ℝ => ⨅ (_ : 1 ≤ n ∧ β ≤ oneStreamStat η a xs n),
      ((n : ℕ∞) : ℝ≥0∞)) =
      (fun xs : ℕ → ℝ => if 1 ≤ n ∧ β ≤ oneStreamStat η a xs n then
        ((n : ℕ∞) : ℝ≥0∞) else ⊤) := by
    funext xs
    by_cases h : 1 ≤ n ∧ β ≤ oneStreamStat η a xs n <;> simp [h]
  rw [he]
  apply Measurable.ite _ measurable_const measurable_const
  have hh : Measurable (fun xs => oneStreamStat η a xs n) := by
    unfold oneStreamStat
    fun_prop
  exact (MeasurableSet.const _).inter (measurableSet_le measurable_const hh)

end MetricMinTest.Supplement
end

 
section
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace MetricMinTest.Supplement



private theorem twoPhase_gated_stream_mean {ι : Type} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (d : ι → ι → ℝ) (γ δ : ℝ) (Z : Finset ι) (r : ℝ) (w : ι → ℝ) (ord : List ι)
    (j : ι) (start m : ℕ) (ν : ι → Measure ℝ) [∀ j, IsProbabilityMeasure (ν j)]
    (seed : Measure (ℕ → ι)) [IsProbabilityMeasure seed]
    (cost : (ℕ → ℝ) → ℝ≥0∞) (hc : Measurable cost) :
    let T := twoPhase d γ δ Z r w ord
    let Ω := (ℕ → ι) × RegionalC1_Tape ι
    let G : Set Ω := {p | RegionalC1_cleanupGate T p.1 p.2 j start m}
    let σ := Measure.infinitePi (fun j => Measure.infinitePi (fun _ : ℕ => ν j))
    let μ := seed.prod σ
    (∫⁻ p, G.indicator (fun p => cost (fun t => p.2 j (m+t))) p ∂μ) =
      μ G * (∫⁻ xs, cost xs ∂(Measure.infinitePi (fun _ : ℕ => ν j))) := by
  intro T Ω G σ μ
  let f₀ : RegionalC1_Tape ι → (ℕ → ℝ) := fun ω t => ω j (m+t)
  let f : Ω → (ℕ → ℝ) := f₀ ∘ Prod.snd
  have hf₀ : Measurable f₀ := measurable_pi_lambda _
    (fun t => (measurable_pi_apply (m+t)).comp (measurable_pi_apply j))
  have hf : Measurable f := hf₀.comp measurable_snd
  have hG : MeasurableSet G := RegionalC1_twoPhase_cleanupGate_measurable d γ δ Z r w ord j start m
  have hTape : iIndepFun (fun (i : ι × ℕ) (ω : RegionalC1_Tape ι) => ω i.1 i.2) σ :=
    iIndepFun_uncurry_infinitePi' (X := fun _ _ x => x) (fun j _ => ν j)
      (fun _ _ => measurable_id)
  have he (B : Set (ℕ → ℝ)) (hB : MeasurableSet B) : μ (G ∩ f ⁻¹' B) = μ G * μ (f ⁻¹' B) := by
    apply prod_gate_and_tape_event seed σ G (f₀ ⁻¹' B) hG (hf₀ hB)
    intro ξ
    have hg₀ : MeasurableSet {ω : RegionalC1_Tape ι | RegionalC1_cleanupGate T ξ ω j start m} := by
      change MeasurableSet ((fun ω : RegionalC1_Tape ι => (ξ,ω)) ⁻¹' G)
      exact (measurable_const.prodMk measurable_id) hG
    have hg : MeasurableSet {ω : RegionalC1_Tape ι | RegionalC1_cleanupGate T ξ ω j start m ∧
        (fun _ : List (ι × ℝ) => 0) (T.hist ξ ω start) = 0} := by
      simpa only [and_true] using hg₀
    change σ ({ω : RegionalC1_Tape ι | RegionalC1_cleanupGate T ξ ω j start m} ∩
      {ω | (fun t => ω j (m+t)) ∈ B}) =
        σ {ω | RegionalC1_cleanupGate T ξ ω j start m} * σ {ω | (fun t => ω j (m+t)) ∈ B}
    simpa only [and_true] using countedGate_independent_suffix_event T ξ σ hTape j start m 0
      (fun _ => 0) B hB hg
  have hmap (B : Set (ℕ → ℝ)) (hB : MeasurableSet B) :
      μ.map f B = Measure.infinitePi (fun _ : ℕ => ν j) B := by
    rw [Measure.map_apply hf hB]
    change (seed.prod σ) (Prod.snd ⁻¹' (f₀ ⁻¹' B)) = _
    rw [Measure.prod_apply (measurable_snd (hf₀ hB))]
    change (∫⁻ _ : ℕ → ι, σ (f₀ ⁻¹' B) ∂seed) = _
    rw [lintegral_const, measure_univ, mul_one]
    let tail : (ℕ → ℝ) → (ℕ → ℝ) := fun xs t => xs (m+t)
    have htail : Measurable tail := measurable_pi_lambda _ (fun t => measurable_pi_apply _)
    change σ ((fun ω : RegionalC1_Tape ι => ω j) ⁻¹' (tail ⁻¹' B)) = _
    rw [← Measure.map_apply (measurable_pi_apply j) (htail hB)]
    change ((Measure.infinitePi (fun k => Measure.infinitePi (fun _ : ℕ => ν k))).map
      (fun ω : RegionalC1_Tape ι => ω j)) (tail ⁻¹' B) = _
    rw [Measure.infinitePi_map_eval, ← Measure.map_apply htail hB]
    change ((Measure.infinitePi (fun _ : ℕ => ν j)).map (fun xs (t : ℕ) => xs (m+t))) B = _
    rw [RegionalC1_iid_tail_map]
  have hμ : μ.map f = Measure.infinitePi (fun _ : ℕ => ν j) := Measure.ext hmap
  change (∫⁻ x, G.indicator (cost ∘ f) x ∂μ) = _
  rw [lintegral_gate_of_event_product μ G hG f hf cost hc he, ← lintegral_map hc hf, hμ]

end MetricMinTest.Supplement
end

 
section
open MeasureTheory
open scoped ENNReal BigOperators

namespace MetricMinTest.Supplement

open Classical in


private theorem sum_gate_measures_le_expected_survivors {Ω ι : Type}
    [MeasurableSpace Ω] [Fintype ι] (μ : Measure Ω)
    (S : Ω → Finset ι) (G : ι × ℕ → Set Ω)
    (hG : ∀ i, MeasurableSet (G i))
    (hmem : ∀ z m x, x ∈ G (z,m) → z ∈ S x)
    (hunique : ∀ z m n x, x ∈ G (z,m) → x ∈ G (z,n) → m = n) :
    (∑' i, μ (G i)) ≤ ∫⁻ x, ((S x).card : ℝ≥0∞) ∂μ := by
  let f (i : ι × ℕ) : Ω → ℝ≥0∞ := (G i).indicator (fun _ => 1)
  have hf (i : ι × ℕ) : Measurable (f i) := measurable_const.indicator (hG i)
  have hsum (x : Ω) : (∑' i, f i x) ≤ ((S x).card : ℝ≥0∞) := by
    let active (z : ι) := ∃ m : ℕ, x ∈ G (z,m)
    have hsingle (z : ι) : (∑' m : ℕ, f (z,m) x) = if active z then 1 else 0 := by
      by_cases ha : active z
      · obtain ⟨m,hm⟩ := ha
        rw [if_pos ⟨m,hm⟩, tsum_eq_single m]
        · exact Set.indicator_of_mem hm _
        · intro n hn
          exact Set.indicator_of_notMem (fun hx => hn (hunique z n m x hx hm)) _
      · rw [if_neg ha]
        have he : (fun m : ℕ => f (z,m) x) = fun _ => 0 := by
          funext m
          exact Set.indicator_of_notMem (fun hh => ha ⟨m,hh⟩) _
        rw [he, tsum_zero]
    rw [ENNReal.tsum_prod', tsum_fintype]
    simp_rw [hsingle]
    have heq : (∑ z : ι, if active z then (1 : ℝ≥0∞) else 0) =
        ∑ z ∈ S x, if active z then (1 : ℝ≥0∞) else 0 := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro z _ hnot
      exact if_neg (fun ⟨m,hm⟩ => hnot (hmem z m x hm))
    rw [heq]
    calc
      _ ≤ ∑ _z ∈ S x, (1 : ℝ≥0∞) := by
        apply Finset.sum_le_sum
        intro z _
        split <;> simp
      _ = _ := by simp
  calc
    _ = ∑' i, ∫⁻ x, f i x ∂μ := by simp_rw [f, lintegral_indicator_const (hG _), one_mul]
    _ = ∫⁻ x, ∑' i, f i x ∂μ := (lintegral_tsum (fun i => (hf i).aemeasurable)).symm
    _ ≤ _ := lintegral_mono hsum

end MetricMinTest.Supplement
end

 
section
namespace MetricMinTest.Supplement

 
private def CleanupPiece {ι : Type} (tests : List (RegionalC1_Test ι)) (xs : List ℝ)
    (q : RegionalC1_Test ι) (k n : ℕ) : Prop :=
  q ∈ tests ∧ 0 < n ∧ n ≤ q.2.2.2.2 ∧ k+n ≤ xs.length ∧
  (∀ t, 1 ≤ t → t < n →
    oneStreamStat q.2.2.1 q.2.1 (fun s => (xs.drop k).getD s 0) t < q.2.2.2.1) ∧
  (n = q.2.2.2.2 ∨ (1 ≤ n ∧ q.2.2.2.1 ≤
    oneStreamStat q.2.2.1 q.2.1 (fun s => (xs.drop k).getD s 0) n)) ∧
  (∀ t, t < n → seqStatus tests (xs.take (k+t)) = Sum.inl q.1) ∧
  (∀ t, t < k → seqStatus tests (xs.take t) ≠ Sum.inl q.1)



private theorem seqConsumed_certified_trace {ι : Type} (tests : List (RegionalC1_Test ι)) (xs : List ℝ)
    (b : Bool) (h : seqStatus tests xs = Sum.inr b)
    (hnd : (tests.map Prod.fst).Nodup) (hcap : ∀ q ∈ tests, 0 < q.2.2.2.2) :
    ∃ tr : List (RegionalC1_Test ι × ℕ × ℕ),
      (tr.map (fun p => p.1.1)).Nodup ∧ (tr.map (fun p => p.2.2)).sum = seqConsumed tests xs ∧
      ∀ p ∈ tr, CleanupPiece tests xs p.1 p.2.1 p.2.2 := by
  classical
  induction tests generalizing xs with
  | nil => exact ⟨[], by simp, by simp [seqConsumed], by simp⟩
  | cons q qs ih =>
    rcases q with ⟨j,a,η,β,N⟩
    have hNpos : 0 < N := hcap (j,a,η,β,N) List.mem_cons_self
    cases hf : firstCrossing a η β N xs with
    | none =>
      change (match firstCrossing a η β N xs with
        | some m => seqStatus qs (xs.drop m)
        | none => if N ≤ xs.length then Sum.inr false else Sum.inl j) = Sum.inr b at h
      rw [hf] at h
      change (if N ≤ xs.length then Sum.inr false else Sum.inl j) = Sum.inr b at h
      have hN : N ≤ xs.length := by
        by_contra he
        rw [if_neg he] at h
        cases h
      refine ⟨[((j,a,η,β,N),0,N)], by simp, by simp [seqConsumed,hf,min_eq_left hN], ?_⟩
      intro q hq
      simp only [List.mem_singleton] at hq
      subst q
      refine ⟨List.mem_cons_self,hNpos,le_rfl,by simpa,?_,Or.inl rfl,?_,fun t ht => by change t < 0 at ht; omega⟩
      · intro t h1 ht
        simpa using firstCrossing_none_certificate a η β N xs hN hf t h1 ht.le
      · intro t ht
        change t < N at ht
        simp only [Nat.zero_add]
        exact seqStatus_cons_pending j a η β N qs _
          (firstCrossing_none_take a η β N xs t hf) (by simp; omega)
    | some m =>
      obtain ⟨hmN,hm,hno,hmpos,hcross⟩ := firstCrossing_some_certificate a η β N m xs hf
      rw [seqStatus_cons_crossing j a η β N qs xs m hf] at h
      have hnd' : j ∉ qs.map Prod.fst ∧ (qs.map Prod.fst).Nodup := by simpa using hnd
      obtain ⟨tr,htr,hcost,hpieces⟩ := ih (xs.drop m) h hnd'.2
        (fun q hq => hcap q (List.mem_cons_of_mem _ hq))
      let shift : RegionalC1_Test ι × ℕ × ℕ → RegionalC1_Test ι × ℕ × ℕ := fun p => (p.1,m+p.2.1,p.2.2)
      refine ⟨((j,a,η,β,N),0,m) :: tr.map shift,?_,?_,?_⟩
      · simp only [List.map_cons, List.map_map, List.nodup_cons]
        change j ∉ tr.map (fun p => p.1.1) ∧ (tr.map (fun p => p.1.1)).Nodup
        refine ⟨?_,htr⟩
        intro hj
        obtain ⟨p,hp,he⟩ := List.mem_map.mp hj
        exact hnd'.1 (List.mem_map.mpr ⟨p.1,(hpieces p hp).1,he⟩)
      · simp only [List.map_cons, List.map_map, List.sum_cons,seqConsumed,hf]
        change m + (tr.map (fun p => p.2.2)).sum = m + seqConsumed qs (xs.drop m)
        rw [hcost]
      · intro p hp
        rcases List.mem_cons.mp hp with he | hp
        · subst p
          refine ⟨List.mem_cons_self,hmpos,hmN,by simpa,?_,?_,?_,fun t ht => by change t < 0 at ht; omega⟩
          · simpa using hno
          · exact Or.inr ⟨hmpos,by simpa using hcross⟩
          · intro t ht
            change t < m at ht
            simp only [Nat.zero_add]
            have hnone := firstCrossing_take a η β N xs m t hf
            rw [if_neg (Nat.not_le.mpr ht)] at hnone
            exact seqStatus_cons_pending j a η β N qs _ hnone (by simp; omega)
        · obtain ⟨orig,horig,heq⟩ := List.mem_map.mp hp
          subst p
          obtain ⟨hq,hn,hnN,hlen,hprev,hend,hactive,hfirst⟩ := hpieces orig horig
          have hne : j ≠ orig.1.1 := fun hh => hnd'.1 (hh ▸ List.mem_map.mpr ⟨orig.1,hq,rfl⟩)
          change CleanupPiece ((j,a,η,β,N) :: qs) xs orig.1 (m+orig.2.1) orig.2.2
          refine ⟨List.mem_cons_of_mem _ hq,hn,hnN,?_,?_,?_,?_,?_⟩
          · simp only [List.length_drop] at hlen
            omega
          · simpa only [List.drop_drop, Nat.add_comm] using hprev
          · simpa only [List.drop_drop, Nat.add_comm] using hend
          · intro t ht
            have hsome := firstCrossing_take a η β N xs m (m+orig.2.1+t) hf
            rw [if_pos (by omega)] at hsome
            rw [seqStatus_cons_crossing j a η β N qs _ m hsome, List.drop_take]
            have he : m + orig.2.1 + t - m = orig.2.1+t := by omega
            rw [he]
            exact hactive t ht
          · intro t ht
            by_cases htm : t < m
            · have hnone := firstCrossing_take a η β N xs m t hf
              rw [if_neg (Nat.not_le.mpr htm)] at hnone
              rw [seqStatus_cons_pending j a η β N qs _ hnone (by simp; omega)]
              exact fun he => hne (Sum.inl.inj he)
            · have hsome := firstCrossing_take a η β N xs m t hf
              rw [if_pos (by omega)] at hsome
              rw [seqStatus_cons_crossing j a η β N qs _ m hsome, List.drop_take]
              exact hfirst (t-m) (by omega)

end MetricMinTest.Supplement
end

 
section
namespace MetricMinTest.Supplement

open Classical in


private theorem twoPhase_cleanup_piece_on_tape {ι : Type} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] (d : ι → ι → ℝ) (γ δ : ℝ) (Z : Finset ι) (r : ℝ)
    (w : ι → ℝ) (ord : List ι) (ξ : (twoPhase d γ δ Z r w ord).Ξ)
    (ω : ι → ℕ → ℝ) (N : ℕ) (q : RegionalC1_Test ι) (k n : ℕ) :
  let h := (twoPhase d γ δ Z r w ord).hist ξ ω N
  let L' : ℝ := Real.log (2 / δ)
  let T1 : ℕ := ⌈(8 * L' + 16 * Real.log (regionRatio d γ Z r)) * regionWorkload d γ Z r⌉₊
  let stat : ι → List (ι × ℝ) → ℕ → ℝ := fun z h t =>
    ((h.take t).map (fun p => max (γ - r - d z p.1) 0 * (p.2 - r - d z p.1) -
      (max (γ - r - d z p.1) 0) ^ 2 / 2)).sum
  let survivors : List (ι × ℝ) → List ι := fun h =>
    ord.filter (fun z => decide (z ∈ Z ∧ ∀ t ≤ T1, stat z h t < L'))
  let tests : List (ι × ℝ) → List (ι × ℝ × ℝ × ℝ × ℕ) := fun h =>
    (survivors h).map (fun z => (z, r, γ - r, L',
      ⌈32 * ((γ - r) ^ 2)⁻¹ * (L' + Real.log ((survivors h).length : ℝ))⌉₊))
  CleanupPiece (tests (h.take T1)) ((h.drop T1).map Prod.snd) q k n →
  let m := RegionalC1_streamCount q.1 (h.take (T1+k))
  RegionalC1_cleanupGate (twoPhase d γ δ Z r w ord) ξ ω q.1 T1 m ∧
  min (q.2.2.2.2 : ℕ∞)
    (oneStreamTime q.2.2.1 q.2.1 q.2.2.2.1 (fun t => ω q.1 (m+t))) = (n : ℕ∞) := by
  intro h L' T1 stat survivors tests ⟨hq,hpos,hcap,hkn,hprev,hend,hactive,hfirst⟩ m
  have hlen : T1+k+n ≤ h.length := by
    simp only [List.length_map, List.length_drop] at hkn
    omega
  have hlabels : ∀ t, t < n → ∀ hv : T1+k+t < h.length, h[T1+k+t].1 = q.1 := by
    intro t ht hv
    have hreplay := RegionalC1_hist_replay_label (twoPhase d γ δ Z r w ord) ξ ω N (T1+k+t) hv
    change (twoPhase d γ δ Z r w ord).next ξ (h.take (T1+k+t)) = some h[T1+k+t].1 at hreplay
    change (if (h.take (T1+k+t)).length < T1 then some (ξ (h.take (T1+k+t)).length)
      else (seqStatus (tests ((h.take (T1+k+t)).take T1))
        (((h.take (T1+k+t)).drop T1).map Prod.snd)).elim some (fun _ => none)) = _ at hreplay
    have hlong : ¬ (h.take (T1+k+t)).length < T1 := by rw [List.length_take]; omega
    rw [if_neg hlong, List.take_take, min_eq_left (by omega : T1 ≤ T1+k+t),
      List.drop_take, List.map_take] at hreplay
    have he : T1+k+t-T1 = k+t := by omega
    rw [he, hactive t ht] at hreplay
    exact (Option.some.inj hreplay).symm

  have heq (t : ℕ) (ht : t ≤ n) :
      oneStreamStat q.2.2.1 q.2.1
        (fun s => (((h.drop T1).map Prod.snd).drop k).getD s 0) t =
      oneStreamStat q.2.2.1 q.2.1 (fun s => ω q.1 (m+s)) t := by
    rw [← List.map_drop, List.drop_drop]
    exact oneStreamStat_hist_tail (twoPhase d γ δ Z r w ord) ξ ω N q.1 (T1+k) t
      q.2.2.1 q.2.1 (by change T1+k+t ≤ h.length; omega)
      (fun s hs hv => hlabels s (hs.trans_le ht) hv)
  constructor
  · have hk : T1+k ≤ h.length := by
      simp only [List.length_map, List.length_drop] at hkn
      omega
    have hnext (u : ℕ) (hu : T1+u ≤ h.length) :
        (twoPhase d γ δ Z r w ord).next ξ ((twoPhase d γ δ Z r w ord).hist ξ ω (T1+u)) =
        (seqStatus (tests (h.take T1)) (((h.drop T1).map Prod.snd).take u)).elim some (fun _ => none) := by
      rw [← RegionalC1_hist_take_eq_hist (twoPhase d γ δ Z r w ord) ξ ω N (T1+u) hu]
      change (if (h.take (T1+u)).length < T1 then some (ξ (h.take (T1+u)).length)
        else (seqStatus (tests ((h.take (T1+u)).take T1))
          (((h.take (T1+u)).drop T1).map Prod.snd)).elim some (fun _ => none)) = _
      have hr : ¬ (h.take (T1+u)).length < T1 := by rw [List.length_take]; omega
      rw [if_neg hr, List.take_take, min_eq_left (by omega : T1 ≤ T1+u),
        List.drop_take, List.map_take, Nat.add_sub_cancel_left]
    refine ⟨T1+k, by omega, ?_, ?_, ?_⟩
    · rw [hnext k hk]
      have hc := hactive 0 hpos
      simp only [Nat.add_zero] at hc
      rw [hc]
      rfl
    · exact congrArg (RegionalC1_streamCount q.1) (RegionalC1_hist_take_eq_hist (twoPhase d γ δ Z r w ord) ξ ω N (T1+k) hk).symm
    · intro v hv hlt hbad
      let u := v-T1
      have he : T1+u = v := by dsimp [u]; omega
      rw [← he, hnext u (by omega)] at hbad
      apply hfirst u (by omega)
      cases hx : seqStatus (tests (h.take T1)) (((h.drop T1).map Prod.snd).take u) with
      | inl i =>
        rw [hx] at hbad
        exact congrArg Sum.inl (Option.some.inj hbad)
      | inr b => rw [hx] at hbad; cases hbad
  · apply capped_time_eq_of_certificate _ _ _ _ _ _ hcap
    · intro t h1 ht
      rw [← heq t ht.le]
      exact hprev t h1 ht
    · rcases hend with hcap' | ⟨h1,hb⟩
      · exact Or.inl hcap'
      · exact Or.inr ⟨h1, heq n le_rfl ▸ hb⟩

end MetricMinTest.Supplement
end

 
section
open scoped ENNReal BigOperators

namespace MetricMinTest.Supplement

open Classical in


private theorem twoPhase_sample_count_le_gated_streams {ι : Type} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] (d : ι → ι → ℝ) (γ δ : ℝ) (Z : Finset ι) (r : ℝ)
    (w : ι → ℝ) (ord : List ι) (ξ : (twoPhase d γ δ Z r w ord).Ξ)
    (ω : ι → ℕ → ℝ) (N : ℕ) (hnd : ord.Nodup) (hγ : r < γ)
    (hδ : δ ∈ Set.Ioc (0 : ℝ) (1/4))
    (hstop : (twoPhase d γ δ Z r w ord).next ξ ((twoPhase d γ δ Z r w ord).hist ξ ω N) = none) :
  let _h := (twoPhase d γ δ Z r w ord).hist ξ ω N
  let L' : ℝ := Real.log (2 / δ)
  let T1 : ℕ := ⌈(8 * L' + 16 * Real.log (regionRatio d γ Z r)) * regionWorkload d γ Z r⌉₊
  let _stat : ι → List (ι × ℝ) → ℕ → ℝ := fun z h t =>
    ((h.take t).map (fun p => max (γ - r - d z p.1) 0 * (p.2 - r - d z p.1) -
      (max (γ - r - d z p.1) 0) ^ 2 / 2)).sum
  let _survivors : List (ι × ℝ) → List ι := fun h =>
    ord.filter (fun z => decide (z ∈ Z ∧ ∀ t ≤ T1, _stat z h t < L'))
  let _tests : List (ι × ℝ) → List (ι × ℝ × ℝ × ℝ × ℕ) := fun h =>
    (_survivors h).map (fun z => (z, r, γ - r, L',
      ⌈32 * ((γ - r) ^ 2)⁻¹ * (L' + Real.log ((_survivors h).length : ℝ))⌉₊))
  ((twoPhase d γ δ Z r w ord).stopTime ξ ω : ℝ≥0∞) ≤
    (T1 : ℝ≥0∞) + ∑' i : ι × ℕ, if RegionalC1_cleanupGate (twoPhase d γ δ Z r w ord) ξ ω i.1 T1 i.2
      then (oneStreamTime (γ-r) r L' (fun t => ω i.1 (i.2+t)) : ℝ≥0∞) else 0 := by
  intro h L' T1 stat survivors tests
  have hclock := twoPhase_stopTime_le_screen_plus_consumed d γ δ Z r w ord ξ ω N hstop
  change (if h.length < T1 then some (ξ h.length) else
    (seqStatus (tests (h.take T1)) ((h.drop T1).map Prod.snd)).elim some (fun _ => none))
    = none at hstop
  have hh : ¬ h.length < T1 := by
    intro ht
    rw [if_pos ht] at hstop
    cases hstop
  rw [if_neg hh] at hstop
  have hterm : ∃ b, seqStatus (tests (h.take T1)) ((h.drop T1).map Prod.snd) = Sum.inr b := by
    cases he : seqStatus (tests (h.take T1)) ((h.drop T1).map Prod.snd) with
    | inl j => rw [he] at hstop; cases hstop
    | inr b => exact ⟨b,rfl⟩
  obtain ⟨b,hb⟩ := hterm
  have htestnd : ((tests (h.take T1)).map Prod.fst).Nodup := by
    change ((survivors (h.take T1)).map _).map Prod.fst |>.Nodup
    rw [List.map_map]
    change ((survivors (h.take T1)).map id).Nodup
    rw [List.map_id]
    exact hnd.filter _
  have hcaps : ∀ q ∈ tests (h.take T1), 0 < q.2.2.2.2 := by
    intro q hq
    obtain ⟨z,hz,he⟩ := List.mem_map.mp hq
    subst q
    change 0 < ⌈32 * ((γ-r)^2)⁻¹ * (L' + Real.log ((survivors (h.take T1)).length : ℝ))⌉₊
    apply Nat.ceil_pos.mpr
    have hL : 0 < L' := Real.log_pos ((lt_div_iff₀ hδ.1).2 (by linarith [hδ.2]))
    have hLen : 1 ≤ ((survivors (h.take T1)).length : ℝ) := by
      exact_mod_cast List.length_pos_of_mem hz
    have hln := Real.log_nonneg hLen
    have hη : 0 < γ-r := sub_pos.mpr hγ
    positivity
  obtain ⟨tr,htr,hcost,hpieces⟩ := seqConsumed_certified_trace _ _ b hb htestnd hcaps
  let key (p : RegionalC1_Test ι × ℕ × ℕ) : ι × ℕ := (p.1.1,RegionalC1_streamCount p.1.1 (h.take (T1+p.2.1)))
  let f (i : ι × ℕ) : ℝ≥0∞ := if RegionalC1_cleanupGate (twoPhase d γ δ Z r w ord) ξ ω i.1 T1 i.2
      then (oneStreamTime (γ-r) r L' (fun t => ω i.1 (i.2+t)) : ℝ≥0∞) else 0
  have hle (p : RegionalC1_Test ι × ℕ × ℕ) (hp : p ∈ tr) : (p.2.2 : ℝ≥0∞) ≤ f (key p) := by
    have hpiece := hpieces p hp
    obtain ⟨hg,hmin⟩ := twoPhase_cleanup_piece_on_tape d γ δ Z r w ord ξ ω N p.1
      p.2.1 p.2.2 hpiece
    have hq : p.1 ∈ tests (h.take T1) := hpiece.1
    obtain ⟨z,hz,hqeq⟩ := List.mem_map.mp hq
    rw [show f (key p) = (oneStreamTime (γ-r) r L' (fun t => ω p.1.1 ((key p).2+t)) : ℝ≥0∞)
      by exact if_pos hg]
    have hb' : (p.2.2 : ℕ∞) ≤ oneStreamTime p.1.2.2.1 p.1.2.1 p.1.2.2.2.1
      (fun t => ω p.1.1 ((key p).2+t)) := hmin.symm.le.trans (min_le_right _ _)
    have ha : p.1.2.2.1 = γ-r := congrArg (fun q : RegionalC1_Test ι => q.2.2.1) hqeq.symm
    have hr : p.1.2.1 = r := congrArg (fun q : RegionalC1_Test ι => q.2.1) hqeq.symm
    have hβ : p.1.2.2.2.1 = L' := congrArg (fun q : RegionalC1_Test ι => q.2.2.2.1) hqeq.symm
    rw [ha,hr,hβ] at hb'
    exact ENat.toENNReal_mono hb'
  have hu : (tr.map key).Nodup := by
    apply List.Nodup.of_map Prod.fst
    rw [List.map_map]
    change (tr.map (fun p => p.1.1)).Nodup
    exact htr
  have hsum : ((seqConsumed (tests (h.take T1)) ((h.drop T1).map Prod.snd) : ℕ) : ℝ≥0∞) ≤
      ∑' i, f i := by
    rw [← hcost, Nat.cast_list_sum, List.map_map]
    calc
      _ ≤ (tr.map (fun p => f (key p))).sum := List.sum_le_sum (fun p hp => hle p hp)
      _ = ∑ i ∈ (tr.map key).toFinset, f i := by
        calc
          _ = ((tr.map key).map f).sum := by rw [List.map_map]; rfl
          _ = _ := (List.sum_toFinset f hu).symm
      _ ≤ _ := ENNReal.sum_le_tsum _
  have ht := ENat.toENNReal_mono hclock
  push_cast at ht
  exact ht.trans (add_le_add_right hsum _)

end MetricMinTest.Supplement
end

 
section
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace MetricMinTest.Supplement

open Classical in


private theorem twoPhase_sample_bound_from_single_stream_and_survivors {ι : Type}
    [Fintype ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (d : ι → ι → ℝ) (γ δ : ℝ) (Z : Finset ι) (r : ℝ)
    (w : ι → ℝ) (ord : List ι) (hnd : ord.Nodup) (hγ : r < γ)
    (hδ : δ ∈ Set.Ioc (0 : ℝ) (1/4))
    (ν : ι → Measure ℝ) [∀ j, IsProbabilityMeasure (ν j)]
    (seed : Measure (ℕ → ι)) [IsProbabilityMeasure seed] (D B : ℝ≥0∞) :
  let T := twoPhase d γ δ Z r w ord
  let L' : ℝ := Real.log (2 / δ)
  let T1 : ℕ := ⌈(8 * L' + 16 * Real.log (regionRatio d γ Z r)) * regionWorkload d γ Z r⌉₊
  let stat : ι → List (ι × ℝ) → ℕ → ℝ := fun z h t =>
    ((h.take t).map (fun p => max (γ - r - d z p.1) 0 * (p.2 - r - d z p.1) -
      (max (γ - r - d z p.1) 0) ^ 2 / 2)).sum
  let survivors : List (ι × ℝ) → List ι := fun h =>
    ord.filter (fun z => decide (z ∈ Z ∧ ∀ t ≤ T1, stat z h t < L'))
  let σ := Measure.infinitePi (fun j => Measure.infinitePi (fun _ : ℕ => ν j))
  let μ := seed.prod σ
  (∀ j ∈ Z, (∫⁻ xs, (oneStreamTime (γ-r) r L' xs : ℝ≥0∞)
    ∂(Measure.infinitePi (fun _ : ℕ => ν j))) ≤ D) →
  (∫⁻ p : (ℕ → ι) × RegionalC1_Tape ι, ((survivors (T.hist p.1 p.2 T1)).length : ℝ≥0∞) ∂μ) ≤ B →
  (∫⁻ p : (ℕ → ι) × RegionalC1_Tape ι, (T.stopTime p.1 p.2 : ℝ≥0∞) ∂μ) ≤ (T1 : ℝ≥0∞) + D*B := by
  intro T L' T1 stat survivors σ μ hmean hB
  let Ω := (ℕ → ι) × RegionalC1_Tape ι
  let f (i : ι × ℕ) (p : Ω) : ℝ≥0∞ :=
    (oneStreamTime (γ-r) r L' (fun t => p.2 i.1 (i.2+t)) : ℝ≥0∞)
  let G (i : ι × ℕ) : Set Ω := {p | RegionalC1_cleanupGate T p.1 p.2 i.1 T1 i.2}
  let S (p : Ω) : Finset ι := (survivors (T.hist p.1 p.2 T1)).toFinset
  let g (i : ι × ℕ) := (G i).indicator (f i)
  have hg (i : ι × ℕ) : MeasurableSet (G i) := RegionalC1_twoPhase_cleanupGate_measurable d γ δ Z r w ord i.1 T1 i.2
  have hf (i : ι × ℕ) : Measurable (f i) := by
    let shift : RegionalC1_Tape ι → (ℕ → ℝ) := fun ω t => ω i.1 (i.2+t)
    have hshift : Measurable shift := measurable_pi_lambda _
      (fun t => (measurable_pi_apply (i.2+t)).comp (measurable_pi_apply i.1))
    exact (oneStreamTime_measurable (γ-r) r L').comp (hshift.comp measurable_snd)
  have hmem (z m) (p : Ω) (h : p ∈ G (z,m)) : z ∈ S p :=
    List.mem_toFinset.mpr (twoPhase_gated_label_is_survivor d γ δ Z r w ord p.1 p.2 z m h)
  have hu (z m n) (p : Ω) (hm : p ∈ G (z,m)) (hn : p ∈ G (z,n)) : m = n :=
    RegionalC1_cleanupGate_offset_unique T p.1 p.2 z T1 m n hm hn
  have hSc : (∑' i, μ (G i)) ≤ B := by
    refine (sum_gate_measures_le_expected_survivors μ S G hg hmem hu).trans ?_
    have he (p : Ω) : (S p).card = (survivors (T.hist p.1 p.2 T1)).length :=
      List.toFinset_card_of_nodup (hnd.filter _)
    simpa only [he] using hB
  have hpart (i : ι × ℕ) : (∫⁻ p, g i p ∂μ) ≤ D * μ (G i) := by
    have hidentity :
        (∫⁻ p, g i p ∂μ) = μ (G i) * (∫⁻ xs, (oneStreamTime (γ-r) r L' xs : ℝ≥0∞)
            ∂(Measure.infinitePi (fun _ : ℕ => ν i.1))) :=
      twoPhase_gated_stream_mean d γ δ Z r w ord i.1 T1 i.2 ν seed
        (fun xs => (oneStreamTime (γ-r) r L' xs : ℝ≥0∞)) (oneStreamTime_measurable (γ-r) r L')
    rw [hidentity]
    by_cases hem : (G i).Nonempty
    · obtain ⟨p,hp⟩ := hem
      have hm := twoPhase_gated_label_is_survivor d γ δ Z r w ord p.1 p.2 i.1 i.2 hp
      change i.1 ∈ ord.filter _ at hm
      have hz : i.1 ∈ Z := (of_decide_eq_true (List.mem_filter.mp hm).2 :
        i.1 ∈ Z ∧ ∀ t ≤ T1, stat i.1 (T.hist p.1 p.2 T1) t < L').1
      rw [mul_comm (μ (G i))]
      exact mul_le_mul' (hmean i.1 hz) le_rfl
    · have he : G i = ∅ := Set.not_nonempty_iff_eq_empty.mp hem
      simp [he]
  have hdom (p : Ω) : (T.stopTime p.1 p.2 : ℝ≥0∞) ≤ (T1 : ℝ≥0∞) + ∑' i, g i p := by
    have hex : ∃ n : ℕ, T.next p.1 (T.hist p.1 p.2 n) = none := by
      by_contra ht
      apply twoPhase_stops_on_every_input d γ δ Z r w ord p.1 p.2
      change T.stopTime p.1 p.2 = ⊤
      unfold Tester.stopTime
      apply top_unique
      exact le_iInf (fun n => le_iInf (fun hn => (ht ⟨n,hn⟩).elim))
    obtain ⟨N,hstop⟩ := hex
    exact twoPhase_sample_count_le_gated_streams d γ δ Z r w ord p.1 p.2 N hnd hγ hδ hstop
  calc
    _ ≤ ∫⁻ p : Ω, (T1 : ℝ≥0∞) + (∑' i, g i p) ∂μ := lintegral_mono hdom
    _ = (T1 : ℝ≥0∞) + ∑' i, (∫⁻ p, g i p ∂μ) := by
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
      rw [lintegral_tsum (fun i => ((hf i).indicator (hg i)).aemeasurable)]
    _ ≤ (T1 : ℝ≥0∞) + ∑' i, D * μ (G i) := add_le_add_right (ENNReal.tsum_le_tsum hpart) _
    _ ≤ _ := by
      rw [ENNReal.tsum_mul_left]
      exact add_le_add_right (mul_le_mul' le_rfl hSc) _

end MetricMinTest.Supplement
end

 
section
open MeasureTheory
open scoped BigOperators

namespace MetricMinTest.Supplement

private theorem measurable_countable_switch {Ω I Y : Type}
    [MeasurableSpace Ω] [MeasurableSpace I] [MeasurableSpace Y]
    [Countable I] [MeasurableSingletonClass I] (i : Ω → I) (hi : Measurable i)
    (F : I → Ω → Y) (hF : ∀ j, Measurable (F j)) :
    Measurable (fun x => F (i x) x) := by
  intro B hB
  have he : (fun x => F (i x) x) ⁻¹' B = ⋃ j, (i ⁻¹' {j}) ∩ ((F j) ⁻¹' B) := by
    ext x
    simp only [Set.mem_preimage,Set.mem_iUnion,Set.mem_inter_iff,Set.mem_singleton_iff]
    exact ⟨fun hx => ⟨i x,rfl,hx⟩,fun ⟨j,hj,hx⟩ => hj ▸ hx⟩
  rw [he]
  exact MeasurableSet.iUnion (fun j => (hi (measurableSet_singleton j)).inter (hF j hB))

private theorem screenStat_measurable {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (d : ι → ι → ℝ) (γ r : ℝ) (z : ι) (t : ℕ) :
    Measurable (fun p : (ℕ → ι) × RegionalC1_Tape ι => screenStat d γ r z p.1 p.2 t) := by
  classical
  let Ω := (ℕ → ι) × RegionalC1_Tape ι
  unfold screenStat
  apply Finset.measurable_sum
  intro s _
  let preDraws : Ω → Fin (s+1) → ι := fun p j => p.1 j
  have hprefix : Measurable preDraws := measurable_pi_lambda _ (fun j =>
    (measurable_pi_apply (j : ℕ)).comp measurable_fst)
  let current (v : Fin (s+1) → ι) := v ⟨s, Nat.lt_succ_self _⟩
  let count (v : Fin (s+1) → ι) :=
    ((Finset.range s).attach.filter (fun k =>
      v ⟨k.1, (Finset.mem_range.mp k.2).trans (Nat.lt_succ_self s)⟩ = current v)).card
  let F (v : Fin (s+1) → ι) (p : Ω) :=
    max (γ-r-d z (current v)) 0 * (p.2 (current v) (count v) - r - d z (current v)) -
    (max (γ-r-d z (current v)) 0)^2 / 2
  have hF (v) : Measurable (F v) := by
    have hv : Measurable (fun ω : RegionalC1_Tape ι => ω (current v) (count v)) :=
      (measurable_pi_apply (count v)).comp (measurable_pi_apply (current v))
    have ho : Measurable (fun p : Ω => p.2 (current v) (count v)) := hv.comp measurable_snd
    exact (measurable_const.mul (ho.sub_const r |>.sub_const _)).sub_const _
  have he (p : Ω) : screenObs p.1 p.2 s = p.2 (current (preDraws p)) (count (preDraws p)) := by
    unfold screenObs current count preDraws
    congr 1
    rw [Finset.card_filter, Finset.card_filter]
    apply congrArg (p.2 (p.1 s))
    change (∑ i ∈ Finset.range s, if p.1 i = p.1 s then 1 else 0) =
      ∑ i ∈ (Finset.range s).attach, (fun k : ℕ => if p.1 k = p.1 s then 1 else 0) i.1
    exact (Finset.sum_attach _ _).symm
  have hscore := measurable_countable_switch preDraws hprefix F hF
  change Measurable (fun p : Ω => max (γ-r-d z (p.1 s)) 0 *
    (screenObs p.1 p.2 s-r-d z (p.1 s)) - (max (γ-r-d z (p.1 s)) 0)^2/2)
  simpa only [he, F,current,preDraws] using hscore

end MetricMinTest.Supplement
end

 
section
open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace MetricMinTest.Supplement

open Classical in


private theorem twoPhase_cost_of_single_stage_bounds {ι : Type} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (d : ι → ι → ℝ) (γ δ : ℝ) (Z : Finset ι) (r : ℝ) (w : ι → ℝ) (ord : List ι)
    (hord : ∀ j, j ∈ ord) (hnd : ord.Nodup) (hZ : Z.Nonempty)
    (hδ : δ ∈ Set.Ioc (0 : ℝ) (1/4)) (hη : γ-r ∈ Set.Ioc (0 : ℝ) (1/4))
    (hH : 0 < regionWorkload d γ Z r)
    (hHη : 1 ≤ regionWorkload d γ Z r * (γ-r)^2)
    (hρ : 1 ≤ regionRatio d γ Z r)
    (P : Instance ι) (hw : ∀ i, 0 ≤ w i) (hW : 0 < ∑ i,w i) :
  let T := twoPhase d γ δ Z r w ord
  let H := regionWorkload d γ Z r
  let ρ := regionRatio d γ Z r
  let η := γ-r
  let L := Real.log (1/δ)
  let L' : ℝ := Real.log (2 / δ)
  let T1 : ℕ := ⌈(8 * L' + 16 * Real.log (regionRatio d γ Z r)) * regionWorkload d γ Z r⌉₊
  let stat : ι → List (ι × ℝ) → ℕ → ℝ := fun z h t =>
    ((h.take t).map (fun p => max (γ - r - d z p.1) 0 * (p.2 - r - d z p.1) -
      (max (γ - r - d z p.1) 0) ^ 2 / 2)).sum
  let survivors : List (ι × ℝ) → List ι := fun h =>
    ord.filter (fun z => decide (z ∈ Z ∧ ∀ t ≤ T1, stat z h t < L'))
  let μ := T.μξ.prod (streamLaw P)
  (∀ j ∈ Z, (∫⁻ xs, (oneStreamTime η r L' xs : ℝ≥0∞)
    ∂(Measure.infinitePi (fun _ : ℕ => P.law j))) ≤ ENNReal.ofReal (2*(L'+η)/η^2)) →
  (∀ j ∈ Z, (∫⁻ p : (ℕ → ι) × RegionalC1_Tape ι, ENNReal.ofReal (Real.exp (-(screenStat d γ r j p.1 p.2 T1)/2))
      ∂μ) ≤ ENNReal.ofReal (Real.exp (-(T1 : ℝ)/(16*H)))) →
  (∫⁻ p : (ℕ → ι) × RegionalC1_Tape ι, (T.stopTime p.1 p.2 : ℝ≥0∞) ∂μ) ≤
    ENNReal.ofReal (H * (15*L + 16*Real.log ρ + 1)) := by
  intro T H ρ η L L' T1 stat survivors μ hA hB
  letI : IsProbabilityMeasure (drawLaw w) := drawLaw_probability w hw hW
  let seed := Measure.infinitePi (fun _ : ℕ => drawLaw w)
  let Ω := (ℕ → ι) × RegionalC1_Tape ι
  let G (j : ι) : Set Ω := {p | screenStat d γ r j p.1 p.2 T1 < L'}
  have hm (j : ι) : MeasurableSet (G j) := measurableSet_lt
    (screenStat_measurable d γ r j T1) measurable_const
  have hX : (8*L'+16*Real.log ρ)*H ≤ (T1 : ℝ) := Nat.le_ceil _
  have hp (j) (hj : j ∈ Z) : μ (G j) ≤ ENNReal.ofReal ρ⁻¹ :=
    screen_survival_of_moment μ (fun p : Ω => screenStat d γ r j p.1 p.2 T1)
      (screenStat_measurable d γ r j T1) L' H ρ hH (by change 0 < regionRatio d γ Z r; linarith)
      T1 hX (hB j hj)
  have hc : (∫⁻ p : Ω, ((survivors (T.hist p.1 p.2 T1)).length : ℝ≥0∞) ∂μ)
      ≤ ENNReal.ofReal (H*η^2) := by
    refine (lintegral_mono ?_).trans (expected_survivors_le_workload μ Z G H η hH hη.1 hZ
      (fun j _ => hm j) (fun j hj => hp j hj))
    intro p
    have hnd' : (survivors (T.hist p.1 p.2 T1)).Nodup := hnd.filter _
    have hsub : (survivors (T.hist p.1 p.2 T1)).toFinset ⊆ Z.filter (fun j => p ∈ G j) := by
      intro j hj
      have hh := List.mem_toFinset.mp hj
      change j ∈ ord.filter _ at hh
      obtain ⟨hjZ,ht⟩ := (of_decide_eq_true (List.mem_filter.mp hh).2 :
        j ∈ Z ∧ ∀ t ≤ T1, stat j (T.hist p.1 p.2 T1) t < L')
      refine Finset.mem_filter.mpr ⟨hjZ,?_⟩
      change screenStat d γ r j p.1 p.2 T1 < L'
      have hs := ht T1 le_rfl
      change ((((T.hist p.1 p.2 T1).take T1).map _).sum) < L' at hs
      rw [screen_history_eq_stat d γ δ Z r w ord p.1 p.2 j T1 le_rfl] at hs
      exact hs
    have hle := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hnd'] at hle
    change ((survivors (T.hist p.1 p.2 T1)).length : ℝ≥0∞) ≤
      ((Z.filter (fun j => p ∈ G j)).card : ℝ≥0∞)
    exact_mod_cast hle
  have Hcalc := twoPhase_sample_bound_from_single_stream_and_survivors d γ δ Z r w ord hnd
    (sub_pos.mp hη.1) hδ P.law seed (ENNReal.ofReal (2*(L'+η)/η^2))
    (ENNReal.ofReal (H*η^2)) hA hc
  change _ ≤ _ at Hcalc
  refine Hcalc.trans ?_
  have hLpos : 0 < L' := Real.log_pos ((lt_div_iff₀ hδ.1).2 (by linarith [hδ.2]))
  have hDpos : 0 ≤ 2*(L'+η)/η^2 := by have := hη.1; positivity
  have hbudget : (T1 : ℝ) ≤ (8*L'+16*Real.log ρ)*H+1 := by
    apply (Nat.ceil_lt_add_one ?_).le
    have hr := Real.log_nonneg hρ
    positivity
  have hL' : L' = L + Real.log 2 := by
    change Real.log (2/δ) = Real.log (1/δ) + Real.log 2
    rw [Real.log_div (by norm_num : (2 : ℝ) ≠ 0) hδ.1.ne',
      Real.log_div (by norm_num : (1 : ℝ) ≠ 0) hδ.1.ne', Real.log_one]
    ring
  have hL : 2*Real.log 2 ≤ L := by
    change 2*Real.log 2 ≤ Real.log (1/δ)
    have he := Real.log_pow (2 : ℝ) (2 : ℕ)
    norm_num at he
    rw [← he]
    apply Real.log_le_log (by norm_num)
    exact (le_div_iff₀ hδ.1).2 (by linarith [hδ.2])
  have hid : (2*(L'+η)/η^2)*(H*η^2) = 2*(L'+η)*H := by
    have hn : η^2 ≠ 0 := pow_ne_zero _ hη.1.ne'
    calc
      _ = (2*(L'+η))*(η^2)⁻¹*(H*η^2) := by rw [div_eq_mul_inv]
      _ = (2*(L'+η)*H)*((η^2)⁻¹*η^2) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hn, mul_one]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hDpos, hid,
    ← ENNReal.ofReal_add (Nat.cast_nonneg _) (by have := hη.1; positivity)]
  exact ENNReal.ofReal_le_ofReal (by
    have h := screening_cleanup_cost_constants H η L L' (Real.log ρ) hH hη hHη hL hL'
    linarith)

end MetricMinTest.Supplement
end

 
section
open scoped BigOperators

namespace MetricMinTest.Supplement

open Classical in


private theorem RegionalC1_regionWorkload_cost_conditions {ι : Type} [Fintype ι]
    (d : ι → ι → ℝ) (γ r : ℝ) (Z : Finset ι) (hZ : Z.Nonempty) (hη : r < γ)
    (hdiag : ∀ i, d i i = 0) (hnonneg : ∀ i j, 0 ≤ d i j) :
    0 < regionWorkload d γ Z r ∧ 1 ≤ regionWorkload d γ Z r * (γ-r)^2 ∧
      1 ≤ regionRatio d γ Z r := by
  let η := γ-r
  have he : 0 < η := sub_pos.mpr hη
  have hs : 0 < η^2 := by positivity
  let R : Set ℝ := {W : ℝ | ∃ w : ι → ℝ, (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = W ∧
    ∀ z ∈ Z, 1 ≤ ∑ j, w j * (max (η-d z j) 0)^2}
  let H := sInf R
  let v (j : ι) := if j ∈ Z then (η^2)⁻¹ else 0
  have hv (j) : 0 ≤ v j := by unfold v; split <;> positivity
  have hvs : ∑ j, v j = (Z.card : ℝ)*(η^2)⁻¹ := by
    unfold v
    rw [← Finset.sum_filter, Finset.filter_univ_mem, Finset.sum_const, nsmul_eq_mul]
  have hfeas : (Z.card : ℝ)*(η^2)⁻¹ ∈ R := by
    refine ⟨v,hv,hvs,fun z hz => ?_⟩
    have hterm : v z * (max (η-d z z) 0)^2 = 1 := by
      rw [hdiag, sub_zero, max_eq_left he.le]
      dsimp [v]
      rw [if_pos hz]
      exact inv_mul_cancel₀ hs.ne'
    rw [← hterm]
    exact Finset.single_le_sum (f := fun j => v j * (max (η-d z j) 0)^2)
      (fun j _ => mul_nonneg (hv j) (sq_nonneg _)) (Finset.mem_univ z)
  have hlo : ∀ W ∈ R, (η^2)⁻¹ ≤ W := by
    rintro W ⟨w,hw,hwW,hf⟩
    obtain ⟨z,hz⟩ := hZ
    have hsum : (∑ j, w j * (max (η-d z j) 0)^2) ≤ W*η^2 := by
      rw [← hwW, Finset.sum_mul]
      apply Finset.sum_le_sum
      intro j _
      apply mul_le_mul_of_nonneg_left _ (hw j)
      have hh : max (η-d z j) 0 ≤ η := max_le (by linarith [hnonneg z j]) he.le
      exact pow_le_pow_left₀ (le_max_right _ _) hh 2
    simpa only [one_div] using (div_le_iff₀ hs).mpr ((hf z hz).trans hsum)
  have Hmin : (η^2)⁻¹ ≤ H := le_csInf ⟨_,hfeas⟩ hlo
  have Hmax : H ≤ (Z.card : ℝ)*(η^2)⁻¹ := csInf_le ⟨_,hlo⟩ hfeas
  have Hpos : 0 < H := (inv_pos.mpr hs).trans_le Hmin
  change 0 < H ∧ 1 ≤ H*η^2 ∧ 1 ≤ (Z.card : ℝ)*(η^2)⁻¹/H
  refine ⟨Hpos,(div_le_iff₀ hs).mp (by simpa only [one_div] using Hmin), (le_div_iff₀ Hpos).mpr ?_⟩
  simpa only [one_mul] using Hmax

end MetricMinTest.Supplement
end

 
section
open MeasureTheory
open scoped ENNReal BigOperators

namespace MetricMinTest.Supplement



private theorem twoPhase_valid_and_cost_of_single_stage_bounds {ι : Type} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (d : ι → ι → ℝ) (γ δ : ℝ) (Z : Finset ι) (r : ℝ) (w : ι → ℝ) (ord : List ι)
    (hord : ∀ j, j ∈ ord) (hnd : ord.Nodup) (hC : IsRCover d Z r)
    (hδ : δ ∈ Set.Ioc (0 : ℝ) (1/4)) (hη : γ-r ∈ Set.Ioc (0 : ℝ) (1/4))
    (hdiag : ∀ i, d i i = 0) (hnonneg : ∀ i j, 0 ≤ d i j)
    (hw : ∀ i, 0 ≤ w i) (hW : 0 < ∑ i,w i)
    (hf : ∀ z ∈ Z, 1 ≤ ∑ j, w j * (max (γ-r-d z j) 0)^2)
    (hB : ∀ (P : Instance ι), InClass d P → ∀ j ∈ Z, P.mean j < r →
      ((Measure.infinitePi (fun _ : ℕ => drawLaw w)).prod (streamLaw P))
      {p | (Real.log (2 / δ) : EReal) ≤ ⨆ t : ℕ, ((screenStat d γ r j p.1 p.2 t : ℝ) : EReal)}
      ≤ ENNReal.ofReal (Real.exp (-Real.log (2/δ))))
    (hA₀ : ∀ (P : Instance ι), InClass d P → ∀ j ∈ Z, P.mean j < r →
      ∀ N : ℕ, Measure.infinitePi (fun _ : ℕ => P.law j)
      {xs | oneStreamTime (γ-r) r (Real.log (2/δ)) xs ≤ (N : ℕ∞)}
      ≤ ENNReal.ofReal (Real.exp (-Real.log (2/δ))))
    (hA₁ : ∀ (P : Instance ι), IsPositive d γ P → ∀ j ∈ Z, γ ≤ P.mean j →
      ∀ (ε : ℝ) (N : ℕ), 0 < ε →
      max (4*Real.log (2/δ)) (32*Real.log (1/ε)) ≤ (N : ℝ)*(γ-r)^2 →
      Measure.infinitePi (fun _ : ℕ => P.law j)
        {xs | (N : ℕ∞) < oneStreamTime (γ-r) r (Real.log (2/δ)) xs} ≤ ENNReal.ofReal ε) 
    (hAmean : ∀ (P : Instance ι), IsPositive d γ P → ∀ j ∈ Z,
      (∫⁻ xs, (oneStreamTime (γ-r) r (Real.log (2/δ)) xs : ℝ≥0∞)
        ∂(Measure.infinitePi (fun _ : ℕ => P.law j))) ≤
        ENNReal.ofReal (2*(Real.log (2/δ)+(γ-r))/(γ-r)^2))
    (hBmean : ∀ (P : Instance ι), IsPositive d γ P → ∀ j ∈ Z,
      let H := regionWorkload d γ Z r
      let T1 : ℕ := ⌈(8 * Real.log (2/δ) + 16 * Real.log (regionRatio d γ Z r))*H⌉₊
      ((∫⁻ p : (ℕ → ι) × RegionalC1_Tape ι, ENNReal.ofReal (Real.exp (-(screenStat d γ r j p.1 p.2 T1)/2))
          ∂((Measure.infinitePi (fun _ : ℕ => drawLaw w)).prod (streamLaw P))) ≤
        ENNReal.ofReal (Real.exp (-(T1 : ℝ)/(16*H))))) :
    let T := twoPhase d γ δ Z r w ord
    T.IsValid d γ δ ∧
    ∀ P : Instance ι, IsPositive d γ P →
      (∫⁻ p : (ℕ → ι) × RegionalC1_Tape ι, (T.stopTime p.1 p.2 : ℝ≥0∞) ∂(T.μξ.prod (streamLaw P))) ≤
        ENNReal.ofReal (regionWorkload d γ Z r *
          (15*Real.log (1/δ) + 16*Real.log (regionRatio d γ Z r) + 1)) := by
  intro T
  have hγ : r < γ := sub_pos.mp hη.1
  obtain ⟨hH,hHη,hρ⟩ := RegionalC1_regionWorkload_cost_conditions d γ r Z hC.1 hγ hdiag hnonneg
  exact ⟨twoPhase_valid_of_single_stage_bounds d γ δ Z r w ord hord hnd hC hδ hγ hw hW hf hB hA₀ hA₁,
    fun P hp => twoPhase_cost_of_single_stage_bounds d γ δ Z r w ord hord hnd hC.1 hδ hη hH hHη hρ
      P hw hW (hAmean P hp) (hBmean P hp)⟩

end MetricMinTest.Supplement
end

section
open MeasureTheory ProbabilityTheory MetricMinTest MetricMinTest.Supplement
open scoped ENNReal BigOperators

private theorem metric_iid_one_stream_bounds {ι : Type} (P : Instance ι) (j : ι)
    (a η β : ℝ) (ha : 0 ≤ a) (hη : 0 < η) (hβ : 0 < β) :
    let μ := Measure.infinitePi (fun _ : ℕ => P.law j)
    (P.mean j ≤ a → ∀ N : ℕ,
      μ {xs | oneStreamTime η a β xs ≤ (N : ℕ∞)} ≤ ENNReal.ofReal (Real.exp (-β))) ∧
    (a+η ≤ P.mean j → ∀ N : ℕ, ∀ ε : ℝ, 0 < ε →
      max (4*β) (32*Real.log (1/ε)) ≤ (N : ℝ)*η^2 →
      μ {xs | (N : ℕ∞) < oneStreamTime η a β xs} ≤ ENNReal.ofReal ε) ∧
    (a+η ≤ P.mean j →
      (∫⁻ xs, (oneStreamTime η a β xs : ℝ≥0∞) ∂μ) ≤ ENNReal.ofReal (2*(β+η)/η^2)) := by
  intro μ
  let X (t : ℕ) (xs : ℕ → ℝ) := xs t
  have hm (t : ℕ) : Measurable (X t) := measurable_pi_apply t
  have hmap (t : ℕ) : μ.map (X t) = P.law j := Measure.infinitePi_map_eval _ t
  have hind : iIndepFun X μ :=
    iIndepFun_infinitePi (P := fun _ : ℕ => P.law j) (X := fun _ x => x) (fun _ => measurable_id)
  have hX (t : ℕ) : ∀ᵐ xs ∂μ, X t xs ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [ae_iff]
    change μ ((X t) ⁻¹' (Set.Icc (-1 : ℝ) 1)ᶜ) = 0
    rw [← Measure.map_apply (hm t) measurableSet_Icc.compl,hmap]
    exact P.support j
  have hmean (t : ℕ) : ∫ xs, X t xs ∂μ = P.mean j := by
    have hh := integral_map (μ := μ) (hm t).aemeasurable
      (f := fun x : ℝ => x) (measurable_id.aestronglyMeasurable)
    rw [hmap] at hh
    exact hh.symm
  have h := lemma_A_1 μ X hm hind hX (P.mean j) hmean a η β ha hη hβ
  refine ⟨?_,?_,?_⟩
  · intro hn N
    exact h.1 hn N
  · intro hp N ε he hc
    exact h.2.1 hp N ε he hc
  · intro hp
    let tf (xs : ℕ → ℝ) : ℝ≥0∞ := (oneStreamTime η a β xs : ℝ≥0∞)
    let f (n : ℕ) (xs : ℕ → ℝ) : ℝ≥0∞ := min (tf xs) (n : ℝ≥0∞)
    have hfm (n : ℕ) : Measurable (f n) := (oneStreamTime_measurable η a β).min measurable_const
    have hmono : Monotone f := fun _ _ hab _ => min_le_min le_rfl (by exact_mod_cast hab)
    have he (xs) : tf xs = ⨆ n, f n xs := by
      change tf xs = ⨆ n : ℕ, tf xs ⊓ (n : ℝ≥0∞)
      rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
    change (∫⁻ xs, tf xs ∂μ) ≤ _
    simp_rw [he]
    rw [lintegral_iSup hfm hmono]
    apply iSup_le
    intro N
    have heq (xs) : f N xs =
        ((min (oneStreamTime η a β xs) (N : ℕ∞) : ℕ∞) : ℝ≥0∞) := by
      change min (tf xs) (N : ℝ≥0∞) = _
      by_cases hh : oneStreamTime η a β xs ≤ (N : ℕ∞)
      · rw [min_eq_left hh, min_eq_left]
        exact ENat.toENNReal_mono hh
      · have hk := le_of_not_ge hh
        rw [min_eq_right hk, min_eq_right]
        · rfl
        · exact ENat.toENNReal_mono hk
    simp_rw [heq]
    exact h.2.2.1 hp N

theorem local_twoPhase_guarantees {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (d : ι → ι → ℝ) (hd : IsPseudometric d) (γ δ : ℝ)
    (hγ : γ ∈ Set.Ioc (0 : ℝ) (1/4)) (hδ : δ ∈ Set.Ioc (0 : ℝ) (1/4))
    (r : ℝ) (hr0 : 0 ≤ r) (hrγ : r < γ) (Z : Finset ι) (hZ : Z.Nonempty)
    (w : ι → ℝ) (hw0 : ∀ j, 0 ≤ w j) (hwmass : ∑ j,w j = regionWorkload d γ Z r)
    (hwfeas : ∀ z ∈ Z, 1 ≤ ∑ j,w j*(max (γ-r-d z j) 0)^2)
    (ord : List ι) (hnodup : ord.Nodup) (hall : ∀ j, j ∈ ord) :
    let T := twoPhase d γ δ Z r w ord
    IsProbabilityMeasure T.μξ ∧
    MeasurableSet {p : T.Ξ × RegionalC1_Tape ι | T.Accepts p.1 p.2} ∧
    Measurable (fun p : T.Ξ × RegionalC1_Tape ι => ((T.stopTime p.1 p.2 : ℕ∞) : ℝ≥0∞)) ∧
    (∀ ξ ω, T.stopTime ξ ω ≠ ⊤) ∧
    (∀ P : Instance ι, InClass d P → (∃ j ∈ Z, P.mean j < r) →
      (T.μξ.prod (streamLaw P)) {p | T.Accepts p.1 p.2} ≤ ENNReal.ofReal δ) ∧
    (∀ P : Instance ι, IsPositive d γ P →
      ENNReal.ofReal (1-δ) ≤ (T.μξ.prod (streamLaw P)) {p | T.Accepts p.1 p.2}) ∧
    ∀ P : Instance ι, IsPositive d γ P →
      (∫⁻ p, ((T.stopTime p.1 p.2 : ℕ∞) : ℝ≥0∞) ∂(T.μξ.prod (streamLaw P))) ≤
        ENNReal.ofReal (regionWorkload d γ Z r * (15*Real.log (1/δ)+16*Real.log (regionRatio d γ Z r)+1)) := by
  intro T
  have hη : γ-r ∈ Set.Ioc (0 : ℝ) (1/4) := ⟨sub_pos.mpr hrγ,by linarith [hγ.2]⟩
  have hnonneg (i j : ι) : 0 ≤ d i j := by
    have H := hd.2.2 i j i
    rw [hd.1 i,hd.2.1 j i] at H
    linarith
  obtain ⟨j,hj⟩ := hZ
  have hwpos : 0 < ∑ j,w j := workload_allocation_positive w _ hw0 (hwfeas j hj)
  have hβ : 0 < Real.log (2/δ) :=
    Real.log_pos ((lt_div_iff₀ hδ.1).2 (by linarith [hδ.2]))
  have hA (P : Instance ι) (k : ι) :=
    metric_iid_one_stream_bounds P k r (γ-r) (Real.log (2/δ)) hr0 hη.1 hβ
  have hB (P : Instance ι) (hP : InClass d P) (k : ι) (hk : k ∈ Z) :=
    lemma_B_1 d hd γ hγ P hP r ⟨hr0,hrγ⟩ k w hw0 hwpos (hwfeas k hk)
  have hμ (P : Instance ι) (k : ι) (hp : γ ≤ P.mean k) : r+(γ-r) ≤ P.mean k := by linarith
  obtain ⟨Hpos,Hη,Hρ⟩ := RegionalC1_regionWorkload_cost_conditions d γ r Z ⟨j,hj⟩ hrγ hd.1 hnonneg
  letI : IsProbabilityMeasure (drawLaw w) := MetricMinTest.Supplement.drawLaw_probability w hw0 hwpos
  have hprob : IsProbabilityMeasure T.μξ :=
    inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi (fun _ : ℕ => drawLaw w)))
  refine ⟨hprob,RegionalC1_twoPhase_terminal_measurable d γ δ Z r w ord,
    RegionalC1_twoPhase_stopTime_measurable d γ δ Z r w ord,twoPhase_stops_on_every_input d γ δ Z r w ord,
    ?_,?_,?_⟩
  · intro P hP hbad
    obtain ⟨k,hk,hkn⟩ := hbad
    exact twoPhase_null_of_paper_bounds d γ δ Z r w ord k hk (hall k) hnodup P hδ.1
      ((hB P hP k hk).1 hkn _ hβ) ((hA P k).1 hkn.le)
  · intro P hP
    exact twoPhase_positive_of_paper_bound d γ δ Z r w ord hnodup P hP hδ hrγ hw0 hwpos
      (fun k _ hp ε N he hc => (hA P k).2.1 (hμ P k hp) N ε he hc)
  · intro P hp
    have Hmean (k : ι) (hk : k ∈ Z) :
        let H := regionWorkload d γ Z r
        let T1 : ℕ := ⌈(8 * Real.log (2 / δ) + 16 * Real.log (regionRatio d γ Z r))*H⌉₊
        ((∫⁻ p : (ℕ → ι) × RegionalC1_Tape ι, ENNReal.ofReal (Real.exp (-(screenStat d γ r k p.1 p.2 T1)/2))
          ∂((Measure.infinitePi (fun _ : ℕ => drawLaw w)).prod (streamLaw P))) ≤
          ENNReal.ofReal (Real.exp (-(T1 : ℝ)/(16*H)))) := by
      simpa only [hwmass] using (hB P hp.1 k hk).2 hp.2 _
    exact twoPhase_cost_of_single_stage_bounds d γ δ Z r w ord hall hnodup ⟨j,hj⟩ hδ hη Hpos Hη Hρ
      P hw0 hwpos (fun k _ => (hA P k).2.2 (hμ P k (hp.2 k))) Hmean

end

/- RegionalRetry -/
section

open MeasureTheory MetricMinTest
open scoped ENNReal BigOperators

namespace MetricMinTest.Supplement

theorem voteMass_false_le_of_true_ge {ι : Type} [DecidableEq ι] [Fintype ι]
    (P : Instance ι) (T : Tester ι) (hT : TraceReady T) {δ : ℝ} (hd : δ ∈ Set.Icc (0:ℝ) 1)
    (h : ENNReal.ofReal (1-δ) ≤ voteMass P T true) :
    voteMass P T false ≤ ENNReal.ofReal δ := by
  apply ENNReal.le_of_add_le_add_right (a := ENNReal.ofReal (1-δ)) (by simp)
  have K : ENNReal.ofReal δ + ENNReal.ofReal (1-δ) = 1 := by
    rw [← ENNReal.ofReal_add hd.1 (sub_nonneg.mpr hd.2)]
    norm_num
  rw [K,← voteMass_false_add_true P T hT]
  gcongr

theorem voteMass_true_ge_of_false_le {ι : Type} [DecidableEq ι] [Fintype ι]
    (P : Instance ι) (T : Tester ι) (hT : TraceReady T) {δ : ℝ} (hd : δ ∈ Set.Icc (0:ℝ) 1)
    (h : voteMass P T false ≤ ENNReal.ofReal δ) :
    ENNReal.ofReal (1-δ) ≤ voteMass P T true := by
  apply ENNReal.le_of_add_le_add_right (a := ENNReal.ofReal δ) (by simp)
  have K : ENNReal.ofReal (1-δ) + ENNReal.ofReal δ = 1 := by
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hd.2) hd.1]
    norm_num
  rw [K]
  calc
    1 = voteMass P T true + voteMass P T false := by rw [add_comm,voteMass_false_add_true P T hT]
    _ ≤ _ := by gcongr

noncomputable def retryList {ι : Type} (T : ℕ → Tester ι) (i n : ℕ) :=
  (List.range' i n).map T

theorem retryList_ready {ι : Type} [DecidableEq ι]
    (T : ℕ → Tester ι) (hT : ∀ i, TraceReady (T i)) (i n : ℕ) :
    ∀ A ∈ retryList T i n, TraceReady A := by
  intro A h
  obtain ⟨j,_,rfl⟩ := List.mem_map.1 h
  exact hT j

theorem retryList_reject {ι : Type} [DecidableEq ι] [Fintype ι]
    (T : ℕ → Tester ι) (hT : ∀ i, TraceReady (T i)) (i n : ℕ) (P : Instance ι)
    (h : ∀ j, voteMass P (T j) false ≤ ENNReal.ofReal (1/32)) :
    voteMass P (seriesTester false (retryList T i n)) false ≤ ENNReal.ofReal ((1/32)^n) := by
  rw [seriesTester_voteMass _ _ _ _ (retryList_ready T hT i n)]
  induction n generalizing i with
  | zero => norm_num [retryList,seriesMass,seriesValue_nil]
  | succ n ih =>
    have H := retryList_ready T hT i (n+1)
    simp only [retryList,List.range'_succ,List.map_cons,Nat.add_one] at H ⊢
    change seriesMass false (T i :: retryList T (i+1) n) P false false ≤ _
    rw [seriesMass_cons false (T i) (retryList T (i+1) n) P H]
    calc
      _ ≤ ENNReal.ofReal (1/32) * ENNReal.ofReal ((1/32)^n) := by
        gcongr
        · exact h i
        · exact ih (i+1)
      _ = _ := by
        rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1/32),pow_succ,mul_comm]

theorem retryList_bad_accept {ι : Type} [DecidableEq ι] [Fintype ι]
    (T : ℕ → Tester ι) (hT : ∀ i, TraceReady (T i)) (i n : ℕ) (P : Instance ι)
    (h : ∀ j, voteMass P (T j) true ≤ ENNReal.ofReal (regionalRetryError j)) :
    voteMass P (seriesTester false (retryList T i n)) true ≤ ENNReal.ofReal ((1/16)*(1/2)^i) := by
  rw [seriesTester_voteMass _ _ _ _ (retryList_ready T hT i n)]
  induction n generalizing i with
  | zero => simp [retryList,seriesMass,seriesValue_nil]
  | succ n ih =>
    have H := retryList_ready T hT i (n+1)
    simp only [retryList,List.range'_succ,List.map_cons,Nat.add_one] at H ⊢
    change seriesMass false (T i :: retryList T (i+1) n) P false (!false) ≤ _
    rw [seriesMass_exit_cons false (T i) (retryList T (i+1) n) P H]
    calc
      _ ≤ ENNReal.ofReal (regionalRetryError i) + 1 * ENNReal.ofReal ((1/16)*(1/2)^(i+1)) := by
        gcongr
        · exact h i
        · exact voteMass_le_one P (T i) (hT i) false
        · exact ih (i+1)
      _ = _ := by
        rw [one_mul,← ENNReal.ofReal_add (regional_retry_error_mem i).1.le (by positivity)]
        congr 1
        unfold regionalRetryError
        rw [pow_succ]
        ring

theorem retryList_mean {ι : Type} [DecidableEq ι] [Fintype ι]
    (T : ℕ → Tester ι) (hT : ∀ i, TraceReady (T i)) (i n : ℕ) (P : Instance ι)
    (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ j, voteMass P (T j) false ≤ ENNReal.ofReal (1/32))
    (hmean : ∀ j, stageCost P (T j) ≤ ENNReal.ofReal ((54+11*(j:ℝ))*C)) :
    stageCost P (seriesTester false (retryList T i n)) ≤ ENNReal.ofReal ((58+12*(i:ℝ))*C) := by
  rw [seriesTester_cost _ _ _ (retryList_ready T hT i n)]
  induction n generalizing i with
  | zero => simp [retryList,seriesCost,seriesValue_nil]
  | succ n ih =>
    have H := retryList_ready T hT i (n+1)
    simp only [retryList,List.range'_succ,List.map_cons,Nat.add_one] at H ⊢
    change seriesCost false (T i :: retryList T (i+1) n) P false ≤ _
    rw [seriesCost_cons false (T i) (retryList T (i+1) n) P H]
    calc
      _ ≤ ENNReal.ofReal ((54+11*(i:ℝ))*C) +
          ENNReal.ofReal (1/32) * ENNReal.ofReal ((58+12*((i+1:ℕ):ℝ))*C) := by
        gcongr
        · exact hmean i
        · exact h i
        · exact ih (i+1)
      _ ≤ _ := by
        rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1/32),
           ← ENNReal.ofReal_add (by positivity) (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        push_cast
        have hi : 0 ≤ (i:ℝ) := by positivity
        have K : (54+11*(i:ℝ))+(1/32)*(58+12*((i:ℝ)+1)) ≤ 58+12*(i:ℝ) := by linarith
        nlinarith only [mul_le_mul_of_nonneg_right K hC]

theorem local_region_retry_guarantees {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (d : ι → ι → ℝ) (hd : IsPseudometric d) (γ : ℝ) (hγ : γ ∈ Set.Ioc (0:ℝ) (1/4))
    (Z : Finset ι) (hZ : Z.Nonempty) (r : ℝ) (hr0 : 0 ≤ r) (hrγ : r < γ) (n : ℕ) :
    ∃ T : Tester ι, TraceReady T ∧
      (∀ P : Instance ι, IsPositive d γ P → voteMass P T false ≤ ENNReal.ofReal ((1/32)^n)) ∧
      (∀ P : Instance ι, InClass d P → (∃ j ∈ Z, P.mean j < r) → voteMass P T true ≤ ENNReal.ofReal (1/16)) ∧
      (∀ P : Instance ι, IsPositive d γ P → stageCost P T ≤ ENNReal.ofReal (58*regionCost d γ Z r)) := by
  classical
  letI : MeasurableSpace ι := ⊤
  letI : MeasurableSingletonClass ι := ⟨fun _ => trivial⟩
  obtain ⟨w, hw0, hwmass, hwfeas⟩ := regionWorkload_attained d γ r Z hd.1 hrγ
  let ord : List ι := (Finset.univ : Finset ι).toList
  have hn : ord.Nodup := Finset.nodup_toList _
  have hall (j : ι) : j ∈ ord := by simp [ord]
  let T (i : ℕ) := twoPhase d γ (regionalRetryError i) Z r w ord
  have H (i : ℕ) := local_twoPhase_guarantees d hd γ (regionalRetryError i) hγ
    (regional_retry_error_mem i) r hr0 hrγ Z hZ w hw0 hwmass hwfeas ord hn hall
  have hT (i : ℕ) : TraceReady (T i) :=
    ⟨twoPhase_hasBorelTrace d γ (regionalRetryError i) Z r w ord, (H i).2.2.2.1,(H i).1⟩
  have K (P : Instance ι) (hP : IsPositive d γ P) (i : ℕ) :
      voteMass P (T i) false ≤ ENNReal.ofReal (1/32) := by
    have H0 := regional_retry_error_mem i
    have hbound : regionalRetryError i ≤ 1/32 := by
      unfold regionalRetryError
      have N := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) ≤ 1) (n:=i)
      linarith
    refine (voteMass_false_le_of_true_ge P (T i) (hT i) ⟨H0.1.le,by linarith [H0.2]⟩ ?_).trans
      (ENNReal.ofReal_le_ofReal hbound)
    rw [voteMass_iff_accept _ _ (hT i)]
    exact (H i).2.2.2.2.2.1 P hP
  obtain ⟨Hpos,Hη,Hρ⟩ := regionWorkload_cost_conditions d γ r Z hZ hrγ hd.1 (pseudo_nonnegative hd)
  have hc : 0 ≤ regionCost d γ Z r := by
    unfold regionCost
    have hp := Real.log_nonneg Hρ
    positivity
  refine ⟨seriesTester false (retryList T 0 n),
    seriesTester_ready false _ (retryList_ready T hT 0 n),?_,?_,?_⟩
  · intro P hP
    exact retryList_reject T hT 0 n P (K P hP)
  · intro P hP hbad
    have h1 (i : ℕ) : voteMass P (T i) true ≤ ENNReal.ofReal (regionalRetryError i) := by
      rw [voteMass_iff_accept _ _ (hT i)]
      exact (H i).2.2.2.2.1 P hP hbad
    simpa using retryList_bad_accept T hT 0 n P h1
  · intro P hP
    have hM (i : ℕ) : stageCost P (T i) ≤ ENNReal.ofReal ((54+11*(i:ℝ))*regionCost d γ Z r) := by
      refine ((H i).2.2.2.2.2.2 P hP).trans (ENNReal.ofReal_le_ofReal ?_)
      have Q := regional_retry_cost_bound Hpos.le Hρ i
      unfold regionCost
      convert Q using 1
      ring
    simpa using retryList_mean T hT 0 n P _ hc (K P hP) hM

end MetricMinTest.Supplement

end

/- RegionalMixture -/
section

open MeasureTheory MetricMinTest.Supplement
open scoped ENNReal BigOperators

namespace MetricMinTest



noncomputable abbrev mixtureTester {ι K : Type} [Fintype K] [MeasurableSpace K]
    (T : K → Tester ι) (ν : Measure K) : Tester ι where
  Ξ := K × ((k : K) → (T k).Ξ)
  μξ := ν.prod (Measure.pi (fun k => (T k).μξ))
  next := fun x h => (T x.1).next (x.2 x.1) h
  accept := fun x h => (T x.1).accept (x.2 x.1) h

theorem mixture_hist {ι K : Type} [DecidableEq ι] [Fintype K] [MeasurableSpace K]
    (T : K → Tester ι) (ν : Measure K) (x : (mixtureTester T ν).Ξ) (ω : Tape ι) (n : ℕ) :
    (mixtureTester T ν).hist x ω n = (T x.1).hist (x.2 x.1) ω n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Tester.hist,Tester.hist,ih]

theorem mixture_stopTime {ι K : Type} [DecidableEq ι] [Fintype K] [MeasurableSpace K]
    (T : K → Tester ι) (ν : Measure K) (x : (mixtureTester T ν).Ξ) (ω : Tape ι) :
    (mixtureTester T ν).stopTime x ω = (T x.1).stopTime (x.2 x.1) ω := by
  unfold Tester.stopTime
  simp only [mixture_hist]

theorem mixture_roundOutput {ι K : Type} [DecidableEq ι] [Fintype K] [MeasurableSpace K]
    (T : K → Tester ι) (ν : Measure K) (x : (mixtureTester T ν).Ξ) (ω : Tape ι)
    (hf : (T x.1).stopTime (x.2 x.1) ω ≠ ⊤) :
    roundOutput (mixtureTester T ν) x ω = roundOutput (T x.1) (x.2 x.1) ω := by
  have hm : (mixtureTester T ν).stopTime x ω ≠ ⊤ := (mixture_stopTime T ν x ω).trans_ne hf
  have E : firstStopIndex (mixtureTester T ν) x ω = firstStopIndex (T x.1) (x.2 x.1) ω := by
    exact_mod_cast (stopTime_eq_firstStopIndex _ _ _ hm).symm.trans
      ((mixture_stopTime T ν x ω).trans (stopTime_eq_firstStopIndex _ _ _ hf))
  simp only [roundOutput,E,mixture_hist]

theorem mixture_ready {ι K : Type} [DecidableEq ι] [Fintype K] [MeasurableSpace K]
    [MeasurableSingletonClass K] (T : K → Tester ι) (ν : Measure K)
    [IsProbabilityMeasure ν] (hT : ∀ k, TraceReady (T k)) :
    TraceReady (mixtureTester T ν) := by
  haveI (k : K) : IsProbabilityMeasure ((T k).μξ) := (hT k).2.2
  refine ⟨?_,?_,inferInstanceAs (IsProbabilityMeasure (ν.prod (Measure.pi (fun k => (T k).μξ))))⟩
  · intro Ω _ ξ ω hξ hω slots
    have H (k : K) := (hT k).1 Ω (fun x => (ξ x).2 k) ω
      (hξ.snd.eval) hω slots
    constructor
    · intro q
      exact fibre_measurable_bind (fun p => (ξ p).1)
        (fun k p => (T k).next ((ξ p).2 k) (slottedTrace (ω p) slots))
        (fun k => hξ.fst (measurableSet_singleton k)) (fun k q => (H k).1 q) q
    · exact fibre_measurable_bind (fun p => (ξ p).1)
        (fun k p => (T k).accept ((ξ p).2 k) (slottedTrace (ω p) slots))
        (fun k => hξ.fst (measurableSet_singleton k)) (fun k q =>
          by
            cases q
            · have E : {p | (T k).accept ((ξ p).2 k) (slottedTrace (ω p) slots) = false} =
                {p | (T k).accept ((ξ p).2 k) (slottedTrace (ω p) slots) = true}ᶜ := by
                  ext p
                  cases J : (T k).accept ((ξ p).2 k) (slottedTrace (ω p) slots) <;> simp [J]
              rw [E]
              exact (H k).2.compl
            · exact (H k).2) true
  · intro x w
    rw [mixture_stopTime]
    exact (hT x.1).2.1 _ _

theorem mixture_roundOutput_integral {ι K : Type} [DecidableEq ι] [Fintype ι]
    [Fintype K] [MeasurableSpace K] [MeasurableSingletonClass K]
    (T : K → Tester ι) (ν : Measure K) [IsProbabilityMeasure ν]
    (hT : ∀ k, TraceReady (T k)) (P : Instance ι) (G : ℕ × Bool → ℝ≥0∞) :
    let R := mixtureTester T ν
    (∫⁻ p, G (roundOutput R p.1 p.2) ∂(R.μξ.prod (streamLaw P))) =
      ∫⁻ k, ∫⁻ p, G (roundOutput (T k) p.1 p.2) ∂((T k).μξ.prod (streamLaw P)) ∂ν := by
  classical
  intro R
  let Ξ := (k : K) → (T k).Ξ
  let law : Measure Ξ := Measure.pi (fun k => (T k).μξ)
  let μ := streamLaw P
  haveI (k : K) : IsProbabilityMeasure ((T k).μξ) := (hT k).2.2
  haveI : IsProbabilityMeasure law := inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun k => (T k).μξ)))
  let F (p : (K × Ξ) × Tape ι) := G (roundOutput R p.1 p.2)
  have ha := mixture_ready T ν hT
  have hF : Measurable F := (measurable_of_countable G).comp (roundOutput_measurable R ha.1 ha.2.1)
  change (∫⁻ p, F p ∂((ν.prod law).prod μ)) = _
  rw [lintegral_prod _ hF.aemeasurable,lintegral_prod _ hF.lintegral_prod_right'.aemeasurable]
  apply lintegral_congr
  intro k
  let H (z : (T k).Ξ × Tape ι) := G (roundOutput (T k) z.1 z.2)
  have hH : Measurable H := (measurable_of_countable G).comp
    (roundOutput_measurable (T k) (hT k).1 (hT k).2.1)
  have E (u : Ξ) (w : Tape ι) : F ((k,u),w) = H (u k,w) :=
    congrArg G (mixture_roundOutput T ν (k,u) w ((hT k).2.1 _ _))
  simp_rw [E]
  have J := lintegral_map (μ := law) (f := fun z : (T k).Ξ => ∫⁻ w, H (z,w) ∂μ)
    hH.lintegral_prod_right' (measurable_pi_apply k)
  have heval : law.map (Function.eval k) = (T k).μξ :=
    (measurePreserving_eval (fun k => (T k).μξ) k).map_eq
  change (∫⁻ u, ∫⁻ w, H (u k,w) ∂μ ∂law) = _
  exact J.symm.trans (by
    change (∫⁻ z, ∫⁻ w, H (z,w) ∂μ ∂(law.map (Function.eval k))) = _
    rw [heval]
    exact (lintegral_prod H hH.aemeasurable).symm)

theorem mixture_voteMass {ι K : Type} [DecidableEq ι] [Fintype ι]
    [Fintype K] [MeasurableSpace K] [MeasurableSingletonClass K] (T : K → Tester ι) (ν : Measure K)
    [IsProbabilityMeasure ν] (hT : ∀ k, TraceReady (T k)) (P : Instance ι) (b : Bool) :
    voteMass P (mixtureTester T ν) b = ∫⁻ k, voteMass P (T k) b ∂ν := by
  classical
  have H (R : Tester ι) (h : TraceReady R) :
      voteMass P R b = ∫⁻ p, (if (roundOutput R p.1 p.2).2 = b then (1:ℝ≥0∞) else 0)
          ∂(R.μξ.prod (streamLaw P)) := by
    let A : Set (R.Ξ × Tape ι) := {p | (roundOutput R p.1 p.2).2 = b}
    have hA : MeasurableSet A := (roundOutput_measurable R h.1 h.2.1).snd (measurableSet_singleton b)
    have E (p : R.Ξ × Tape ι) : (if (roundOutput R p.1 p.2).2 = b then (1:ℝ≥0∞) else 0) =
        A.indicator (fun _ => 1) p := by simp [A,Set.indicator_apply]
    simp_rw [E]
    rw [lintegral_indicator_const hA,one_mul]
    rfl
  rw [H _ (mixture_ready T ν hT)]
  exact (mixture_roundOutput_integral T ν hT P (fun o => if o.2 = b then 1 else 0)).trans
    (lintegral_congr (fun k => (H (T k) (hT k)).symm))

theorem mixture_stageCost {ι K : Type} [DecidableEq ι] [Fintype ι]
    [Fintype K] [MeasurableSpace K] [MeasurableSingletonClass K] (T : K → Tester ι) (ν : Measure K)
    [IsProbabilityMeasure ν] (hT : ∀ k, TraceReady (T k)) (P : Instance ι) :
    stageCost P (mixtureTester T ν) = ∫⁻ k, stageCost P (T k) ∂ν := by
  have H (R : Tester ι) (h : TraceReady R) :
      stageCost P R = ∫⁻ p, ((roundOutput R p.1 p.2).1 : ℝ≥0∞) ∂(R.μξ.prod (streamLaw P)) := by
    unfold stageCost
    apply lintegral_congr
    intro p
    rw [stopTime_eq_firstStopIndex R p.1 p.2 (h.2.1 _ _),ENat.toENNReal_coe]
    rfl
  rw [H _ (mixture_ready T ν hT)]
  exact (mixture_roundOutput_integral T ν hT P (fun o => (o.1 : ℝ≥0∞))).trans
    (lintegral_congr (fun k => (H (T k) (hT k)).symm))

end MetricMinTest

end

/- RegionalSelectLaw -/
section

open MeasureTheory MetricMinTest
open scoped ENNReal BigOperators

namespace MetricMinTest.Supplement

theorem regionalBit_true (p : ℝ) :
    randBallBitLaw p {true} = ENNReal.ofReal p := by
  simp [randBallBitLaw,Measure.add_apply,Measure.smul_apply,
    Measure.dirac_apply' _ (measurableSet_singleton _)]
  rfl

theorem regionalBit_false (p : ℝ) :
    randBallBitLaw p {false} = ENNReal.ofReal (1-p) := by
  simp [randBallBitLaw,Measure.add_apply,Measure.smul_apply,
    Measure.dirac_apply' _ (measurableSet_singleton _)]
  rfl

noncomputable def regionSelectProb {K : Type} (y : K → ℝ) (k : K) :=
  1-Real.exp (-(3*y k))

theorem regionSelectProb_unit {K : Type} (y : K → ℝ) (hy : ∀ k, 0 ≤ y k) (k : K) :
    regionSelectProb y k ∈ Set.Icc (0:ℝ) 1 := by
  have E := Real.exp_le_one_iff.mpr (show -(3*y k) ≤ 0 by linarith [hy k])
  unfold regionSelectProb
  exact ⟨by linarith, by linarith [Real.exp_pos (-(3*y k))]⟩

noncomputable def regionSelectLaw {K : Type} [Fintype K] [DecidableEq K] (y : K → ℝ) :
    Measure (K → Bool) := Measure.pi (fun k => randBallBitLaw (regionSelectProb y k))

theorem regionSelectLaw_prob {K : Type} [Fintype K] [DecidableEq K] (y : K → ℝ) (hy : ∀ k, 0 ≤ y k) :
    IsProbabilityMeasure (regionSelectLaw y) := by
  letI (k : K) := randBallBitLaw_probability (regionSelectProb_unit y hy k)
  unfold regionSelectLaw
  infer_instance

theorem regionSelectLaw_hit {K : Type} [Fintype K] [DecidableEq K] (y : K → ℝ) (hy : ∀ k, 0 ≤ y k) (k : K) :
    regionSelectLaw y {x | x k = true} = ENNReal.ofReal (regionSelectProb y k) := by
  letI (j : K) := randBallBitLaw_probability (regionSelectProb_unit y hy j)
  change Measure.pi (fun j => randBallBitLaw (regionSelectProb y j))
    ((Function.eval k) ⁻¹' ({true} : Set Bool)) = _
  rw [← Measure.map_apply (measurable_pi_apply k) (measurableSet_singleton true),
    (measurePreserving_eval (fun j => randBallBitLaw (regionSelectProb y j)) k).map_eq]
  exact regionalBit_true _

theorem regionSelectLaw_miss {K : Type} [Fintype K] [DecidableEq K] (y : K → ℝ) (hy : ∀ k, 0 ≤ y k)
    (S : Finset K) (hS : 1 ≤ ∑ k ∈ S, y k) :
    regionSelectLaw y {x | ∀ k ∈ S, x k = false} ≤ ENNReal.ofReal (Real.exp (-3)) := by
  letI (k : K) := randBallBitLaw_probability (regionSelectProb_unit y hy k)
  change Measure.pi (fun k => randBallBitLaw (regionSelectProb y k))
       ((S : Set K).pi (fun _ => ({false} : Set Bool))) ≤ _
  rw [Measure.pi_pi_finset]
  have E (k : K) : randBallBitLaw (regionSelectProb y k) {false} =
      ENNReal.ofReal (Real.exp (-(3*y k))) := by
    rw [regionalBit_false (regionSelectProb y k)]
    unfold regionSelectProb
    ring_nf
  simp_rw [E]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le)]
  exact ENNReal.ofReal_le_ofReal (regional_no_cover_probability S y hS)

noncomputable def maskSelected {K : Type} [Fintype K] [DecidableEq K] (x : K → Bool) : Finset K := by
  classical
  exact Finset.univ.filter (fun k => x k = true)

noncomputable abbrev selectedTesters {ι K : Type} [Fintype K] [DecidableEq K] (T : K → Tester ι) (x : K → Bool) :=
  (maskSelected x).toList.map T

noncomputable abbrev regionalSelectedTester {ι K : Type} [Fintype K] [DecidableEq K] (T : K → Tester ι) (y : K → ℝ) :=
  mixtureTester (fun x => seriesTester true (selectedTesters T x)) (regionSelectLaw y)

theorem selectedReady {ι K : Type} [Fintype K] [DecidableEq K] [DecidableEq ι] (T : K → Tester ι) (x : K → Bool)
    (hT : ∀ k, TraceReady (T k)) :
    ∀ A ∈ selectedTesters T x, TraceReady A := by
  intro A h
  obtain ⟨k,_,rfl⟩ := List.mem_map.1 h
  exact hT k

theorem regionalSelectedTester_ready {ι K : Type} [Fintype K] [DecidableEq K] [Fintype ι] [DecidableEq ι]
    (T : K → Tester ι) (y : K → ℝ) (hy : ∀ k, 0 ≤ y k) (hT : ∀ k, TraceReady (T k)) :
    TraceReady (regionalSelectedTester T y) := by
  letI := regionSelectLaw_prob y hy
  exact mixture_ready _ _ (fun x => seriesTester_ready true _ (selectedReady T x hT))

theorem regionalSelectedTester_reject {ι K : Type} [Fintype K] [DecidableEq K] [Fintype ι] [DecidableEq ι]
    (T : K → Tester ι) (y : K → ℝ) (hy : ∀ k, 0 ≤ y k) (hT : ∀ k, TraceReady (T k))
    (P : Instance ι) (ε : ℝ≥0∞) (he : ∀ k, voteMass P (T k) false ≤ ε) :
    voteMass P (regionalSelectedTester T y) false ≤ (Fintype.card K : ℝ≥0∞)*ε := by
  classical
  letI := regionSelectLaw_prob y hy
  rw [mixture_voteMass _ (regionSelectLaw y) (fun x => seriesTester_ready true _ (selectedReady T x hT)) P false]
  calc
    _ ≤ ∫⁻ _ : K → Bool, (Fintype.card K : ℝ≥0∞)*ε ∂(regionSelectLaw y) := by
      apply lintegral_mono
      intro x
      have H := selectedReady T x hT
      change voteMass P (seriesTester true (selectedTesters T x)) false ≤ (Fintype.card K : ℝ≥0∞)*ε
      rw [seriesTester_voteMass _ _ _ _ H]
      refine (seriesMass_exit_le_sum true _ P H).trans ?_
      change (((maskSelected x).toList.map T).map (fun R => voteMass P R false)).sum ≤ _
      simp only [List.map_map,Function.comp_def,Finset.sum_map_toList]
      refine (Finset.sum_le_sum (fun k _ => he k)).trans ?_
      rw [Finset.sum_const,nsmul_eq_mul]
      gcongr
      exact Finset.card_le_univ _
    _ = _ := by simp

theorem regionalSelectedTester_bad_accept {ι K : Type} [Fintype K] [DecidableEq K] [Fintype ι] [DecidableEq ι]
    (T : K → Tester ι) (y : K → ℝ) (hy : ∀ k, 0 ≤ y k) (hT : ∀ k, TraceReady (T k))
    (P : Instance ι) (S : Finset K) (hS : 1 ≤ ∑ k ∈ S, y k)
    (hbad : ∀ k ∈ S, voteMass P (T k) true ≤ ENNReal.ofReal (1/16)) :
    voteMass P (regionalSelectedTester T y) true ≤ ENNReal.ofReal (Real.exp (-3) + 1/16) := by
  classical
  letI := regionSelectLaw_prob y hy
  rw [mixture_voteMass _ (regionSelectLaw y) (fun x => seriesTester_ready true _ (selectedReady T x hT)) P true]
  let miss : Set (K → Bool) := {x | ∀ k ∈ S, x k = false}
  have hm : MeasurableSet miss := MeasurableSet.of_discrete
  let U := ENNReal.ofReal (1/16)
  have H (x : K → Bool) : voteMass P (seriesTester true (selectedTesters T x)) true ≤
      miss.indicator (fun _ => 1) x + U := by
    have H := selectedReady T x hT
    by_cases hx : x ∈ miss
    · simp only [Set.indicator_of_mem hx]
      exact (voteMass_le_one P _ (seriesTester_ready true _ H) true).trans (le_self_add)
    · have E : ∃ k ∈ S, x k = true := by
        by_contra! h
        apply hx
        intro k hk
        have J := h k hk
        cases Hb : x k <;> simp_all
      obtain ⟨k,hk,hxk⟩ := E
      have G : T k ∈ selectedTesters T x := by
        apply List.mem_map.2
        exact ⟨k,by simp [maskSelected,hxk],rfl⟩
      simp only [Set.indicator_of_notMem hx,zero_add,seriesTester_voteMass _ _ _ _ H]
      exact (seriesMass_le_each true _ P H _ G).trans (hbad k hk)
  refine (lintegral_mono H).trans ?_
  rw [lintegral_add_left (measurable_const.indicator hm),lintegral_indicator_const hm,lintegral_const]
  simp only [measure_univ,mul_one,one_mul]
  rw [ENNReal.ofReal_add (Real.exp_pos _).le (by norm_num : (0:ℝ) ≤ 1/16)]
  exact add_le_add (regionSelectLaw_miss y hy S hS) le_rfl

theorem regionalSelectedTester_mean {ι K : Type} [Fintype K] [DecidableEq K] [Fintype ι] [DecidableEq ι]
    (T : K → Tester ι) (y c : K → ℝ) (hy : ∀ k, 0 ≤ y k) (hc : ∀ k, 0 ≤ c k)
    (hT : ∀ k, TraceReady (T k)) (P : Instance ι)
    (hm : ∀ k, stageCost P (T k) ≤ ENNReal.ofReal (58*c k)) :
    stageCost P (regionalSelectedTester T y) ≤ ENNReal.ofReal (174*∑ k, y k*c k) := by
  classical
  letI := regionSelectLaw_prob y hy
  rw [mixture_stageCost _ (regionSelectLaw y) (fun x => seriesTester_ready true _ (selectedReady T x hT)) P]
  let A (k : K) : Set (K → Bool) := {x | x k = true}
  let f (k : K) := (A k).indicator (fun _ => ENNReal.ofReal (58*c k))
  have hs (k : K) : MeasurableSet (A k) := MeasurableSet.of_discrete
  have hf (k : K) : Measurable (f k) := measurable_const.indicator (hs k)
  have H (x : K → Bool) : stageCost P (seriesTester true (selectedTesters T x)) ≤ ∑ k, f k x := by
    have hr := selectedReady T x hT
    rw [seriesTester_cost _ _ _ hr]
    refine (seriesCost_le_sum true _ P hr).trans ?_
    change (((maskSelected x).toList.map T).map (stageCost P)).sum ≤ _
    simp only [List.map_map,Function.comp_def,Finset.sum_map_toList]
    refine (Finset.sum_le_sum (fun k _ => hm k)).trans_eq ?_
    unfold maskSelected
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [f,A,Set.indicator_apply]
  refine (lintegral_mono H).trans ?_
  rw [lintegral_finsetSum _ (fun k _ => hf k)]
  have I (k : K) : (∫⁻ x, f k x ∂(regionSelectLaw y)) =
      ENNReal.ofReal (58*(regionSelectProb y k*c k)) := by
    rw [show (∫⁻ x, f k x ∂(regionSelectLaw y)) =
      ENNReal.ofReal (58*c k) * regionSelectLaw y (A k) from lintegral_indicator_const (hs k) _]
    rw [regionSelectLaw_hit y hy k,← ENNReal.ofReal_mul (by positivity [hc k])]
    congr 1
    ring
  simp_rw [I]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => by positivity [(regionSelectProb_unit y hy k).1,hc k]),
    ← Finset.mul_sum]
  apply ENNReal.ofReal_le_ofReal
  have H' := regional_sample_price Finset.univ y c (fun k _ => hc k)
  have W := mul_le_mul_of_nonneg_left H' (by norm_num : (0:ℝ) ≤ 58)
  change 58*(∑ k,regionSelectProb y k*c k) ≤ 174*∑ k,y k*c k
  change 58*(∑ k,regionSelectProb y k*c k) ≤ 58*(3*(∑ k,y k*c k)) at W
  simpa only [← mul_assoc,show (58:ℝ)*3=174 by norm_num] using W

end MetricMinTest.Supplement

end

/- RegionalAmplify -/
section

open MeasureTheory MetricMinTest
open scoped ENNReal BigOperators

namespace MetricMinTest.Supplement

theorem voteMass_iff_reject {ι : Type} [DecidableEq ι] (P : Instance ι)
    (T : Tester ι) (hT : TraceReady T) :
    voteMass P T false = (T.μξ.prod (streamLaw P)) {p | ¬ T.Accepts p.1 p.2} := by
  unfold voteMass
  congr 1
  ext p
  have E := roundOutput_vote_iff_accepts T p.1 p.2 (hT.2.1 _ _)
  change (roundOutput T p.1 p.2).2 = false ↔ ¬ T.Accepts p.1 p.2
  rw [← E]
  cases H : (roundOutput T p.1 p.2).2 <;> simp [H]

theorem traceReady_valid {ι : Type} [Fintype ι] [DecidableEq ι]
    (T : Tester ι) (hT : TraceReady T) (d : ι → ι → ℝ) (γ ε : ℝ)
    (he : ε ∈ Set.Icc (0:ℝ) 1)
    (hbad : ∀ P : Instance ι, InClass d P → IsViolating P → voteMass P T true ≤ ENNReal.ofReal ε)
    (hgood : ∀ P : Instance ι, IsPositive d γ P → voteMass P T false ≤ ENNReal.ofReal ε) :
    T.IsValid d γ ε := by
  refine ⟨hT.2.2,Tester.acceptMeasurable_of_borelTrace T hT.1,
     Tester.stopMeasurable_of_borelTrace T hT.1,fun P hp => ⟨?_,?_,?_⟩⟩
  · have E : {p : T.Ξ × Tape ι | T.stopTime p.1 p.2 = ⊤} = ∅ := by
      ext p
      simp [hT.2.1 _ _]
    rw [E,measure_empty]
  · intro hn
    rw [← voteMass_iff_accept P T hT]
    exact hbad P hp hn
  · intro H
    rw [← voteMass_iff_accept P T hT]
    exact voteMass_true_ge_of_false_le P T hT he (hgood P H)

theorem regional_cap_valid {ι : Type} [Fintype ι] [DecidableEq ι]
    (T : Tester ι) (hT : TraceReady T) (d : ι → ι → ℝ) (γ C : ℝ) (hC : 1 ≤ C)
    (hbad : ∀ P : Instance ι, InClass d P → IsViolating P →
      voteMass P T true ≤ ENNReal.ofReal (Real.exp (-3)+1/16))
    (hgood : ∀ P : Instance ι, IsPositive d γ P → voteMass P T false ≤ ENNReal.ofReal (1/128))
    (hmean : ∀ P : Instance ι, IsPositive d γ P → stageCost P T ≤ ENNReal.ofReal (174*C)) :
    let N := ⌈1300*C⌉₊
    let V := T.rejectAtCap N
    TraceReady V ∧ V.IsValid d γ (3/20) ∧ (∀ s ω, V.stopTime s ω ≤ (N:ℕ∞)) ∧
      ∀ P : Instance ι, IsPositive d γ P → stageCost P V ≤ ENNReal.ofReal (174*C) := by
  intro N V
  have hC0 := zero_lt_one.trans_le hC
  have hN : 1300*C ≤ (N : ℝ) := Nat.le_ceil _
  have hNp : 0 < N := by
    exact_mod_cast (show (0:ℝ) < (N:ℝ) from (by positivity : 0 < 1300*C).trans_le hN)
  have hcap (s : V.Ξ) (ω : Tape ι) : V.stopTime s ω ≤ (N:ℕ∞) :=
    rejectAtCap_stopTime_le T N s ω
  have hV : TraceReady V := ⟨rejectAtCap_hasBorelTrace T hT.1 N,
    fun s ω => ((hcap s ω).trans_lt (ENat.natCast_lt_top N)).ne,hT.2.2⟩
  have E := regional_base_errors hC0
  refine ⟨hV,traceReady_valid V hV d γ _ (by norm_num) ?_ ?_,hcap,?_⟩
  · intro P hp hn
    rw [voteMass_iff_accept P V hV]
    have hb := hbad P hp hn
    rw [voteMass_iff_accept P T hT] at hb
    refine (measure_mono (fun p h => ((rejectAtCap_accepts_iff T N p.1 p.2).1 h).1)).trans ?_
    exact hb.trans (ENNReal.ofReal_le_ofReal E.1)
  · intro P hp
    rw [voteMass_iff_reject P V hV]
    let μ := T.μξ.prod (streamLaw P)
    let A : Set (T.Ξ × Tape ι) := {p | ¬ T.Accepts p.1 p.2}
    let S : Set (T.Ξ × Tape ι) := {p | (N : ℕ∞) < T.stopTime p.1 p.2}
    have H : {p : T.Ξ × Tape ι | ¬ V.Accepts p.1 p.2} ⊆ A ∪ S := by
      intro p hp'
      have e := rejectAtCap_accepts_iff T N p.1 p.2
      exact (not_and_or.mp (mt e.mpr hp')).imp id (fun h => lt_of_not_ge h)
    have hA : μ A ≤ ENNReal.ofReal (1/128) := by
      rw [← voteMass_iff_reject P T hT]
      exact hgood P hp
    have hS : μ S ≤ ENNReal.ofReal (174*C/(1300*C)) := by
      let f (p : T.Ξ × Tape ι) : ℝ≥0∞ := (T.stopTime p.1 p.2 : ℝ≥0∞)
      have hf : Measurable f := Tester.stopMeasurable_of_borelTrace T hT.1
      have hn0 : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast hNp.ne'
      have hntop : (N : ℝ≥0∞) ≠ ⊤ := by simp
      have hsub : S ⊆ {p | (N : ℝ≥0∞) ≤ f p} := fun p h =>
        ENat.toENNReal_mono (show (N : ℕ∞) ≤ T.stopTime p.1 p.2 from h.le)
      refine ((measure_mono hsub).trans
        (meas_ge_le_lintegral_div (μ := μ) hf.aemeasurable hn0 hntop)).trans ?_
      apply (ENNReal.div_le_iff hn0 hntop).mpr
      refine (hmean P hp).trans ?_
      rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity : 0 ≤ 174*C/(1300*C))]
      apply ENNReal.ofReal_le_ofReal
      have J := mul_le_mul_of_nonneg_left hN (by positivity : 0 ≤ 174*C/(1300*C))
      rwa [div_mul_cancel₀ _ (by positivity : 1300*C ≠ 0)] at J
    change μ {p : T.Ξ × Tape ι | ¬ V.Accepts p.1 p.2} ≤ _
    refine ((measure_mono H).trans (measure_union_le _ _)).trans ((add_le_add hA hS).trans ?_)
    rw [← ENNReal.ofReal_add (by norm_num : (0:ℝ) ≤ 1/128) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith [E.2])
  · intro P hp
    refine (lintegral_mono ?_).trans (hmean P hp)
    intro p
    have H := rejectAtCap_stopTime_eq_min T N p.1 p.2
    exact ENat.toENNReal_mono (H.trans_le (min_le_left _ _))

theorem regional_amplified_bounds {ι : Type} [Fintype ι] [DecidableEq ι]
    (T : Tester ι) (hT : TraceReady T) (d : ι → ι → ℝ) (γ δ C : ℝ) (hC : 1 ≤ C)
    (hδ : δ ∈ Set.Ioc (0:ℝ) (1/4))
    (hbad : ∀ P : Instance ι, InClass d P → IsViolating P →
      voteMass P T true ≤ ENNReal.ofReal (Real.exp (-3)+1/16))
    (hgood : ∀ P : Instance ι, IsPositive d γ P → voteMass P T false ≤ ENNReal.ofReal (1/128))
    (hmean : ∀ P : Instance ι, IsPositive d γ P → stageCost P T ≤ ENNReal.ofReal (174*C)) :
    Cstar d γ δ ≤ ENNReal.ofReal (1100*C*Real.log (1/δ)) ∧
    Bstar d γ δ ≤ ENNReal.ofReal (8500*C*Real.log (1/δ)) ∧
    (∃ R : Tester ι, R.IsValid d γ δ ∧ ∀ ξ ω, (R.stopTime ξ ω : ℝ≥0∞) ≤
        ENNReal.ofReal (8500*C*Real.log (1/δ))) := by
  let L := Real.log (1/δ)
  let N := ⌈1300*C⌉₊
  let M := ⌈3*L⌉₊
  let V := T.rejectAtCap N
  let R := V.repeatUnpadded M
  obtain ⟨hV,hvalid,hcap,hVmean⟩ := regional_cap_valid T hT d γ C hC hbad hgood hmean
  have H := d3_probability_rounding δ hδ
  have hM : (5/7:ℝ)^M ≤ δ := H.2.1
  have hL : (4/3:ℝ) ≤ L := H.2.2
  have ht := regional_cap_totals hC hL
  have hpow : (ENNReal.ofReal (5/7))^M ≤ ENNReal.ofReal δ := by
    rw [← ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 5/7)]
    exact ENNReal.ofReal_le_ofReal hM
  have hR : R.IsValid d γ δ :=
    repeatUnpadded_valid_of_tilt V hV.1 hV.2.1 d γ (3/20) δ (12/5) (5/7) M
      (by norm_num) (by norm_num) hδ.1.le (by norm_num) d3_tilt_capped hpow hvalid
  have hrmean := d3_mean_of_repetition V hV.1 hV.2.1 hV.2.2 d γ (174*C) (1100*C*L) M
    hVmean ht.2
  have hrstop (ξ : R.Ξ) (ω : Tape ι) : R.stopTime ξ ω ≤ ((M*N : ℕ) : ℕ∞) := by
    rw [(repeatUnpadded_physical V hV.2.1 M ξ ω).2.1]
    exact_mod_cast abstractRounds_len_bound V N hV.2.1 hcap M ξ ω
  have hcast : ((M*N : ℕ) : ℝ≥0∞) ≤ ENNReal.ofReal (8500*C*L) := by
    rw [← ENNReal.ofReal_natCast,Nat.cast_mul,mul_comm]
    exact ENNReal.ofReal_le_ofReal ht.1
  refine ⟨?_,?_,⟨R,hR,?_⟩⟩
  · unfold Cstar
    exact (iInf_le_of_le R (iInf_le _ hR)).trans hrmean
  · unfold Bstar
    exact (iInf_le_of_le (M*N) (iInf_le _ ⟨R,hR,hrstop⟩)).trans hcast
  · intro ξ ω
    exact (ENat.toENNReal_mono (hrstop ξ ω)).trans (by simpa only [ENat.toENNReal_coe] using hcast)

end MetricMinTest.Supplement

end

/- MixedBounds -/
section
open Set
open scoped BigOperators
namespace MetricMinTest.Supplement
abbrev RegionIndex (ι : Type) := Finset ι × (ι × ι)
def regionalEligible {ι : Type} (d : ι → ι → ℝ) (γ : ℝ) (q : RegionIndex ι) : Prop :=
  q.1.Nonempty ∧ d q.2.1 q.2.2 < γ
def regionalCovers {ι : Type} (d : ι → ι → ℝ) (γ : ℝ) (i : ι) (q : RegionIndex ι) : Prop :=
  q.1.Nonempty ∧ d q.2.1 q.2.2 < γ ∧ ∃ z ∈ q.1, d i z ≤ d q.2.1 q.2.2

theorem regionalCost_bddBelow {ι : Type} [Fintype ι] [DecidableEq ι]
    (d : ι → ι → ℝ) (hd : IsPseudometric d) (γ : ℝ) :
    BddBelow {C : ℝ | ∃ y, IsRegionalCover d γ y ∧ regionalCoverCost d γ y = C} := by
  classical
  refine ⟨0,?_⟩
  rintro C ⟨y,hy,rfl⟩
  apply Finset.sum_nonneg
  intro q hq
  have H := (Finset.mem_filter.1 hq).2
  obtain ⟨hpos,hcost⟩ := regionCost_ge_workload d hd γ q.1 H.1 H.2
  exact mul_nonneg (hy.1 q) (hpos.le.trans hcost)

theorem mixed_le_cost {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → ι → ℝ)
    (hd : IsPseudometric d) (γ : ℝ) (y : RegionIndex ι → ℝ) (hy : IsRegionalCover d γ y) :
    mixedWorkload d γ ≤ regionalCoverCost d γ y :=
  csInf_le (regionalCost_bddBelow d hd γ) ⟨y,hy,rfl⟩

theorem snap_cover_radius {ι : Type} [Fintype ι] [Nonempty ι]
    (d : ι → ι → ℝ) {Z : Finset ι} {r : ℝ} (h : IsRCover d Z r) :
    ∃ i j, d i j ≤ r ∧ IsRCover d Z (d i j) := by
  classical
  choose z hz hc using h.2
  let l : Finset ι := Finset.univ
  have hl : l.Nonempty := Finset.univ_nonempty
  let a (i : ι) := d i (z i)
  obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_sup' hl a
  refine ⟨i,z i,hc i, h.1, fun k => ⟨z k,hz k, ?_⟩⟩
  change a k ≤ a i
  rw [← he]
  exact Finset.le_sup' _ (Finset.mem_univ _)

theorem use_one_region {ι : Type} [Fintype ι] [DecidableEq ι]
    (d : ι → ι → ℝ) (γ : ℝ) (Z : Finset ι) (i j : ι)
    (hr : d i j < γ) (h : IsRCover d Z (d i j)) :
    ∃ y, IsRegionalCover d γ y ∧ regionalCoverCost d γ y = regionCost d γ Z (d i j) := by
  classical
  let q : RegionIndex ι := (Z,i,j)
  let y (p : RegionIndex ι) : ℝ := if p=q then 1 else 0
  refine ⟨y,⟨fun p => by simp [y]; split <;> norm_num,?_⟩,?_⟩
  · intro k
    rw [Finset.sum_eq_single q]
    · simp [y]
    · intro p _ hp
      simp [y,hp]
    · intro hn
      simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hn
      exact (hn ⟨h.1,hr,h.2 k⟩).elim
  · unfold regionalCoverCost
    rw [Finset.sum_eq_single q]
    · simp [y,q]
    · intro p _ hp; simp [y,hp]
    · intro hn
      simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hn
      exact (hn ⟨h.1,hr⟩).elim

theorem mixed_le_single_cover {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (d : ι → ι → ℝ) (hd : IsPseudometric d) {γ : ℝ} (hγ : 0 < γ) :
    mixedWorkload d γ ≤ singleCoverInf d γ 1 := by
  classical
  unfold singleCoverInf
  apply le_csInf
  · let Z : Finset ι := Finset.univ
    have HZ : IsRCover d Z 0 := ⟨Finset.univ_nonempty,fun i => ⟨i,Finset.mem_univ _, by rw [hd.1]⟩⟩
    exact ⟨regionCost d γ Z 0,Z,0,le_rfl,hγ,HZ,rfl⟩
  · rintro C ⟨Z,r,hr,hγr,hrcov,rfl⟩
    obtain ⟨i,j,hij,H⟩ := snap_cover_radius d hrcov
    obtain ⟨y,hy,he⟩ := use_one_region d γ Z i j (hij.trans_lt hγr) H
    exact ((mixed_le_cost d hd γ y hy).trans_eq he).trans
      (regionCost_radius_mono d hd γ Z H.1 hij hγr)

theorem ball_cover_regional {ι : Type} [Fintype ι] [DecidableEq ι]
    (d : ι → ι → ℝ) (hd : IsPseudometric d) (γ : ℝ)
    (y : ι × ι → ℝ) (hy : IsBallCover d γ y) :
    ∃ Y, IsRegionalCover d γ Y ∧ regionalCoverCost d γ Y = ballCoverCost d γ y := by
  classical
  let Y (q : RegionIndex ι) := if q.1 = {q.2.1} then y q.2 else 0
  refine ⟨Y,⟨?_,?_⟩,?_⟩
  · intro q; unfold Y; split <;> first | exact hy.1 _ | exact le_rfl
  · intro i
    rw [Finset.sum_filter,Fintype.sum_prod_type,Finset.sum_comm]
    have E (p : ι × ι) :
        (∑ Z : Finset ι, if Z.Nonempty ∧ d p.1 p.2 < γ ∧ ∃ z ∈ Z, d i z ≤ d p.1 p.2
          then Y (Z,p) else 0) = if d p.1 p.2 < γ ∧ d i p.1 ≤ d p.1 p.2 then y p else 0 := by
      rw [Finset.sum_eq_single ({p.1} : Finset ι)]
      · simp [Y]
      · intro Z _ h; simp [Y,h]
      · simp
    rw [show (∑ p : ι × ι, ∑ Z : Finset ι, if Z.Nonempty ∧ d p.1 p.2 < γ ∧ ∃ z ∈ Z, d i z ≤ d p.1 p.2
          then Y (Z,p) else 0) = ∑ p, if d p.1 p.2 < γ ∧ d i p.1 ≤ d p.1 p.2 then y p else 0
      by exact Finset.sum_congr rfl fun p _ => E p,← Finset.sum_filter]
    exact hy.2 i
  · unfold regionalCoverCost ballCoverCost
    rw [Finset.sum_filter,Finset.sum_filter,Fintype.sum_prod_type,Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p _
    rw [Finset.sum_eq_single ({p.1} : Finset ι)]
    · by_cases hp : d p.1 p.2 < γ
      · simp [Y,hp,singleton_region_cost d hd γ p.1 hp]
      · simp [Y,hp]
    · intro Z _ h; simp [Y,h]
    · simp

theorem mixed_le_ball_cost {ι : Type} [Fintype ι] [DecidableEq ι]
    (d : ι → ι → ℝ) (hd : IsPseudometric d) {γ : ℝ} (hγ : 0 < γ) :
    mixedWorkload d γ ≤ certWorkload d γ := by
  obtain ⟨y,hy,hC⟩ := cover_attains d hd hγ
  obtain ⟨Y,hY,he⟩ := ball_cover_regional d hd γ y hy
  exact ((mixed_le_cost d hd γ Y hY).trans_eq he).trans_eq hC

end MetricMinTest.Supplement

end

/- MixedLower -/
section
open Set
open scoped BigOperators
namespace MetricMinTest.Supplement
theorem regional_cover_to_information {ι : Type} [Fintype ι] [DecidableEq ι]
    (d : ι → ι → ℝ) (hd : IsPseudometric d) (γ : ℝ)
    (y : RegionIndex ι → ℝ) (hy : IsRegionalCover d γ y) :
    ∃ w : ι → ℝ, (∀ j, 0 ≤ w j) ∧ (∀ i, 1 ≤ ∑ j,w j*(max (γ-d i j) 0)^2) ∧
      ∑ j,w j ≤ regionalCoverCost d γ y := by
  classical
  have K (q : RegionIndex ι) :
      ∃ v : ι → ℝ, (∀ j, 0 ≤ v j) ∧
      ∑ j,v j ≤ (if regionalEligible d γ q then regionCost d γ q.1 (d q.2.1 q.2.2) else 0) ∧
      ∀ i, regionalCovers d γ i q → 1 ≤ ∑ j,v j*(max (γ-d i j) 0)^2 := by
    by_cases hq : regionalEligible d γ q
    · obtain ⟨v,h0,hv,hrows⟩ := regionWorkload_attained d γ (d q.2.1 q.2.2) q.1 hd.1 hq.2
      have K' := regionCost_ge_workload d hd γ q.1 hq.1 hq.2
      refine ⟨v,h0,by rw [if_pos hq,hv]; exact K'.2,?_⟩
      intro i hi
      obtain ⟨_,_,z,hz,hiz⟩ := hi
      refine (hrows z hz).trans (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (h0 j))
      refine pow_le_pow_left₀ (le_max_right _ _) (max_le_max ?_ le_rfl) _
      have H := hd.2.2 i z j
      linarith
    · refine ⟨fun _ => 0,fun _ => le_rfl,by simp [hq],?_⟩
      intro i hi
      exact False.elim (hq ⟨hi.1,hi.2.1⟩)
  choose v hv hcost hcover using K
  let w (j : ι) : ℝ := ∑ q : RegionIndex ι, y q * v q j
  refine ⟨w,fun j => Finset.sum_nonneg fun q _ => mul_nonneg (hy.1 q) (hv q j),?_,?_⟩
  · intro i
    have H := hy.2 i
    rw [Finset.sum_filter] at H
    refine H.trans ?_
    simp only [w,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro q _
    rw [show (∑ j, y q * v q j * (max (γ-d i j) 0)^2) =
       y q*(∑ j,v q j*(max (γ-d i j) 0)^2) by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring]
    by_cases hq : q.1.Nonempty ∧ d q.2.1 q.2.2 < γ ∧ ∃ z ∈ q.1, d i z ≤ d q.2.1 q.2.2
    · rw [if_pos hq]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hcover q i hq) (hy.1 q)
    · rw [if_neg hq]
      exact mul_nonneg (hy.1 q) (Finset.sum_nonneg fun j _ => mul_nonneg (hv q j) (sq_nonneg _))
  · unfold w regionalCoverCost
    rw [Finset.sum_comm,Finset.sum_filter]
    refine Finset.sum_le_sum fun q _ => ?_
    rw [← Finset.mul_sum]
    have H := mul_le_mul_of_nonneg_left (hcost q) (hy.1 q)
    by_cases hq : q.1.Nonempty ∧ d q.2.1 q.2.2 < γ
    · simpa [regionalEligible,hq] using H
    · simpa [regionalEligible,hq] using H

theorem information_le_mixed {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (d : ι → ι → ℝ) (hd : IsPseudometric d) {γ : ℝ} (hγ : 0 < γ) :
    infoWorkload d γ ≤ mixedWorkload d γ := by
  classical
  unfold mixedWorkload
  apply le_csInf
  · let i : ι := Classical.arbitrary ι
    have H : IsRCover d Finset.univ (d i i) := ⟨Finset.univ_nonempty,
      fun k => ⟨k,Finset.mem_univ _,by rw [hd.1 k,hd.1 i]⟩⟩
    obtain ⟨y,hy,_⟩ := use_one_region d γ Finset.univ i i (by rwa [hd.1]) H
    exact ⟨regionalCoverCost d γ y,y,hy,rfl⟩
  · rintro C ⟨y,hy,rfl⟩
    obtain ⟨w,hw,hrows,hm⟩ := regional_cover_to_information d hd γ y hy
    refine (csInf_le (show BddBelow {W : ℝ | ∃ w : ι → ℝ, (∀ j, 0 ≤ w j) ∧
      (∑ j,w j)=W ∧ ∀ i, 1 ≤ ∑ j,w j*(max (γ-d i j) 0)^2} from ⟨0,?_⟩)
      ⟨w,hw,rfl,hrows⟩).trans hm
    rintro W ⟨u,hu,rfl,_⟩
    exact Finset.sum_nonneg fun j _ => hu j

end MetricMinTest.Supplement

end

/- MixedAttained -/
section
open Set
open scoped BigOperators
namespace MetricMinTest.Supplement
noncomputable def regionalUnit {ι : Type} [Fintype ι]
    (d : ι → ι → ℝ) (γ : ℝ) (q : RegionIndex ι) : ℝ :=
  regionCost d γ q.1 (d q.2.1 q.2.2)

theorem regional_unit_pos {ι : Type} [Fintype ι]
    (d : ι → ι → ℝ) (hd : IsPseudometric d) (γ : ℝ) (q : RegionIndex ι)
    (hq : regionalEligible d γ q) : 0 < regionalUnit d γ q := by
  obtain ⟨hp,hl⟩ := regionCost_ge_workload d hd γ q.1 hq.1 hq.2
  exact hp.trans_le hl

theorem regional_cover_exists {ι : Type} [Fintype ι] [DecidableEq ι]
    (d : ι → ι → ℝ) (hd : IsPseudometric d) {γ : ℝ} (hγ : 0 < γ) :
    ∃ y : RegionIndex ι → ℝ, IsRegionalCover d γ y := by
  classical
  by_cases h : Nonempty ι
  · let i : ι := Classical.choice h
    have H : IsRCover d Finset.univ (d i i) := ⟨Finset.univ_nonempty,
      fun k => ⟨k,Finset.mem_univ _,by rw [hd.1 k,hd.1 i]⟩⟩
    obtain ⟨y,hy,_⟩ := use_one_region d γ Finset.univ i i (by rwa [hd.1]) H
    exact ⟨y,hy⟩
  · letI : IsEmpty ι := not_nonempty_iff.mp h
    exact ⟨fun _ => 0,fun _ => le_rfl,fun i => isEmptyElim i⟩

theorem mixed_attains {ι : Type} [Fintype ι] [DecidableEq ι]
    (d : ι → ι → ℝ) (hd : IsPseudometric d) {γ : ℝ} (hγ : 0 < γ) :
    ∃ y : RegionIndex ι → ℝ, IsRegionalCover d γ y ∧
      regionalCoverCost d γ y = mixedWorkload d γ := by
  classical
  let c := regionalUnit d γ
  let w (y : RegionIndex ι → ℝ) (q : RegionIndex ι) :=
    if q.1.Nonempty ∧ d q.2.1 q.2.2 < γ then y q*c q else 0
  let v (z : RegionIndex ι → ℝ) (q : RegionIndex ι) :=
    if q.1.Nonempty ∧ d q.2.1 q.2.2 < γ then z q*(c q)⁻¹ else 0
  let A (i : ι) (q : RegionIndex ι) :=
    if q.1.Nonempty ∧ d q.2.1 q.2.2 < γ ∧ ∃ x ∈ q.1,d i x ≤ d q.2.1 q.2.2 then (c q)⁻¹ else 0
  have E1 (y : RegionIndex ι → ℝ) (i : ι) : (∑ q,w y q*A i q) =
      ∑ q ∈ Finset.univ.filter (fun q : RegionIndex ι =>
        q.1.Nonempty ∧ d q.2.1 q.2.2 < γ ∧ ∃ x ∈ q.1,d i x ≤ d q.2.1 q.2.2), y q := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hq : q.1.Nonempty ∧ d q.2.1 q.2.2 < γ ∧ ∃ x ∈ q.1,d i x ≤ d q.2.1 q.2.2
    · have hp : c q ≠ 0 := (regional_unit_pos d hd γ q ⟨hq.1,hq.2.1⟩).ne'
      simp only [A,w,hq.1,hq.2.1,hq.2.2,true_and,if_true,mul_assoc,mul_inv_cancel₀ hp,mul_one]
    · simp [A,hq]
  have E2 (z : RegionIndex ι → ℝ) (i : ι) : (∑ q,z q*A i q) =
      ∑ q ∈ Finset.univ.filter (fun q : RegionIndex ι =>
        q.1.Nonempty ∧ d q.2.1 q.2.2 < γ ∧ ∃ x ∈ q.1,d i x ≤ d q.2.1 q.2.2), v z q := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hq : q.1.Nonempty ∧ d q.2.1 q.2.2 < γ ∧ ∃ x ∈ q.1,d i x ≤ d q.2.1 q.2.2
    · simp [A,v,hq.1,hq.2.1,hq.2.2]
    · simp [A,hq]
  have w_nonneg (y : RegionIndex ι → ℝ) (hy : ∀ q, 0 ≤ y q) (q : RegionIndex ι) :
      0 ≤ w y q := by
    unfold w
    split
    next H => exact mul_nonneg (hy q) (regional_unit_pos d hd γ q H).le
    · exact le_rfl
  have v_nonneg (z : RegionIndex ι → ℝ) (hz : ∀ q, 0 ≤ z q) (q : RegionIndex ι) :
      0 ≤ v z q := by
    unfold v
    split
    next H => exact mul_nonneg (hz q) (inv_nonneg.mpr (regional_unit_pos d hd γ q H).le)
    · exact le_rfl
  have vw_cost (z : RegionIndex ι → ℝ) (hz : ∀ q, 0 ≤ z q) :
      regionalCoverCost d γ (v z) ≤ ∑ q,z q := by
    unfold regionalCoverCost
    rw [Finset.sum_filter]
    apply Finset.sum_le_sum
    intro q _
    by_cases H : q.1.Nonempty ∧ d q.2.1 q.2.2 < γ
    · have hp : c q ≠ 0 := (regional_unit_pos d hd γ q H).ne'
      change (if _ then v z q*c q else 0) ≤ _
      simp [v,H,mul_assoc,hp]
    · simpa [H] using hz q
  obtain ⟨y,hy⟩ := regional_cover_exists d hd hγ
  have hfeas (i : ι) : 1 ≤ ∑ q,w y q*A i q := (E1 y i).symm ▸ hy.2 i
  obtain ⟨z,hz,hfeas,hopt⟩ := compact_cover_minimum_rows A (w y) (w_nonneg y hy.1) hfeas
  have hvc : IsRegionalCover d γ (v z) := ⟨v_nonneg z hz,fun i => (E2 z i) ▸ hfeas i⟩
  have hLB : ∑ q,z q ≤ mixedWorkload d γ := by
    unfold mixedWorkload
    refine le_csInf ⟨regionalCoverCost d γ y,y,hy,rfl⟩ ?_
    rintro C ⟨u,hu,rfl⟩
    rw [show regionalCoverCost d γ u = ∑ q,w u q from Finset.sum_filter _ _]
    rw [hopt]
    refine csInf_le ⟨0,?_⟩ ⟨w u,w_nonneg u hu.1,rfl,fun i => (E1 u i).symm ▸ hu.2 i⟩
    rintro x ⟨a,ha,rfl,_⟩
    exact Finset.sum_nonneg fun q _ => ha q
  exact ⟨v z,hvc,le_antisymm ((vw_cost z hz).trans hLB) (mixed_le_cost d hd γ _ hvc)⟩
end MetricMinTest.Supplement

end

/- RegionalTarget -/
section

open MeasureTheory MetricMinTest
open scoped ENNReal BigOperators

namespace MetricMinTest.Supplement

theorem regional_base_of_cover {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (d : ι → ι → ℝ) (hd : IsPseudometric d) (γ : ℝ) (hγ : γ ∈ Set.Ioc (0:ℝ) (1/4))
    (y : Finset ι × (ι × ι) → ℝ) (hy : IsRegionalCover d γ y) :
    1 ≤ regionalCoverCost d γ y ∧
    ∃ T : Tester ι, TraceReady T ∧
      (∀ P : Instance ι, InClass d P → IsViolating P →
        voteMass P T true ≤ ENNReal.ofReal (Real.exp (-3)+1/16)) ∧
      (∀ P : Instance ι, IsPositive d γ P → voteMass P T false ≤ ENNReal.ofReal (1/128)) ∧
      (∀ P : Instance ι, IsPositive d γ P → stageCost P T ≤ ENNReal.ofReal (174*regionalCoverCost d γ y)) := by
  classical
  let A := Finset.univ.filter (fun q : Finset ι × (ι × ι) => q.1.Nonempty ∧ d q.2.1 q.2.2 < γ)
  let K := ↥A
  let rad (k : K) := d k.1.2.1 k.1.2.2
  let Y (k : K) := y k.1
  let c (k : K) := regionCost d γ k.1.1 (rad k)
  let S (i : ι) : Finset K := Finset.univ.filter (fun k => ∃ z ∈ k.1.1, d i z ≤ rad k)
  have he (k : K) : k.1.1.Nonempty ∧ rad k < γ := (Finset.mem_filter.1 k.2).2
  have hr0 (k : K) : 0 ≤ rad k := pseudo_nonnegative hd _ _
  have hY (k : K) : 0 ≤ Y k := hy.1 _
  have hcover (i : ι) : 1 ≤ ∑ k ∈ S i,Y k := by
    have H := hy.2 i
    change 1 ≤ ∑ q ∈ Finset.univ.filter (fun q : Finset ι × (ι × ι) =>
        q.1.Nonempty ∧ d q.2.1 q.2.2 < γ ∧ ∃ z ∈ q.1,d i z ≤ d q.2.1 q.2.2), y q at H
    unfold S
    rw [Finset.sum_filter]
    change 1 ≤ ∑ q ∈ A.attach, (if ∃ z ∈ q.1.1,d i z ≤ d q.1.2.1 q.1.2.2 then y q.1 else 0)
    rw [Finset.sum_attach A (fun q : Finset ι × (ι × ι) =>
      if ∃ z ∈ q.1,d i z ≤ d q.2.1 q.2.2 then y q else 0),← Finset.sum_filter]
    simpa only [A,Finset.filter_filter,and_assoc,and_left_comm,and_comm] using H
  have C : (∑ k, Y k*c k) = regionalCoverCost d γ y := by
    change (∑ q ∈ A.attach, y q.1 * regionCost d γ q.1.1 (d q.1.2.1 q.1.2.2)) = _
    exact Finset.sum_attach A (fun q : Finset ι × (ι × ι) =>
      y q * regionCost d γ q.1 (d q.2.1 q.2.2))
  have hcu (k : K) : 1 ≤ c k := by
    have H := regionWorkload_cost_conditions d γ (rad k) k.1.1 (he k).1 (he k).2 hd.1
      (pseudo_nonnegative hd)
    have hgap : (γ-rad k)^2 ≤ 1 := by
      have H' : γ-rad k ≤ 1 := by linarith [hγ.2,hr0 k]
      exact pow_le_one₀ (sub_nonneg.mpr (he k).2.le) H'
    exact (H.2.1.trans ((mul_le_mul_of_nonneg_left hgap H.1.le).trans_eq (mul_one _))).trans
      (regionCost_ge_workload d hd γ k.1.1 (he k).1 (he k).2).2
  have hc (k : K) : 0 ≤ c k := zero_le_one.trans (hcu k)
  have hC : 1 ≤ regionalCoverCost d γ y := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    rw [← C]
    calc
      1 ≤ ∑ k ∈ S i,Y k := hcover i
      _ ≤ ∑ k ∈ S i,Y k*c k := by
        apply Finset.sum_le_sum
        intro k hk
        exact (mul_one (Y k)).symm.trans_le (mul_le_mul_of_nonneg_left (hcu k) (hY k))
      _ ≤ ∑ k,Y k*c k := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) (fun k _ _ => mul_nonneg (hY k) (hc k))
  obtain ⟨n,hn⟩ := regional_retry_depth (Fintype.card K)
  have hex (k : K) := local_region_retry_guarantees d hd γ hγ k.1.1 (he k).1 (rad k) (hr0 k) (he k).2 n
  choose T hT hR hA hM using hex
  refine ⟨hC,regionalSelectedTester T Y,regionalSelectedTester_ready T Y hY hT,?_,?_,?_⟩
  · intro P hp hn
    obtain ⟨i,hi⟩ := hn
    refine regionalSelectedTester_bad_accept T Y hY hT P (S i) (hcover i) ?_
    intro k hk
    obtain ⟨z,hz,hD⟩ := (Finset.mem_filter.1 hk).2
    have L := neg_abs_le (P.mean i - P.mean z)
    have M := hp i z
    apply hA k P hp
    exact ⟨z,hz,by linarith⟩
  · intro P hp
    refine (regionalSelectedTester_reject T Y hY hT P _ (fun k => hR k P hp)).trans ?_
    rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hn
  · intro P hp
    rw [← C]
    exact regionalSelectedTester_mean T Y c hY hc hT P (fun k => hM k P hp)

theorem regional_bounds_of_cover {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (d : ι → ι → ℝ) (hd : IsPseudometric d) (γ δ : ℝ) (hγ : γ ∈ Set.Ioc (0:ℝ) (1/4))
    (hδ : δ ∈ Set.Ioc (0:ℝ) (1/4)) (y : Finset ι × (ι × ι) → ℝ)
    (hy : IsRegionalCover d γ y) :
    Cstar d γ δ ≤ ENNReal.ofReal (1100 * regionalCoverCost d γ y * Real.log (1 / δ)) ∧
      Bstar d γ δ ≤ ENNReal.ofReal (8500 * regionalCoverCost d γ y * Real.log (1 / δ)) ∧
      (∃ T : Tester ι, T.IsValid d γ δ ∧ ∀ ξ ω,
        ((T.stopTime ξ ω : ℕ∞) : ENNReal) ≤
          ENNReal.ofReal (8500 * regionalCoverCost d γ y * Real.log (1 / δ))) := by
  obtain ⟨hC,T,hT,hA,hR,hM⟩ := regional_base_of_cover d hd γ hγ y hy
  exact regional_amplified_bounds T hT d γ δ _ hC hδ hA hR hM

end MetricMinTest.Supplement


end

open MeasureTheory MetricMinTest
open scoped ENNReal BigOperators

open MetricMinTest MetricMinTest.Supplement

/-- **Theorem 7.3 (Mixed-workload upper bound).** Chen–Fang, *Minimum-Mean Testing under Metric Constraints*, STOC 2027 submission (manuscript sha256 dcece193…ad32bb), Theorem 7.3, p.16: "For every finite metric
or pseudometric and γ, δ ∈ (0, 1/4],
H_d(γ) ≤ J_d(γ) ≤ min{F_d(γ), inf_{(Z,r): S(Z,r)=[k]} H_{Z,r}(1 + ln ρ_{Z,r})}, (7.2)
C⋆_d(γ, δ) ≤ 1100 J_d(γ) ln(1/δ), B⋆_d(γ, δ) ≤ 8500 J_d(γ) ln(1/δ). (7.3) The budgeted tester
stops on every input. The same upper bounds hold with the cost of any feasible regional cover in
place of J_d(γ)."

**Formalization Note.** `J = mixedWorkload` (program (7.1): admissible radii are the occurring
distances below `γ`); the infimum in (7.2) is `singleCoverInf d γ 1` (all real `r ∈ [0, γ)`).
"The budgeted tester stops on every input" is stated as the existence of a `(γ, δ)`-valid tester
whose stopping time is at most `8500 J ln(1/δ)` for every private draw `ξ` and every observation
table `ω`. The last sentence repeats the three upper-bound conclusions for the cost
`regionalCoverCost d γ y` of every feasible regional cover `y`. -/
theorem solution {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι] (d : ι → ι → ℝ)
    (hd : IsPseudometric d) (γ δ : ℝ) (hγ : γ ∈ Set.Ioc (0 : ℝ) (1 / 4))
    (hδ : δ ∈ Set.Ioc (0 : ℝ) (1 / 4)) :
    infoWorkload d γ ≤ mixedWorkload d γ ∧
    mixedWorkload d γ ≤ min (certWorkload d γ) (singleCoverInf d γ 1) ∧
    Cstar d γ δ ≤ ENNReal.ofReal (1100 * mixedWorkload d γ * Real.log (1 / δ)) ∧
    Bstar d γ δ ≤ ENNReal.ofReal (8500 * mixedWorkload d γ * Real.log (1 / δ)) ∧
    (∃ T : Tester ι, T.IsValid d γ δ ∧ ∀ ξ ω,
      ((T.stopTime ξ ω : ℕ∞) : ENNReal) ≤
        ENNReal.ofReal (8500 * mixedWorkload d γ * Real.log (1 / δ))) ∧
    ∀ y, IsRegionalCover d γ y →
      Cstar d γ δ ≤ ENNReal.ofReal (1100 * regionalCoverCost d γ y * Real.log (1 / δ)) ∧
      Bstar d γ δ ≤ ENNReal.ofReal (8500 * regionalCoverCost d γ y * Real.log (1 / δ)) ∧
      (∃ T : Tester ι, T.IsValid d γ δ ∧ ∀ ξ ω,
        ((T.stopTime ξ ω : ℕ∞) : ENNReal) ≤
          ENNReal.ofReal (8500 * regionalCoverCost d γ y * Real.log (1 / δ))) := by
  classical
  have H := regional_bounds_of_cover d hd γ δ hγ hδ
  obtain ⟨y,hy,hJ⟩ := mixed_attains d hd hγ.1
  obtain ⟨hC,hB,hT⟩ := H y hy
  rw [hJ] at hC hB hT
  exact ⟨information_le_mixed d hd hγ.1,
    le_min (mixed_le_ball_cost d hd hγ.1) (mixed_le_single_cover d hd hγ.1),
    hC,hB,hT,H⟩


#print axioms solution
