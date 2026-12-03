-- Prove2me | solution 1 for ExactPatternStream.theorem_1_1
-- status  : ACCEPTED   (prove)
-- author  : @cecece
-- created : 2026-12-02T21:04:35.311554+00:00
-- url     : https://prove2.me/submissions/24889c01-1ff8-4f2b-9723-110ee21e837b

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Data.FinEnum
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.NumberTheory.Bertrand
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.Interval
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.SplitIfs
import Mathlib.Data.Nat.Find
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Data.Nat.Bitwise
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Positivity
import Mathlib.Data.List.OfFn
import Mathlib.LinearAlgebra.Dimension.Finrank
import Init.Data.BitVec.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Data.BitVec
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.List.PeriodicityLemma
import Mathlib.FieldTheory.Finiteness
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.Basic
import Definitions.hex_6f.hex_92.Def_ExactPatternStream_StreamRun
import Definitions.hex_b1.hex_0e.Def_ExactPatternStream_SeededHash
import Theorems.hex_cd.hex_0c.Thm_ExactPatternStream_lemma_5_2
import Theorems.hex_06.hex_9c.Thm_ExactPatternStream_lemma_8_5
import Theorems.hex_8f.hex_cd.Thm_ExactPatternStream_lemma_9_2

/- Theorem 1.1 follows from the approximate-periodicity, soundness, and implementation lemmas. -/
namespace ExactPatternStream.Mission11MachineProof
open DynBrooks

variable {w : ℕ} (Q : Program) (ω : ℕ → BitVec w)

@[simp] theorem run_zero (c : Config w) : run Q ω c 0 = c := rfl

theorem run_succ (c : Config w) (t : ℕ) :
    run Q ω c (t+1) = step Q ω (run Q ω c t) := Function.iterate_succ_apply' _ _ _

theorem run_succ_first (c : Config w) (t : ℕ) :
    run Q ω c (t+1) = run Q ω (step Q ω c) t := Function.iterate_succ_apply _ _ _

theorem run_add (c : Config w) (a b : ℕ) : run Q ω c (a+b) = run Q ω (run Q ω c a) b := by
  rw [Nat.add_comm, run, Function.iterate_add_apply]
  rfl

theorem step_of_completed {c : Config w} (h : IsCompleted Q c) : step Q ω c = c := by
  obtain ⟨⟨a, ha⟩, hin⟩ := h
  simp [step, ha, hin]

theorem run_of_completed {c : Config w} (h : IsCompleted Q c) (t : ℕ) : run Q ω c t = c := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run_succ, ih, step_of_completed Q ω h]

theorem completed_unique (c : Config w) {a b : ℕ}
    (ha : IsCompleted Q (run Q ω c a)) (hb : IsCompleted Q (run Q ω c b)) :
    run Q ω c a = run Q ω c b := by
  have h (u v : ℕ) (hu : IsCompleted Q (run Q ω c u)) (huv : u ≤ v) :
      run Q ω c v = run Q ω c u := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le huv
    rw [run_add, run_of_completed Q ω hu]
  rcases le_total a b with hab | hba
  · exact (h a b ha hab).symm
  · exact h b a hb hba

theorem complete_iff (c d : Config w) :
    complete Q ω c = some d ↔ IsCompleted Q d ∧ ∃ t, run Q ω c t = d := by
  classical
  unfold complete
  split
  · rename_i h
    constructor
    · intro he
      have hd := Option.some.inj he
      exact ⟨hd ▸ Nat.find_spec h, Nat.find h, hd⟩
    · rintro ⟨hd,t,ht⟩
      congr 1
      exact (completed_unique Q ω c (Nat.find_spec h) (ht ▸ hd)).trans ht
  · rename_i h
    constructor
    · intro hnone; contradiction
    · rintro ⟨hd,t,ht⟩
      exact (h ⟨t, ht ▸ hd⟩).elim

theorem complete_step (c : Config w) : complete Q ω (step Q ω c) = complete Q ω c := by
  apply Option.ext
  intro d
  rw [complete_iff, complete_iff]
  constructor
  · rintro ⟨hd,t,ht⟩
    exact ⟨hd, t+1, (run_succ_first Q ω c t).trans ht⟩
  · rintro ⟨hd,t,ht⟩
    cases t with
    | zero =>
      change c = d at ht
      subst d
      exact ⟨hd, 0, step_of_completed Q ω hd⟩
    | succ t => exact ⟨hd, t, (run_succ_first Q ω c t).symm.trans ht⟩

theorem complete_run (c : Config w) (t : ℕ) : complete Q ω (run Q ω c t) = complete Q ω c := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run_succ, complete_step, ih]

theorem stream_completed {σ : ℕ} (P T : List (Fin σ)) {j : ℕ} {c : Config w}
    (h : streamState Q P T ω j = some c) : IsCompleted Q c := by
  cases j with
  | zero => exact ((complete_iff Q ω _ _).mp h).1
  | succ j =>
    rw [streamState] at h
    cases hq : streamState Q P T ω j with
    | none => simp [hq] at h
    | some d =>
      simp only [hq, Option.bind_some] at h
      exact ((complete_iff Q ω _ _).mp h).1

theorem feed_congr {c : Config w} (hc : IsCompleted Q c) {a b : ℕ}
    (hab : BitVec.ofNat w a = BitVec.ofNat w b) :
    complete Q ω (feed c [a]) = complete Q ω (feed c [b]) := by
  obtain ⟨⟨reg,hreg⟩, _⟩ := hc
  have h : step Q ω (feed c [a]) = step Q ω (feed c [b]) := by
    cases c
    simp only [feed, step] at hreg ⊢
    simp [hreg, Config.assign, hab]
  rw [← complete_step Q ω (feed c [a]), ← complete_step Q ω (feed c [b]), h]

theorem stream_words_congr {σ : ℕ} (P T P' T' : List (Fin σ))
    (hm : P.length = P'.length) (hn : T.length = T'.length)
    (hwords : ∀ j, BitVec.ofNat w ((streamWords P T).getD j 0) =
      BitVec.ofNat w ((streamWords P' T').getD j 0)) (j : ℕ) :
    streamState Q P T ω j = streamState Q P' T' ω j := by
  induction j with
  | zero => simp [streamState, startConfig, hm, hn]
  | succ j ih =>
    simp only [streamState]
    cases h : streamState Q P T ω j with
    | none => simp [← ih, h]
    | some c =>
      have h' := ih.symm.trans h
      simp only [h', Option.bind_some]
      exact feed_congr Q ω (stream_completed Q ω P T h) (hwords j)

end ExactPatternStream.Mission11MachineProof

namespace ExactPatternStream.Mission11MainProof

open ExactPatternStream MeasureTheory
open scoped ENNReal

/-- The Boolean answer at a valid position is the membership bit of its starting position. -/
theorem start_mem_iff_ends {σ a : ℕ} (P T : List (Fin σ)) (hm : 1 ≤ P.length)
    (hmn : P.length ≤ T.length) (ha : a < T.length + 1 - P.length) :
    (a : ℤ) ∈ occZ P T ↔ EndsAt P T (P.length - 1 + a) := by
  have he : P.length - 1 + a + 1 = a + P.length := by omega
  have hs : a + P.length - P.length = a := by omega
  have hr : a < T.length - P.length + 1 := by omega
  have hp : P.length ≤ a + P.length := by omega
  have hr' : a ≤ T.length - P.length := by omega
  simp [occZ, occ, EndsAt, he, hs, hr', hp]

theorem answers_eq_map {σ : ℕ} (P T : List (Fin σ)) (M : Finset ℤ) :
    answersOf P T M = (List.range (T.length + 1 - P.length)).map
      (fun a : ℕ => if (a : ℤ) ∈ M then 1 else 0) := by
  generalize he : T.length + 1 - P.length = n
  unfold answersOf
  rw [he]
  generalize List.range n = l
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (List.cons (if (a : ℤ) ∈ M then 1 else 0)) ih

theorem answers_at_occ {σ : ℕ} (P T : List (Fin σ)) (hm : 1 ≤ P.length)
    (hmn : P.length ≤ T.length) : answersOf P T (occZ P T) = truthList P T := by
  rw [answers_eq_map]
  unfold truthList
  apply List.map_congr_left
  intro a ha
  simp only [List.mem_range] at ha
  simp only [start_mem_iff_ends P T hm hmn ha]

/-- Completeness on raw integer-coded symbols gives completeness on the original alphabet. -/
theorem raw_occ {σ : ℕ} (P T : List (Fin σ)) : occ (rawStr P) (rawStr T) = occ P T := by
  ext a
  unfold occ
  rw [Finset.mem_filter, Finset.mem_filter]
  simp only [rawStr, List.length_map, slice, ← List.map_drop, ← List.map_take,
    List.map_inj_right (fun x y h => Fin.ext h)]


theorem yes_of_prefix {σ i : ℕ} (P T : List (Fin σ)) (hm : 1 ≤ P.length)
    (hmn : P.length ≤ T.length) (hi : P.length ≤ i + 1) (hin : i < T.length)
    (hit : EndsAt P T i) (M : Finset ℤ) (hM : occZ P T ⊆ M)
    (out : List ℕ) (hp : out <+: answersOf P T M)
    (hl : i + 1 - P.length < out.length) : out[i + 1 - P.length]? = some 1 := by
  let a := i + 1 - P.length
  have ha : a < T.length + 1 - P.length := by dsimp [a]; omega
  have hae : P.length - 1 + a = i := by dsimp [a]; omega
  have ham : (a : ℤ) ∈ M := hM ((start_mem_iff_ends P T hm hmn ha).2 (hae ▸ hit))
  have hlook : (answersOf P T M)[a]? = some 1 := by
    rw [answers_eq_map]
    simp [ha, ham]
  have hpre := List.prefix_iff_getElem?.mp hp a hl
  change out[a]? = some 1
  rw [List.getElem?_eq_getElem hl, ← hpre, hlook]

theorem uniform_complement {S : Type*} [Fintype S] [Nonempty S] (E : S → Prop) :
    unifProb E + unifProb (fun s => ¬E s) = 1 := by
  classical
  unfold unifProb
  rw [← add_div, ← Nat.cast_add, Finset.card_filter_add_card_filter_not,
    Finset.card_univ, div_self]
  exact_mod_cast (Fintype.card_pos : 0 < Fintype.card S).ne'

/-- Intersect a good seed event with the measurable full-measure witness for termination. -/
theorem transfer_success {S Ω : Type*} [Fintype S] [Nonempty S] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (φ : Ω → S) (G : Set S)
    (law : ∀ E : Set S, MeasurableSet (φ ⁻¹' E) ∧ μ (φ ⁻¹' E) = ENNReal.ofReal (unifProb (· ∈ E)))
    (C E : Set Ω) (complete : ProbAtLeast μ C 1)
    (correct : (φ ⁻¹' G) ∩ C ⊆ E) (ε : ℝ) (fail : unifProb (fun s => s ∉ G) ≤ ε) :
    ProbAtLeast μ E (ENNReal.ofReal (1 - ε)) := by
  obtain ⟨A, hA, hAC, hμA⟩ := complete
  obtain ⟨hG, hμG⟩ := law G
  have hnull : μ Aᶜ = 0 := by rw [prob_compl_eq_one_sub hA, tsub_eq_zero_of_le hμA]
  refine ⟨(φ ⁻¹' G) ∩ A, hG.inter hA, ?_, ?_⟩
  · exact fun ω hω => correct ⟨hω.1, hAC hω.2⟩
  · rw [measure_inter_conull hnull, hμG]
    apply ENNReal.ofReal_le_ofReal
    linarith [uniform_complement (fun s => s ∈ G)]

/-- For n ≤ 2m, m ≥ 4, the paper's inverse-square log bound implies its advertised error. -/
theorem log_error {m n : ℕ} (hm : 4 ≤ m) (hmn : m ≤ n) (hn : n ≤ 2 * m) :
    ((Real.logb 2 m)^2)⁻¹ ≤ 1 / Real.logb 2 n := by
  have h2 : (1 : ℝ) < 2 := by norm_num
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hlp := Real.logb_pos h2 hn1
  have hl2 : (2 : ℝ) ≤ Real.logb 2 m := by
    have h := Real.logb_le_logb_of_le h2 (by norm_num : (0 : ℝ) < 2^2)
      (show (2:ℝ)^2 ≤ m by norm_num; exact_mod_cast hm)
    rw [Real.logb_pow, Real.logb_self_eq_one h2] at h
    norm_num at h
    exact h
  have hn' : (n : ℝ) ≤ 2 * m := by exact_mod_cast hn
  have hu := Real.logb_le_logb_of_le h2 (lt_trans zero_lt_one hn1) hn'
  rw [Real.logb_mul (by norm_num) hm0.ne', Real.logb_self_eq_one h2] at hu
  rw [← one_div]
  apply one_div_le_one_div_of_le hlp
  nlinarith [sq_nonneg (Real.logb 2 m - 2)]

end ExactPatternStream.Mission11MainProof

namespace ExactPatternStream.Mission11MainProof
open ExactPatternStream MeasureTheory

/-- The per-input conclusion of the public Theorem 1.1, with its original six clauses. -/
def Guarantee (Q : DynBrooks.Program) (cw K σ : ℕ) (P T : List (Fin σ)) : Prop :=
    let m := P.length
    let n := T.length
    let w := cw * ell n
    let B : ℝ := (K : ℝ) * Real.logb 2 n * Real.logb 2 (Real.logb 2 n)
    (∀ (ω : ℕ → BitVec w) (t : ℕ),
      (spaceBits w (DynBrooks.run Q ω (startConfig w P T) t) : ℝ) ≤ B) ∧
    (∀ (ω : ℕ → BitVec w) (j : ℕ) (c : DynBrooks.Config w), j < m + n →
      streamState Q P T ω j = some c → ∀ t : ℕ,
        (spaceBits w (DynBrooks.run Q ω (DynBrooks.feed c [(streamWords P T).getD j 0]) t) : ℝ) ≤ B) ∧
    (∀ (ω : ℕ → BitVec w) (j : ℕ) (c : DynBrooks.Config w), j ≤ m + n →
      streamState Q P T ω j = some c → c.output.length = (j + 1) - 2 * m) ∧
    ProbAtLeast (DynBrooks.coinMeasure w)
      {ω | ∀ j ≤ m + n, (streamState Q P T ω j).isSome} 1 ∧
    (∀ (ω : ℕ → BitVec w) (i : ℕ) (c : DynBrooks.Config w), m ≤ i + 1 → i < n → EndsAt P T i →
      streamState Q P T ω (m + i + 1) = some c → c.output[i + 1 - m]? = some 1) ∧
    ProbAtLeast (DynBrooks.coinMeasure w)
      {ω | ∃ c, streamState Q P T ω (m + n) = some c ∧ c.output = truthList P T}
      (ENNReal.ofReal (1 - 1 / Real.logb 2 n))

/-- The exact machine-implementation interface in Lemma 9.2. -/
def Implementation : Prop := ∀ k : ℕ, ∃ (Q : DynBrooks.Program) (cw K : ℕ) (pR : ℕ → ℕ → ℕ → Nat.Primes),
    ∀ (σ : ℕ) (P T : List (Fin σ)),
    1 ≤ P.length → P.length ≤ T.length → T.length ≤ 2 * P.length → 3 ≤ T.length →
    σ ≤ T.length ^ k →
    let m := P.length
    let n := T.length
    let w := cw * ell n
    let B : ℝ := (K : ℝ) * Real.logb 2 n * Real.logb 2 (Real.logb 2 n)
    let p : ℕ := pR n m σ
    2 ^ (4 * bigL σ m) < p ∧ Real.logb 2 p ≤ (K : ℝ) * Real.logb 2 n ∧
    (∀ (ω : ℕ → BitVec w) (t : ℕ),
      (spaceBits w (DynBrooks.run Q ω (startConfig w P T) t) : ℝ) ≤ B) ∧
    (∀ (ω : ℕ → BitVec w) (j : ℕ) (c : DynBrooks.Config w), j < m + n →
      streamState Q P T ω j = some c → ∀ t : ℕ,
        (spaceBits w (DynBrooks.run Q ω (DynBrooks.feed c [(streamWords P T).getD j 0]) t) : ℝ) ≤ B) ∧
    (∀ (ω : ℕ → BitVec w) (j : ℕ) (c : DynBrooks.Config w), j ≤ m + n →
      streamState Q P T ω j = some c → c.output.length = (j + 1) - 2 * m) ∧
    ProbAtLeast (DynBrooks.coinMeasure w)
      {ω | ∀ j ≤ m + n, (streamState Q P T ω j).isSome} 1 ∧
    ∃ Φ : (ℕ → BitVec w) → Seeds σ m × ZMod (pR n m σ : ℕ),
      (∀ E : Set (Seeds σ m × ZMod (pR n m σ : ℕ)), MeasurableSet (Φ ⁻¹' E) ∧
        DynBrooks.coinMeasure w (Φ ⁻¹' E) =
          ENNReal.ofReal (unifProb fun s => s ∈ E)) ∧
      (∀ (ω : ℕ → BitVec w) (c : DynBrooks.Config w), streamState Q P T ω (m + n) = some c →
        c.output = answersOf P T (seededMatch P T (Φ ω))) ∧
      ∀ (ω : ℕ → BitVec w) (j : ℕ) (c : DynBrooks.Config w), j ≤ m + n →
        streamState Q P T ω j = some c →
        ∃ s : Seeds σ m × ZMod (pR n m σ : ℕ), c.output <+: answersOf P T (seededMatch P T s)

/-- The soundness interface in Lemma 8.5, including its cutoff. -/
def Soundness : Prop := ∀ k : ℕ, ∃ C : ℕ, ∀ (σ : ℕ) (P T : List (Fin σ)) (pR : ℕ) [Fact pR.Prime],
    C ≤ P.length → P.length ≤ T.length → T.length ≤ 2 * P.length → σ ≤ T.length ^ k →
    2 ^ (4 * bigL σ P.length) < pR →
    unifProb (fun s : Seeds σ P.length × ZMod pR => ¬ seededMatch P T s ⊆ occZ P T) ≤
      ((Real.logb 2 P.length) ^ 2)⁻¹

/-- The deterministic inclusion of Lemma 5.2, instantiated only at small types. -/
def Completeness : Prop := ∀ {β : Type} [DecidableEq β] (F : GroupHash) (fr : List Leaf → β) (P T : List ℕ),
  1 ≤ P.length → P.length ≤ T.length → T.length ≤ 2 * P.length →
  ∀ a ∈ occ P T, (a : ℤ) ∈ matchSet F fr P T

/-- For the sufficiently large patterns in Lemma 8.5, the three cited paper lemmas imply
all six clauses of Theorem 1.1 for the very same program and constants. -/
theorem large_patterns (hc : Completeness) (hs : Soundness) (hi : Implementation) :
    ∀ k : ℕ, ∃ (Q : DynBrooks.Program) (cw K C : ℕ), ∀ (σ : ℕ) (P T : List (Fin σ)),
    C ≤ P.length → 1 ≤ P.length → P.length ≤ T.length → T.length ≤ 2 * P.length →
    3 ≤ T.length → σ ≤ T.length ^ k → Guarantee Q cw K σ P T := by
  intro k
  obtain ⟨Q, cw, K, prime, hQ⟩ := hi k
  obtain ⟨C, hC⟩ := hs k
  refine ⟨Q, cw, K, max C 4, ?_⟩
  intro σ P T hlarge hm hmn hn hn3 hσ
  let p := prime T.length P.length σ
  let w := cw * ell T.length
  let S := Seeds σ P.length × ZMod (p : ℕ)
  let G : Set S := {s | seededMatch P T s ⊆ occZ P T}
  have hmax := max_le_iff.mp hlarge
  obtain ⟨hp, _, hinit, hspace, hlength, hterm, φ, hlaw, hfinal, hprefix⟩ :=
    hQ σ P T hm hmn hn hn3 hσ
  have hall (s : S) : occZ P T ⊆ seededMatch P T s := by
    intro z hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
    have eqOcc := raw_occ P T
    rw [← eqOcc] at ha
    exact hc (seededF s.1) (fR s.2) (rawStr P) (rawStr T)
      (by simpa [rawStr] using hm) (by simpa [rawStr] using hmn) (by simpa [rawStr] using hn) a ha
  refine ⟨hinit, hspace, hlength, hterm, ?_, ?_⟩
  · intro ω i c hitlo hithi hit hstate
    have hj : P.length + i + 1 ≤ P.length + T.length := by omega
    obtain ⟨s, hpref⟩ := hprefix ω _ c hj hstate
    apply yes_of_prefix P T hm hmn hitlo hithi hit _ (hall s) _ hpref
    have hlen := hlength ω _ c hj hstate
    omega
  · haveI : IsProbabilityMeasure (DynBrooks.coinMeasure w) := by
      unfold DynBrooks.coinMeasure
      infer_instance
    apply transfer_success (DynBrooks.coinMeasure w) φ G hlaw _ _ hterm
    · rintro ω ⟨hgood, hdone⟩
      have hopt := hdone (P.length + T.length) le_rfl
      obtain ⟨c, hstate⟩ := Option.isSome_iff_exists.mp hopt
      refine ⟨c, hstate, ?_⟩
      have heq : seededMatch P T (φ ω) = occZ P T := Finset.Subset.antisymm hgood (hall (φ ω))
      rw [hfinal ω c hstate, heq, answers_at_occ P T hm hmn]
    · exact (hC σ P T (p : ℕ) hmax.1 hmn hn hσ hp).trans (log_error hmax.2 hmn hn)

end ExactPatternStream.Mission11MainProof

namespace ExactPatternStream.Mission11MainProof
open ExactPatternStream Mission11MachineProof MeasureTheory

/-- Pointwise equality of the encoded word lists implies equality of every supplied word. -/
private theorem words_eq {w : ℕ} {a b : List ℕ}
    (h : a.map (BitVec.ofNat w) = b.map (BitVec.ofNat w)) (j : ℕ) :
    BitVec.ofNat w (a.getD j 0) = BitVec.ofNat w (b.getD j 0) := by
  have hg := congrArg (fun l : List (BitVec w) => l[j]?) h
  simp only [List.getElem?_map] at hg
  have hl : a.length = b.length := by simpa using congrArg List.length h
  by_cases hj : j < a.length
  · have hj' : j < b.length := hj.trans_eq hl
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
      List.getElem?_eq_getElem hj'] using hg
  · have hj' : b.length ≤ j := by omega
    rw [List.getD_eq_default _ _ (Nat.le_of_not_gt hj), List.getD_eq_default _ _ hj']

/-- If a machine solves all inputs at (n,n,σ), then σ cannot exceed the number of input words.
Otherwise two constant texts have the same machine trajectory and opposite correct answers. -/
theorem alphabet_le_words (Q : DynBrooks.Program) (cw K σ n : ℕ) (hn : 3 ≤ n)
    (hQ : ∀ (P T : List (Fin σ)), P.length = n → T.length = n → Guarantee Q cw K σ P T) :
    σ ≤ 2 ^ (cw * ell n) := by
  by_contra! hσ
  let w := cw * ell n
  let a : Fin σ := ⟨0, (Nat.two_pow_pos _).trans hσ⟩
  let b : Fin σ := ⟨2 ^ w, hσ⟩
  let P := List.replicate n a
  let U := List.replicate n b
  have hP : P.length = n := List.length_replicate
  have hU : U.length = n := List.length_replicate
  have hab : a ≠ b := by
    intro h
    have h' := congrArg Fin.val h
    change 0 = 2^w at h'
    exact (Nat.two_pow_pos w).ne' h'.symm
  have hwords : (streamWords P P).map (BitVec.ofNat w) = (streamWords P U).map (BitVec.ofNat w) := by
    have h : BitVec.ofNat w (a.val+1) = BitVec.ofNat w (b.val+1) := by
      apply BitVec.eq_of_toNat_eq
      simp [a, b, BitVec.toNat_ofNat, Nat.add_mod]
    simp only [streamWords, P, U, List.map_append, List.map_replicate, h]
  have hstates (ω : ℕ → BitVec w) (j : ℕ) : streamState Q P P ω j = streamState Q P U ω j :=
    stream_words_congr Q ω P P P U rfl (hP.trans hU.symm) (words_eq hwords) j
  have hne : P ≠ U := by
    intro h
    have he := congrArg List.head? h
    have hpos : n ≠ 0 := by omega
    simp [P, U, List.head?_replicate, hpos, hab] at he
  let i := n-1
  have he : i+1 = n := by dsimp [i]; omega
  have hslice (V : List (Fin σ)) (hV : V.length = n) : slice V (i+1-P.length) (i+1) = V := by
    simp [he, hP, slice, ← hV]
  have hit : EndsAt P P i := ⟨by omega, hslice P hP⟩
  have miss : ¬EndsAt P U i := by
    rintro ⟨_, h⟩
    rw [hslice U hU] at h
    exact hne h.symm
  have hout : truthList P U = [0] := by
    simp [truthList, hU, hP, show n+1-n=1 by omega, ← show i = n-1 by rfl, miss]
  have good := hQ P P hP hP
  have bad := hQ P U hP hU
  dsimp only [Guarantee] at good bad
  rw [hP] at good
  rw [hU, hP] at bad
  obtain ⟨_,_,_,_,always,_⟩ := good
  obtain ⟨_,_,_,_,_,A,_,hA,hμ⟩ := bad
  have hlog : 1 < Real.logb 2 n := by
    rw [← Real.logb_self_eq_one (by norm_num : (1:ℝ)<2)]
    apply Real.logb_lt_logb (by norm_num) (by norm_num)
    exact_mod_cast (show 2 < n by omega)
  have hpos : 0 < ENNReal.ofReal (1 - 1 / Real.logb 2 n) := by
    rw [ENNReal.ofReal_pos]
    exact sub_pos.mpr ((div_lt_one (by linarith)).2 hlog)
  obtain ⟨ω,hω⟩ := nonempty_of_measure_ne_zero (hpos.trans_le hμ).ne'
  obtain ⟨c,hstate,hans⟩ := hA hω
  rw [hout] at hans
  have hx : streamState Q P P ω (n + i + 1) = some c := by
    rw [show n+i+1 = n+n by omega, hstates ω (n+n)]
    exact hstate
  have hy := always ω i c (by omega) (by dsimp [i]; omega) hit hx
  simp [hans, he, hP] at hy

/-- At arbitrarily long inputs, a machine with alphabet exponent k requires cw ≥ k. -/
theorem width_factor (Q : DynBrooks.Program) (cw K C k : ℕ)
    (hQ : ∀ (σ : ℕ) (P T : List (Fin σ)), C ≤ P.length → 1 ≤ P.length →
      P.length ≤ T.length → T.length ≤ 2*P.length → 3 ≤ T.length → σ ≤ T.length^k →
      Guarantee Q cw K σ P T) : k ≤ cw := by
  let d := C + cw + 4
  let n := 2^d
  have hdn : d < n := Nat.lt_two_pow_self
  have hCn : C ≤ n := by dsimp [d] at hdn; omega
  have hn : 3 ≤ n := by dsimp [d] at hdn; omega
  have h := alphabet_le_words Q cw K (n^k) n hn (by
    intro P T hP hT
    exact hQ _ P T (by omega) (by omega) (by omega) (by omega) (by omega) (by rw [hT]))
  have hEll : ell n ≤ d+1 := by
    apply max_le (by omega)
    apply Nat.clog_le_of_le_pow
    change 2^d+1 ≤ 2^(d+1)
    rw [Nat.pow_succ 2 d]
    have hdpos : 1 ≤ (2:ℕ)^d := Nat.one_le_two_pow
    omega
  change (2^d)^k ≤ _ at h
  rw [← pow_mul, Nat.pow_le_pow_iff_right (by omega : 1 < 2)] at h
  have hup := h.trans (Nat.mul_le_mul_left cw hEll)
  by_contra! hbad
  have hm : d*(cw+1) ≤ d*k := Nat.mul_le_mul_left d hbad
  dsimp [d] at hm hup
  nlinarith

end ExactPatternStream.Mission11MainProof

namespace ExactPatternStream.Mission11MachineProof
open DynBrooks

/-- Three-instruction blocks indexed by any finite set of control locations. The instruction at
address zero jumps to the specified entry block. -/
noncomputable def address {V : Type} [Fintype V] (s : V) : ℕ :=
  1 + (Fintype.equivFin V s).val * 3

noncomputable def assemble {V : Type} [Fintype V] (entry : V) (instr : V → Fin 3 → Instr) :
    Program := .jmp (address entry) :: List.ofFn (fun k : Fin (Fintype.card V * 3) =>
    instr ((Fintype.equivFin V).symm ⟨k.val / 3, by
      exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 3)).mpr k.isLt⟩)
      ⟨k.val % 3, Nat.mod_lt _ (by decide)⟩)

@[simp] theorem assemble_lookup {V : Type} [Fintype V] (entry : V) (instr : V → Fin 3 → Instr)
    (s : V) (j : Fin 3) :
    (assemble entry instr)[address s + j.val]? = some (instr s j) := by
  let q := (Fintype.equivFin V s).val
  have hq : q < Fintype.card V := (Fintype.equivFin V s).isLt
  have hj := j.isLt
  have hb : q*3 + j.val < Fintype.card V * 3 := by omega
  have hpc : address s + j.val = (q*3 + j.val) + 1 := by dsimp [address, q]; omega
  rw [hpc]
  simp only [assemble, List.getElem?_cons_succ, List.getElem?_ofFn, dif_pos hb, Option.some.injEq]
  congr 1
  · apply (Fintype.equivFin V).injective
    apply Fin.ext
    simp only [Equiv.apply_symm_apply]
    change (q*3+j.val)/3=q
    omega
  · apply Fin.ext
    change (q*3+j.val)%3=j.val
    omega

@[simp] theorem assemble_entry {V : Type} [Fintype V] (entry : V) (instr : V → Fin 3 → Instr) :
    (assemble entry instr)[0]? = some (.jmp (address entry)) := rfl

/-- Every instruction of the assembled program is either its initial jump or an instruction
of an indexed block. -/
theorem assemble_instr_mem {V : Type} [Fintype V] (entry : V) (instr : V → Fin 3 → Instr)
    {I : Instr} (h : I ∈ assemble entry instr) :
    I = .jmp (address entry) ∨ ∃ s j, I = instr s j := by
  simp only [assemble, List.mem_cons, List.mem_ofFn] at h
  rcases h with h | ⟨k,rfl⟩
  · exact Or.inl h
  · exact Or.inr ⟨_,_,rfl⟩

/-- Reachability in finitely many steps, with the tape held fixed. -/
def Reach {w : ℕ} (Q : Program) (ω : ℕ → BitVec w) (a b : Config w) :=
  ∃ t, run Q ω a t = b

theorem Reach.refl {w : ℕ} (Q : Program) (ω : ℕ → BitVec w) (c : Config w) :
    Reach Q ω c c := ⟨0,rfl⟩

theorem Reach.trans {w : ℕ} {Q : Program} {ω : ℕ → BitVec w} {a b c : Config w}
    (h : Reach Q ω a b) (k : Reach Q ω b c) : Reach Q ω a c := by
  obtain ⟨u,rfl⟩ := h
  obtain ⟨v,rfl⟩ := k
  exact ⟨u+v, run_add Q ω a u v⟩

theorem Reach.one {w : ℕ} {Q : Program} {ω : ℕ → BitVec w} {a b : Config w}
    (h : step Q ω a = b) : Reach Q ω a b := ⟨1,h⟩

theorem Reach.complete {w : ℕ} {Q : Program} {ω : ℕ → BitVec w} {a b : Config w}
    (h : Reach Q ω a b) (hb : IsCompleted Q b) : DynBrooks.complete Q ω a = some b :=
  (complete_iff Q ω a b).2 ⟨hb,h⟩

end ExactPatternStream.Mission11MachineProof

namespace ExactPatternStream.Mission11MachineProof
open DynBrooks

/-- Direct branches are relative to the embedded subprogram. All out-of-range branch targets
are represented by its own halt sentinel. -/
def shiftInstr (base len : ℕ) : Instr → Instr
  | .jmp pc => .jmp (base + min pc len)
  | .bltz i pc => .bltz i (base + min pc len)
  | I => I

def segment (base : ℕ) (Q : Program) : Program :=
  Q.map (shiftInstr base Q.length) ++ [.halt]

def Contains (P Q : Program) (base : ℕ) : Prop :=
  ∀ i : ℕ, P[base+min i Q.length]? =
    some ((Q[i]?.map (shiftInstr base Q.length)).getD .halt)

theorem contains_segment (pre Q post : Program) :
    Contains (pre ++ segment pre.length Q ++ post) Q pre.length := by
  intro i
  rw [List.append_assoc, List.getElem?_append_right (by omega)]
  simp only [Nat.add_sub_cancel_left]
  have hm : min i Q.length < (segment pre.length Q).length := by
    simp [segment]
  rw [List.getElem?_append_left hm]
  by_cases hi : i < Q.length
  · rw [Nat.min_eq_left hi.le]
    simp [segment,List.getElem?_append_left (show i<(Q.map (shiftInstr pre.length Q.length)).length by simpa),
      List.getElem?_eq_getElem hi]
  · have hge : Q.length ≤ i := by omega
    rw [Nat.min_eq_right hge,List.getElem?_eq_none hge]
    simp [segment, List.getElem?_append_right]

def liftCfg {w : ℕ} (Q : Program) (base : ℕ) (extra : Finset ℕ) (c : Config w) : Config w :=
  { c with pc := base + min c.pc Q.length, written := c.written ∪ extra }

theorem relocated_step {P Q : Program} {base w : ℕ} (h : Contains P Q base)
    (extra : Finset ℕ) (ω : ℕ → BitVec w) (c : Config w) :
    step P ω (liftCfg Q base extra c) = liftCfg Q base extra (step Q ω c) := by
  have hl := h c.pc
  cases hI : Q[c.pc]? with
  | none => simp [step, liftCfg, hl, hI]
  | some I =>
    have hp : c.pc < Q.length := (List.getElem?_eq_some_iff.mp hI).1
    have hs : c.pc+1 ≤ Q.length := by omega
    simp only [hI,Option.map_some,Option.getD_some] at hl
    cases I <;> simp only [step, liftCfg, hl, hI, shiftInstr, Config.assign]
    all_goals first
      | rfl
      | simp [Nat.min_eq_left hp.le, Nat.min_eq_left hs, Nat.add_assoc, Finset.insert_union]
      | split <;> simp [Nat.min_eq_left hp.le, Nat.min_eq_left hs, Nat.add_assoc, Finset.insert_union]
    all_goals split <;> simp [Nat.min_eq_left hp.le, Nat.min_eq_left hs, Nat.add_assoc, Finset.insert_union]

theorem relocated_run {P Q : Program} {base w : ℕ} (h : Contains P Q base)
    (extra : Finset ℕ) (ω : ℕ → BitVec w) (c : Config w) (t : ℕ) :
    run P ω (liftCfg Q base extra c) t = liftCfg Q base extra (run Q ω c t) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run_succ, run_succ, ih, relocated_step h extra]

theorem relocated_completed {P Q : Program} {base w : ℕ} (h : Contains P Q base)
    (extra : Finset ℕ) (c : Config w) :
    IsCompleted P (liftCfg Q base extra c) ↔ IsCompleted Q c := by
  have hl := h c.pc
  cases hI : Q[c.pc]? with
  | none => simp [IsCompleted,liftCfg,hl,hI]
  | some I =>
    cases I <;> simp [IsCompleted,liftCfg,hl,hI,shiftInstr]

theorem relocated_complete {P Q : Program} {base w : ℕ} (h : Contains P Q base)
    (extra : Finset ℕ) (ω : ℕ → BitVec w) (c : Config w) :
    complete P ω (liftCfg Q base extra c) = (complete Q ω c).map (liftCfg Q base extra) := by
  cases hc : complete Q ω c with
  | some d =>
    obtain ⟨hd,t,ht⟩ := (complete_iff Q ω _ _).mp hc
    apply (complete_iff P ω _ _).2
    exact ⟨(relocated_completed h extra _).2 hd, t, by rw [relocated_run h extra,ht]⟩
  | none =>
    cases hh : complete P ω (liftCfg Q base extra c) with
    | none => rfl
    | some d =>
      obtain ⟨hd,t,ht⟩ := (complete_iff P ω _ _).mp hh
      rw [relocated_run h extra] at ht
      have hc' := (relocated_completed h extra _).1 (ht ▸ hd)
      have he := (complete_iff Q ω c _).2 ⟨hc',t,rfl⟩
      rw [hc] at he
      contradiction

/-- The public streaming semantics commute with relocation after a finite initialization. -/
theorem relocated_stream {P Q : Program} {base w σ : ℕ} (h : Contains P Q base)
    (extra : Finset ℕ) (ω : ℕ → BitVec w) (pat txt : List (Fin σ))
    (init : Reach P ω (startConfig w pat txt) (liftCfg Q base extra (startConfig w pat txt)))
    (j : ℕ) :
    streamState P pat txt ω j = (streamState Q pat txt ω j).map (liftCfg Q base extra) := by
  induction j with
  | zero =>
    obtain ⟨t,ht⟩ := init
    simp only [streamState]
    rw [← complete_run P ω _ t, ht, relocated_complete h extra]
  | succ j ih =>
    simp only [streamState, ih]
    cases hc : streamState Q pat txt ω j with
    | none => rfl
    | some d =>
      simp only [Option.map_some, Option.bind_some]
      exact relocated_complete h extra ω (feed d [_])

end ExactPatternStream.Mission11MachineProof

namespace ExactPatternStream.Mission11MachineProof
open DynBrooks

/-- A finite initialization trace, together with a bound on all cells written before exit. -/
def SafeReach {w : ℕ} (P : Program) (ω : ℕ → BitVec w) (R : Finset ℕ) (c d : Config w) :=
  ∃ t, run P ω c t=d ∧ ∀ u<t, (run P ω c u).written ⊆ R

theorem SafeReach.refl {w : ℕ} (P : Program) (ω : ℕ → BitVec w) (R : Finset ℕ) (c : Config w) :
    SafeReach P ω R c c := ⟨0,rfl,by simp⟩

theorem SafeReach.one {w : ℕ} {P : Program} {ω : ℕ → BitVec w} {R : Finset ℕ} {c d : Config w}
    (h : step P ω c=d) (hc : c.written ⊆ R) : SafeReach P ω R c d :=
  ⟨1,h,by
    intro u hu
    have he : u=0 := by omega
    simpa [he] using hc⟩

theorem SafeReach.trans {w : ℕ} {P : Program} {ω : ℕ → BitVec w} {R : Finset ℕ} {a b c : Config w}
    (h : SafeReach P ω R a b) (k : SafeReach P ω R b c) : SafeReach P ω R a c := by
  obtain ⟨x,rfl,hx⟩ := h
  obtain ⟨y,rfl,hy⟩ := k
  refine ⟨x+y,run_add P ω a x y,?_⟩
  intro i hi
  by_cases hix : i<x
  · exact hx _ hix
  · have he : i=x+(i-x) := by omega
    rw [he,run_add]
    exact hy _ (by omega)

theorem SafeReach.reach {w : ℕ} {P : Program} {ω : ℕ → BitVec w} {R : Finset ℕ} {c d : Config w}
    (h : SafeReach P ω R c d) : Reach P ω c d := by
  obtain ⟨t,ht,_⟩ := h
  exact ⟨_,ht⟩

theorem SafeReach.split_time {w : ℕ} {P : Program} {ω : ℕ → BitVec w} {R : Finset ℕ} {c d : Config w}
    (h : SafeReach P ω R c d) (j : ℕ) :
    (run P ω c j).written ⊆ R ∨ ∃ t, run P ω c j = run P ω d t := by
  obtain ⟨u,rfl,hu⟩ := h
  by_cases hj : j<u
  · exact Or.inl (hu _ hj)
  · exact Or.inr ⟨j-u,by conv_lhs => rw [show j=u+(j-u) by omega, run_add]⟩

private def preInstr (W big small pc : ℕ) : Instr :=
  if pc=0 then .one 0
  else if pc < 1+2*W then
    if (pc-1)%2=0 then .bltz 0 (3+2*W) else .add 0 0 0
  else if pc=1+2*W then .sub 0 0 0
  else if pc=2+2*W then .jmp big
  else if pc=3+2*W then .sub 0 0 0
  else .jmp small

def bigBase (W : ℕ) := 5+2*W

def smallBase (W : ℕ) (big : Program) := bigBase W + (big.length+1)

private def pre (W : ℕ) (big : Program) : Program :=
  List.ofFn fun i : Fin (bigBase W) => preInstr W (bigBase W) (smallBase W big) i.val

/-- Choose the finite-input or the large-input RAM program using the word width. -/
def select (W : ℕ) (big small : Program) : Program :=
  pre W big ++ segment (bigBase W) big ++ segment (smallBase W big) small

theorem contains_big (W : ℕ) (big small : Program) : Contains (select W big small) big (bigBase W) := by
  simpa [select, pre] using contains_segment (pre W big) big (segment (smallBase W big) small)

theorem contains_small (W : ℕ) (big small : Program) : Contains (select W big small) small (smallBase W big) := by
  simpa [select, pre, segment, smallBase, Nat.add_assoc] using
    contains_segment (pre W big ++ segment (bigBase W) big) small []

private theorem pre_fetch (W : ℕ) (big small : Program) {pc : ℕ} (h : pc<bigBase W) :
    (select W big small)[pc]? = some (preInstr W (bigBase W) (smallBase W big) pc) := by
  have hp : pc<(pre W big).length := by simpa [pre] using h
  rw [select, List.append_assoc, List.getElem?_append_left hp]
  simp [pre,List.getElem?_ofFn,h]

private def preCfg (w pc : ℕ) (x : BitVec w) (input : List ℕ) : Config w :=
  { initConfig w input with pc, mem:=fun j => if j=0 then x else 0, written:={0} }

private theorem pre_value {w : ℕ} (pc : ℕ) (x y : BitVec w) (inp : List ℕ) :
    (preCfg w pc x inp).assign 0 y = preCfg w (pc+1) y inp := by
  simp [preCfg,initConfig,Config.assign]
  funext j
  by_cases hj : j=0
  · subst j; simp
  · simp [hj]

private theorem head_room {w i : ℕ} (hi : i<w) :
    (BitVec.ofNat w (2^i)).msb = decide (w-1 ≤ i) := by
  rw [BitVec.msb_eq_decide, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide : 1<2) hi)]
  simp [Nat.pow_le_pow_iff_right (by decide : 1<2)]

/-- Until min(W,w-1), the next signed-bit test fails and the register doubles. -/
private theorem doubling {W w : ℕ} (big small : Program) (ω : ℕ → BitVec w)
    (inp : List ℕ) (i : ℕ) (hi : i ≤ min W (w-1)) :
    SafeReach (select W big small) ω {0}
      (preCfg w 1 1 inp) (preCfg w (1+2*i) (BitVec.ofNat w (2^i)) inp) := by
  induction i with
  | zero => simpa using SafeReach.refl (select W big small) ω {0} (preCfg w 1 1 inp)
  | succ i ih =>
    have hW : i<W := by omega
    have hw : i<w-1 := by omega
    have hpc := pre_fetch W big small (pc:=1+2*i) (by dsimp [bigBase]; omega)
    have hpc' := pre_fetch W big small (pc:=2+2*i) (by dsimp [bigBase]; omega)
    have f0 : (select W big small)[1+2*i]? = some (.bltz 0 (3+2*W)) := hpc.trans (by
      simp [preInstr,show 1+2*i<1+2*W by omega])
    have f1 : (select W big small)[2+2*i]? = some (.add 0 0 0) := hpc'.trans (by
      simp [preInstr,show 2+2*i<1+2*W by omega,show (2+2*i-1)%2≠0 by omega])
    have ha : step (select W big small) ω (preCfg w (1+2*i) (BitVec.ofNat w (2^i)) inp) =
        preCfg w (2+2*i) (BitVec.ofNat w (2^i)) inp := by
      unfold step
      simp only [show (preCfg w (1+2*i) (BitVec.ofNat w (2^i)) inp).pc=1+2*i from rfl, f0]
      have hv : (BitVec.ofNat w (2^i)).msb = false := by rw [head_room (show i<w by omega)]; simp [Nat.not_le.mpr hw]
      change (if (BitVec.ofNat w (2^i)).msb then _ else _) = _
      rw [hv]
      simp [preCfg,show 1+2*i+1=2+2*i by omega]
    have hb : step (select W big small) ω (preCfg w (2+2*i) (BitVec.ofNat w (2^i)) inp) =
        preCfg w (1+2*(i+1)) (BitVec.ofNat w (2^(i+1))) inp := by
      unfold step
      simp only [show (preCfg w (2+2*i) (BitVec.ofNat w (2^i)) inp).pc = 2+2*i from rfl, f1]
      change (preCfg w (2+2*i) (BitVec.ofNat w (2^i)) inp).assign 0
        (BitVec.ofNat w (2^i) + BitVec.ofNat w (2^i)) = _
      rw [pre_value,BitVec.ofNat_add_ofNat]
      congr 1
      · omega
      · rw [Nat.pow_succ]; congr 1; omega
    exact (ih (by omega)).trans ((SafeReach.one ha (by rfl)).trans (SafeReach.one hb (by rfl)))

private theorem finish_reset {w pc dest : ℕ} {P : Program} (Q : Program) (ω : ℕ → BitVec w)
    (x : BitVec w) (inp : List ℕ) (f0 : P[pc]? = some (.sub 0 0 0))
    (f1 : P[pc+1]? = some (.jmp dest)) :
    SafeReach P ω {0} (preCfg w pc x inp) (liftCfg Q dest {0} (initConfig w inp)) := by
  have hs : step P ω (preCfg w pc x inp) = preCfg w (pc+1) 0 inp := by
    unfold step
    simp only [show (preCfg w pc x inp).pc = pc from rfl, f0]
    change (preCfg w pc x inp).assign 0 (x-x) = _
    rw [BitVec.sub_self,pre_value]
    rfl
  have hj : step P ω (preCfg w (pc+1) 0 inp) = liftCfg Q dest {0} (initConfig w inp) := by
    simp [step,preCfg,initConfig,liftCfg,f1]
  exact (SafeReach.one hs (by rfl)).trans (SafeReach.one hj (by rfl))

/-- Choose the short branch exactly for w ≤ W. Both branches see the untouched headers, the
initial zero memory, an untouched coin cursor, and only register 0 charged. -/
theorem select_startup {W w : ℕ} (big small : Program) (ω : ℕ → BitVec w)
    (hw : 0<w) (inp : List ℕ) :
    if w ≤ W then
      SafeReach (select W big small) ω {0} (initConfig w inp)
        (liftCfg small (smallBase W big) {0} (initConfig w inp))
    else
      SafeReach (select W big small) ω {0} (initConfig w inp)
        (liftCfg big (bigBase W) {0} (initConfig w inp)) := by
  have fboot : (select W big small)[0]? = some (.one 0) :=
    (pre_fetch W big small (pc:=0) (by simp [bigBase])).trans (by simp [preInstr])
  have hboot : step (select W big small) ω (initConfig w inp) = preCfg w 1 1 inp := by
    simp [step,initConfig,preCfg,Config.assign,fboot]
    funext j
    by_cases hj : j=0
    · subst j; simp
    · simp [hj]
  have first := SafeReach.one hboot (R:={0}) (by exact Finset.empty_subset _)
  by_cases hwW : w ≤ W
  · rw [if_pos hwW]
    have hi : w-1<W := by omega
    have hd := doubling big small ω inp (w-1) (show w-1 ≤ min W (w-1) by omega)
    have ht : (select W big small)[1+2*(w-1)]? = some (.bltz 0 (3+2*W)) :=
      (pre_fetch W big small (pc:=1+2*(w-1)) (by dsimp [bigBase]; omega)).trans
        (by simp [preInstr,show 1+2*(w-1)<1+2*W by omega])
    have branch : step (select W big small) ω (preCfg w (1+2*(w-1)) (BitVec.ofNat w (2^(w-1))) inp) =
        preCfg w (3+2*W) (BitVec.ofNat w (2^(w-1))) inp := by
      unfold step
      simp only [show (preCfg w (1+2*(w-1)) (BitVec.ofNat w (2^(w-1))) inp).pc=1+2*(w-1) from rfl, ht]
      change (if (BitVec.ofNat w (2^(w-1))).msb then _ else _) = _
      rw [head_room (show w-1<w by omega)]
      simp [preCfg]
    have f0 : (select W big small)[3+2*W]? = some (.sub 0 0 0) :=
      (pre_fetch W big small (pc:=3+2*W) (by dsimp [bigBase]; omega)).trans (by
        simp only [preInstr]; split_ifs <;> first | rfl | omega)
    have f1 : (select W big small)[3+2*W+1]? = some (.jmp (smallBase W big)) := by
      rw [pre_fetch W big small (by dsimp [bigBase]; omega)]
      simp only [preInstr, if_neg (show 3+2*W+1 ≠ 0 by omega),
        if_neg (show ¬3+2*W+1<1+2*W by omega),
        if_neg (show 3+2*W+1≠1+2*W by omega),
        if_neg (show 3+2*W+1≠2+2*W by omega),
        if_neg (show 3+2*W+1≠3+2*W by omega)]
    exact ((first.trans hd).trans (SafeReach.one branch (by rfl))).trans
      (finish_reset small ω _ inp f0 f1)
  · rw [if_neg hwW]
    have hd := doubling big small ω inp W (show W ≤ min W (w-1) by omega)
    have f0 : (select W big small)[1+2*W]? = some (.sub 0 0 0) :=
      (pre_fetch W big small (pc:=1+2*W) (by dsimp [bigBase]; omega)).trans (by simp [preInstr])
    have f1 : (select W big small)[1+2*W+1]? = some (.jmp (bigBase W)) :=
      (pre_fetch W big small (pc:=1+2*W+1) (by dsimp [bigBase]; omega)).trans (by
        simp [preInstr,show 1+2*W+1=2+2*W by omega])
    exact (first.trans hd).trans (finish_reset big ω _ inp f0 f1)

end ExactPatternStream.Mission11MachineProof

namespace ExactPatternStream.Mission11MachineProof
open DynBrooks

/-- A syntactic bound for instructions whose written addresses are fixed by their code. -/
def WritesWithin (R : Finset ℕ) : Instr → Prop
  | .one i | .read i | .coin i | .load i _ | .add i _ _ | .sub i _ _ | .mul i _ _
  | .udiv i _ _ | .umod i _ _ | .band i _ _ | .bor i _ _ | .bxor i _ _
  | .shl i _ _ | .shr i _ _ => i ∈ R
  | .store _ _ => False
  | .bltz _ _ | .jmp _ | .write _ | .halt => True

theorem step_within {Q : Program} {w : ℕ} (ω : ℕ → BitVec w) {R : Finset ℕ}
    (bound : ∀ I ∈ Q, WritesWithin R I) (c : Config w) (hc : c.written ⊆ R) :
    (step Q ω c).written ⊆ R := by
  cases hf : Q[c.pc]? with
  | none => simpa [step, hf] using hc
  | some I =>
    have hI := bound I (List.mem_of_getElem? hf)
    cases I <;> simp only [step, hf, WritesWithin, Config.assign] at hI ⊢
    all_goals first
      | exact hc
      | exact Finset.insert_subset hI hc
      | exact False.elim hI
      | split <;> exact hc
      | split <;> first | exact hc | exact Finset.insert_subset hI hc

theorem run_within {Q : Program} {w : ℕ} (ω : ℕ → BitVec w) {R : Finset ℕ}
    (bound : ∀ I ∈ Q, WritesWithin R I) (c : Config w) (hc : c.written ⊆ R) (t : ℕ) :
    (run Q ω c t).written ⊆ R := by
  induction t with
  | zero => exact hc
  | succ t ih => rw [run_succ]; exact step_within ω bound _ ih

end ExactPatternStream.Mission11MachineProof

namespace ExactPatternStream.Mission11MachineProof
open DynBrooks

/-- A finite transducer emits an optional Boolean on entry to each state. Its input alphabet
consists of the natural numbers below A. -/
structure Transducer (S : Type) (A : ℕ) where
  start : S
  next : S → Fin A → S
  emit : S → Option Bool

namespace Transducer
variable {S : Type} [Fintype S] {A : ℕ} (D : Transducer S A)

abbrev PC (S : Type) (A : ℕ) := Unit ⊕ S ⊕ S ⊕ (S × Fin A)

private def boot : PC S A := .inl ()
private def enter (s : S) : PC S A := .inr (.inl s)
private def waitAt (s : S) : PC S A := .inr (.inr (.inl s))
private def test (s : S) (x : Fin A) : PC S A := .inr (.inr (.inr (s,x)))

private noncomputable def instr (hA : 0 < A) : PC S A → Fin 3 → Instr
  | .inl _, j =>
    if j = 0 then .one 0 else .jmp (address (enter (A:=A) D.start))
  | .inr (.inl s), j =>
    if j = 0 then
      match D.emit s with
      | some b => .write (if b then 0 else 2)
      | none => .jmp (address (waitAt (A:=A) s))
    else .jmp (address (waitAt (A:=A) s))
  | .inr (.inr (.inl s)), j =>
    if j = 0 then .read 1 else .jmp (address (test s ⟨0,hA⟩))
  | .inr (.inr (.inr (s,x))), j =>
    if j = 0 then .sub 1 1 0
    else if j = 1 then .bltz 1 (address (enter (A:=A) (D.next s x)))
    else .jmp (address (test s ⟨(x.val+1)%A, Nat.mod_lt _ hA⟩))

noncomputable def program (hA : 0 < A) : Program := assemble boot (D.instr hA)

private theorem fetch (hA : 0 < A) (s : PC S A) (j : Fin 3) :
    (D.program hA)[address s + j.val]? = some (D.instr hA s j) :=
  assemble_lookup _ _ _ _

/-- Canonical configurations. Register 0 contains one, register 1 is the input and comparison
register, and all remaining registers are zero. -/
def cfg (w pc : ℕ) (value : BitVec w) (input output : List ℕ) (wr : Finset ℕ) : Config w where
  pc := pc
  mem := fun i => if i=0 then 1 else if i=1 then value else 0
  input := input
  output := output
  coinPos := 0
  written := wr

private theorem assign_one {w pc : ℕ} (x y : BitVec w) (inp out : List ℕ) (wr : Finset ℕ) :
    (cfg w pc x inp out wr).assign 1 y = cfg w (pc+1) y inp out (insert 1 wr) := by
  simp only [cfg, Config.assign, Config.mk.injEq, true_and, and_true]
  funext i
  by_cases h : i=1
  · subst i; simp
  · simp [Function.update_of_ne h, h]

private theorem negative_zero {w : ℕ} (hw : 0 < w) : ((0:BitVec w)-1).msb = true := by
  simpa [BitVec.neg_one_eq_allOnes] using BitVec.msb_allOnes hw

private theorem dec_word {w y : ℕ} (hw : 0 < w) :
    BitVec.ofNat w (y+1) - 1 = BitVec.ofNat w y := by
  rw [BitVec.ofNat_add]
  simp

private theorem msb_false {w x : ℕ} (h : 2*x < 2^w) : (BitVec.ofNat w x).msb = false := by
  apply BitVec.msb_eq_false_iff_two_mul_lt.mpr
  simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show x < 2^w by omega), h]

def emission (o : Option Bool) : List ℕ := o.toList.map (fun b => if b then 1 else 0)

variable {w : ℕ} (ω : ℕ → BitVec w)

private theorem step_jump {Q : Program} {pc dest : ℕ} (h : Q[pc]? = some (.jmp dest))
    (x : BitVec w) (inp out : List ℕ) (wr : Finset ℕ) :
    step Q ω (cfg w pc x inp out wr) = cfg w dest x inp out wr := by
  simp [step, cfg, h]

private theorem step_write {Q : Program} {pc r : ℕ} (h : Q[pc]? = some (.write r))
    (x : BitVec w) (inp out : List ℕ) (wr : Finset ℕ) :
    step Q ω (cfg w pc x inp out wr) =
      cfg w (pc+1) x inp (out ++ [((cfg w pc x inp out wr).mem r).toNat]) wr := by
  simp [step, cfg, h]

private theorem step_decrement {Q : Program} {pc : ℕ} (h : Q[pc]? = some (.sub 1 1 0))
    (x : BitVec w) (inp out : List ℕ) (wr : Finset ℕ) (hw' : 1∈wr) :
    step Q ω (cfg w pc x inp out wr) = cfg w (pc+1) (x-1) inp out wr := by
  unfold step
  simp only [show (cfg w pc x inp out wr).pc = pc from rfl, h]
  change (cfg w pc x inp out wr).assign 1 (x-1) = _
  rw [assign_one, Finset.insert_eq_of_mem hw']

private theorem step_branch {Q : Program} {pc dest : ℕ} (h : Q[pc]? = some (.bltz 1 dest))
    (x : BitVec w) (inp out : List ℕ) (wr : Finset ℕ) :
    step Q ω (cfg w pc x inp out wr) = cfg w (if x.msb then dest else pc+1) x inp out wr := by
  cases hm : x.msb <;> simp [step, cfg, h, hm]

private theorem enter_reaches (hA : 0<A) (hw : 0<w) (s : S) (x : BitVec w)
    (inp out : List ℕ) (wr : Finset ℕ) :
    Reach (D.program hA) ω (cfg w (address (enter (A:=A) s)) x inp out wr)
      (cfg w (address (waitAt (A:=A) s)) x inp (out ++ emission (D.emit s)) wr) := by
  let p := enter (A:=A) s
  let dest := address (waitAt (A:=A) s)
  have f1 : (D.program hA)[address p+1]? = some (.jmp dest) := D.fetch hA p 1
  cases he : D.emit s with
  | none =>
    have f0 : (D.program hA)[address p]? = some (.jmp dest) :=
      (D.fetch hA p 0).trans (by simp [p, dest, instr, enter, he])
    simpa [emission] using Reach.one (step_jump ω f0 x inp out wr)
  | some b =>
    have f0 : (D.program hA)[address p]? = some (.write (if b then 0 else 2)) :=
      (D.fetch hA p 0).trans (by simp [p, instr, enter, he])
    refine ⟨2,?_⟩
    change step _ ω (step _ ω (cfg w (address p) _ _ _ _)) = _
    rw [step_write ω f0, step_jump ω f1]
    cases b <;> simp [cfg, emission, dest, BitVec.toNat_one hw]

private theorem waiting_completed (hA : 0<A) (s : S) (x : BitVec w) (out : List ℕ)
    (wr : Finset ℕ) : IsCompleted (D.program hA)
      (cfg w (address (waitAt (A:=A) s)) x [] out wr) := by
  refine ⟨⟨1,?_⟩,rfl⟩
  simpa [cfg, waitAt, instr] using D.fetch hA (waitAt (A:=A) s) 0

/-- Starting at a test block, y unsuccessful tests precede the branch for x+y. -/
private theorem tests_reach (hA : 0<A) (hw : 0<w) (s : S) (y : ℕ)
    (inp out : List ℕ) (wr : Finset ℕ) (hwr : 1 ∈ wr) :
    ∀ (x : ℕ) (hx : x+y < A), 2*y < 2^w →
    Reach (D.program hA) ω
      (cfg w (address (test (A:=A) s ⟨x,by omega⟩)) (BitVec.ofNat w y) inp out wr)
      (cfg w (address (enter (A:=A) (D.next s ⟨x+y,hx⟩))) (-1) inp out wr) := by
  induction y with
  | zero =>
    intro x hx _
    let ix : Fin A := ⟨x,by omega⟩
    let p := test s ix
    have f0 : (D.program hA)[address p]? = some (.sub 1 1 0) := D.fetch hA p 0
    have f1 : (D.program hA)[address p+1]? = some (.bltz 1 (address (enter (A:=A) (D.next s ix)))) :=
      D.fetch hA p 1
    refine ⟨2,?_⟩
    change step _ ω (step _ ω (cfg w (address p) 0 inp out wr)) = _
    rw [step_decrement ω f0 _ _ _ _ hwr, step_branch ω f1, if_pos (negative_zero hw)]
    simp [ix]
  | succ y ih =>
    intro x hx hy
    let ix : Fin A := ⟨x,by omega⟩
    let p := test s ix
    have hnext : x+1 < A := by omega
    let nx : Fin A := ⟨(x+1)%A, Nat.mod_lt _ hA⟩
    have f0 : (D.program hA)[address p]? = some (.sub 1 1 0) := D.fetch hA p 0
    have f1 : (D.program hA)[address p+1]? = some (.bltz 1 (address (enter (A:=A) (D.next s ix)))) :=
      D.fetch hA p 1
    have f2 : (D.program hA)[address p+2]? = some (.jmp (address (test s nx))) :=
      D.fetch hA p 2
    have hnix : nx = (⟨x+1,hnext⟩ : Fin A) := Fin.ext (Nat.mod_eq_of_lt hnext)
    have hstep : Reach (D.program hA) ω
        (cfg w (address p) (BitVec.ofNat w (y+1)) inp out wr)
        (cfg w (address (test (A:=A) s ⟨x+1,hnext⟩)) (BitVec.ofNat w y) inp out wr) := by
      refine ⟨3,?_⟩
      change step _ ω (step _ ω (step _ ω _)) = _
      rw [step_decrement ω f0 _ _ _ _ hwr, dec_word hw, step_branch ω f1,
          msb_false (w:=w) (x:=y) (by omega)]
      change step _ ω (cfg w (address p+2) _ _ _ _) = _
      rw [step_jump ω f2, hnix]
    apply hstep.trans
    simpa only [Nat.add_right_comm, Nat.add_assoc, Nat.add_comm 1 y] using
      ih (x+1) (by omega) (by omega)

private theorem step_read {Q : Program} {pc : ℕ} (h : Q[pc]? = some (.read 1))
    (x : BitVec w) (a : ℕ) (inp out : List ℕ) (wr : Finset ℕ) :
    step Q ω (cfg w pc x (a::inp) out wr) =
      cfg w (pc+1) (BitVec.ofNat w a) inp out (insert 1 wr) := by
  unfold step
  simp only [show (cfg w pc x (a::inp) out wr).pc = pc from rfl, h]
  change { (cfg w pc x (a::inp) out wr).assign 1 (BitVec.ofNat w a) with input := inp } = _
  rw [assign_one]
  rfl

theorem read_reaches (hA : 0<A) (hw : 0<w) (s : S) (a : Fin A) (hsmall : 2*a.val<2^w)
    (x : BitVec w) (inp out : List ℕ) (wr : Finset ℕ) :
    Reach (D.program hA) ω (cfg w (address (waitAt (A:=A) s)) x (a.val::inp) out wr)
      (cfg w (address (waitAt (A:=A) (D.next s a))) (-1) inp
        (out ++ emission (D.emit (D.next s a))) (insert 1 wr)) := by
  let p := waitAt (A:=A) s
  have f0 : (D.program hA)[address p]? = some (.read 1) := D.fetch hA p 0
  have f1 : (D.program hA)[address p+1]? = some (.jmp (address (test s ⟨0,hA⟩))) := D.fetch hA p 1
  apply (Reach.one (step_read ω f0 x a.val inp out wr)).trans
  apply (Reach.one (step_jump ω f1 _ _ _ _)).trans
  have h := D.tests_reach ω hA hw s a.val inp out (insert 1 wr) (by simp) 0 (by simpa using a.isLt) hsmall
  simp only [Nat.zero_add, Fin.eta] at h
  exact h.trans (D.enter_reaches ω hA hw (D.next s a) _ _ _ _)

theorem boot_reaches (hA : 0<A) (hw : 0<w) (inp : List ℕ) :
    Reach (D.program hA) ω (initConfig w inp)
      (cfg w (address (waitAt (A:=A) D.start)) 0 inp (emission (D.emit D.start)) {0}) := by
  have f0 : (D.program hA)[0]? = some (.jmp (address (boot (S:=S) (A:=A)))) := rfl
  have fb0 : (D.program hA)[address (boot (S:=S) (A:=A))]? = some (.one 0) := D.fetch hA boot 0
  have fb1 : (D.program hA)[address (boot (S:=S) (A:=A))+1]? =
      some (.jmp (address (enter (A:=A) D.start))) := D.fetch hA boot 1
  have init : Reach (D.program hA) ω (initConfig w inp)
      (cfg w (address (enter (A:=A) D.start)) 0 inp [] {0}) := by
    refine ⟨3,?_⟩
    change step _ ω (step _ ω (step _ ω _)) = _
    simp [step, initConfig, cfg, f0, fb0, fb1, Config.assign]
    funext i
    by_cases hi : i=0
    · subst i; simp
    · simp [hi]
  simpa using init.trans (D.enter_reaches ω hA hw D.start 0 inp [] {0})

def outputs (D : Transducer S A) : S → List (Fin A) → List ℕ
  | _, [] => []
  | s, a::xs => emission (D.emit (D.next s a)) ++ outputs D (D.next s a) xs

/-- Process an arbitrary valid list of words with more input already pending. -/
theorem consume (hA : 0<A) (hw : 0<w) (xs : List (Fin A)) :
    ∀ (s : S) (x : BitVec w) (tail out : List ℕ) (wr : Finset ℕ), (∀ a ∈ xs, 2*a.val<2^w) →
    ∃ (z : BitVec w) (wr' : Finset ℕ), wr' ⊆ insert 1 wr ∧
      Reach (D.program hA) ω (cfg w (address (waitAt (A:=A) s)) x (xs.map Fin.val ++ tail) out wr)
        (cfg w (address (waitAt (A:=A) (xs.foldl D.next s))) z tail (out ++ D.outputs s xs) wr') := by
  induction xs with
  | nil =>
    intro s x tail out wr _
    exact ⟨x, wr, Finset.subset_insert 1 wr, by simp [outputs, Reach.refl]⟩
  | cons a xs ih =>
    intro s x tail out wr hfit
    have first := D.read_reaches ω hA hw s a (hfit a (.head _)) x (xs.map Fin.val ++ tail) out wr
    obtain ⟨z,wr',hw',rest⟩ := ih (D.next s a) (-1) tail
      (out ++ emission (D.emit (D.next s a))) (insert 1 wr)
      (fun b hb => hfit b (.tail _ hb))
    exact ⟨z, wr', by simpa using hw', by simpa [outputs, List.append_assoc] using first.trans rest⟩

/-- The blocked-read address for state s. -/
noncomputable def readAddress (s : S) : ℕ := address (waitAt (A:=A) s)

theorem read_completed (hA : 0<A) (s : S) (x : BitVec w) (out : List ℕ) (wr : Finset ℕ) :
    IsCompleted (D.program hA) (cfg w (readAddress (A:=A) s) x [] out wr) :=
  D.waiting_completed hA s x out wr

/-- All code paths, including paths for inputs outside the intended alphabet, write only
registers 0 and 1. -/
theorem registers (hA : 0<A) (I : Instr) (h : I ∈ D.program hA) : WritesWithin {0,1} I := by
  rcases assemble_instr_mem boot (D.instr hA) h with rfl | ⟨s,j,rfl⟩
  · trivial
  · rcases s with s | s | s | ⟨s,x⟩ <;> fin_cases j <;> simp [instr, WritesWithin]
    all_goals cases he : D.emit s <;> simp [he, WritesWithin]


end Transducer
end ExactPatternStream.Mission11MachineProof

namespace ExactPatternStream.Mission11MainProof
open ExactPatternStream

/-- The answer emitted upon reading the final word of a finite input history. The three headers
are n, m and σ. At an answer boundary the first m streamed words are the pattern and the last m
streamed words form the current text window. -/
def historyOutput : List ℕ → Option Bool
  | _ :: m :: _ :: xs =>
    if 1 ≤ m ∧ 2*m ≤ xs.length then some (decide (xs.take m = xs.drop (xs.length-m))) else none
  | _ => none

def prefixInput {σ : ℕ} (P T : List (Fin σ)) (j : ℕ) : List ℕ :=
  [T.length,P.length,σ] ++ (streamWords P T).take j

theorem history_output {σ j : ℕ} (P T : List (Fin σ)) (hm : 1≤P.length)
    (hj : j≤P.length+T.length) :
    historyOutput (prefixInput P T j) =
      if 2*P.length ≤ j then some (decide (EndsAt P T (j-P.length-1))) else none := by
  let enc : Fin σ → ℕ := fun a => a.val+1
  have hwords : streamWords P T = P.map enc ++ T.map enc := by simp [streamWords, enc]
  have hl : ((streamWords P T).take j).length = j := by simp [streamWords, min_eq_left hj]
  simp only [prefixInput, List.cons_append, List.nil_append, historyOutput, hl, hm, true_and]
  split
  · rename_i h
    have hpm : P.length ≤ j := by omega
    have hpm' : P.length ≤ j-P.length := by omega
    have htake : (streamWords P T).take j = P.map enc ++ (T.map enc).take (j-P.length) := by
      rw [hwords, List.take_append]
      simp [Nat.min_eq_right hpm, List.take_of_length_le (show (P.map enc).length ≤ j by simpa)]
    have hpat : ((streamWords P T).take j).take P.length = P.map enc := by
      rw [htake]
      exact List.take_left' (List.length_map enc)
    have hwin : ((streamWords P T).take j).drop (j-P.length) =
        ((T.drop (j-P.length-P.length)).take P.length).map enc := by
      rw [htake, List.drop_append, List.drop_eq_nil_of_le (show (P.map enc).length ≤ j-P.length by simpa)]
      simp only [List.nil_append, List.length_map, List.drop_take, List.map_take, List.map_drop,
        show j-P.length-(j-P.length-P.length)=P.length by omega]
    have he : j-P.length-1+1 = j-P.length := by omega
    have hd : j-P.length-(j-P.length-P.length) = P.length := by omega
    rw [hpat, hwin]
    simp only [EndsAt, he, hpm', true_and, slice, hd]
    have inj : ∀ a b : Fin σ, enc a = enc b → a = b := by
      intro a b hab
      apply Fin.ext
      dsimp [enc] at hab
      omega
    simp only [List.map_inj_right inj]
    exact congrArg some (decide_eq_decide.mpr eq_comm)
  · rfl

end ExactPatternStream.Mission11MainProof

namespace ExactPatternStream.Mission11MainProof
open ExactPatternStream Mission11MachineProof

/-- Every bounded input history is one finite control state. -/
abbrev History (A L : ℕ) := {u : List (Fin A) // u.length ≤ L}

noncomputable instance {A L : ℕ} : Fintype (History A L) :=
  Fintype.ofInjective
    (fun h : History A L => (⟨⟨h.val.length,by omega⟩,⟨h.val,rfl⟩⟩ :
      Σ k : Fin (L+1), List.Vector (Fin A) k.val))
    (by
      intro h k he
      exact Subtype.ext (congrArg (fun s : (Σ k : Fin (L+1), List.Vector (Fin A) k.val) =>
        s.2.toList) he))

def historyDFA (A L : ℕ) : Transducer (History A L) A where
  start := ⟨[],by simp⟩
  next := fun h a => if hl : h.val.length<L then ⟨h.val++[a],by simp; omega⟩ else h
  emit := fun h => historyOutput (h.val.map Fin.val)

theorem history_step {A L : ℕ} (h : History A L) (a : Fin A) (hl : h.val.length<L) :
    ((historyDFA A L).next h a).val = h.val++[a] := by simp [historyDFA,hl]

/-- At each boundary, appending the new answer gives precisely the next prefix of the complete
truth list, with all positions zero-indexed. -/
theorem truth_prefix_succ {σ j : ℕ} (P T : List (Fin σ)) (hm : 1≤P.length)
    (hj : j<P.length+T.length) :
    (truthList P T).take (j+1-2*P.length) ++
      Transducer.emission (historyOutput (prefixInput P T (j+1))) =
      (truthList P T).take ((j+1)+1-2*P.length) := by
  rw [history_output P T hm (by omega)]
  split
  · rename_i hr
    let a := j+1-2*P.length
    have ha : a < T.length+1-P.length := by dsimp [a]; omega
    have hi : P.length-1+a = j+1-P.length-1 := by dsimp [a]; omega
    have he : j+1+1-2*P.length = a+1 := by dsimp [a]; omega
    change (truthList P T).take a ++ _ = _
    rw [he, List.take_add_one]
    congr 1
    simp [truthList, ha, hi, Transducer.emission]
  · rename_i hr
    have h0 : j+1-2*P.length=0 := by omega
    have h1 : j+1+1-2*P.length=0 := by omega
    simp [h0,h1,Transducer.emission]

theorem prefixInput_succ {σ j : ℕ} (P T : List (Fin σ)) (hj : j<P.length+T.length) :
    prefixInput P T (j+1) = prefixInput P T j ++ [(streamWords P T).getD j 0] := by
  have h : j<(streamWords P T).length := by simpa [streamWords] using hj
  unfold prefixInput
  rw [List.take_add_one (i:=j) (l:=streamWords P T), List.getElem?_eq_getElem h]
  simp [List.append_assoc, List.getElem?_eq_getElem h]

theorem prefixInput_length {σ j : ℕ} (P T : List (Fin σ)) (hj : j≤P.length+T.length) :
    (prefixInput P T j).length = 3+j := by simp [prefixInput, streamWords, min_eq_left hj]; omega

end ExactPatternStream.Mission11MainProof

namespace ExactPatternStream.Mission11MainProof
open ExactPatternStream

theorem ell_pos (n : ℕ) : 1 ≤ ell n := le_max_left _ _

theorem ell_mono {m n : ℕ} (h : m≤n) : ell m≤ell n :=
  max_le_max le_rfl (Nat.clog_mono_right 2 (by omega))

theorem lt_pow_ell (n : ℕ) : n < 2^ell n := by
  have h := Nat.le_pow_clog (by decide : 1 < 2) (n+1)
  exact h.trans (Nat.pow_le_pow_right (by decide) (le_max_right _ _))

/-- Two spare units in the word-size constant ensure that all headers and encoded characters
are positive signed words, even for alphabet exponent zero. -/
theorem words_fit_signed {n k cw : ℕ} (hn : 3≤n) (hcw : k+2≤cw) {a : ℕ}
    (ha : a ≤ max n (n^k)) : 2*a < 2^(cw*ell n) := by
  let u := 2^ell n
  have hnu : n<u := lt_pow_ell n
  have hu : 2<u := by omega
  have hmax : max n (n^k) ≤ u^(k+1) := by
    apply max_le
    · exact hnu.le.trans (Nat.le_self_pow (by omega) u)
    · exact (Nat.pow_le_pow_left hnu.le _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  calc
    2*a ≤ 2*u^(k+1) := Nat.mul_le_mul_left _ (ha.trans hmax)
    _ < u*u^(k+1) := Nat.mul_lt_mul_of_pos_right hu (Nat.pow_pos (by omega))
    _ = (2:ℕ)^((k+2)*ell n) := by rw [Nat.mul_comm (k+2), Nat.pow_mul, Nat.pow_succ' (m:=2^ell n) (n:=k+1)]
    _ ≤ 2^(cw*ell n) := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hcw)

theorem one_word_cost : ∃ H : ℕ, ∀ n : ℕ, 3≤n →
    (ell n : ℝ) ≤ H * Real.logb 2 n * Real.logb 2 (Real.logb 2 n) := by
  have h2 : (1:ℝ)<2 := by norm_num
  have h3 : (1:ℝ)<Real.logb 2 3 := by
    rw [← Real.logb_self_eq_one h2]
    apply Real.logb_lt_logb h2 <;> norm_num
  let r := Real.logb 2 (Real.logb 2 3)
  have hr : 0 < r := Real.logb_pos h2 h3
  obtain ⟨H,hH⟩ := exists_nat_ge (2/r)
  refine ⟨H,?_⟩
  intro n hn
  have hlarge : Real.logb 2 3 ≤ Real.logb 2 n :=
    Real.logb_le_logb_of_le h2 (by norm_num) (by exact_mod_cast hn)
  have hlarge' : r ≤ Real.logb 2 (Real.logb 2 n) :=
    Real.logb_le_logb_of_le h2 (by linarith) hlarge
  have hHigh : 2 ≤ (H:ℝ)*r := (div_le_iff₀ hr).mp hH
  have hclog : ell n ≤ Nat.log 2 n + 1 :=
    max_le (by omega) (Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by decide) n))
  have hcast : (ell n : ℝ) ≤ (Nat.log 2 n : ℝ)+1 := by exact_mod_cast hclog
  have hlog : (Nat.log 2 n : ℝ) ≤ Real.logb 2 n := by simpa using Real.natLog_le_logb n 2
  have hl0 : 0 ≤ Real.logb 2 n := by linarith
  calc
    (ell n:ℝ) ≤ 2*Real.logb 2 n := by linarith
    _ ≤ ((H:ℝ)*r)*Real.logb 2 n := mul_le_mul_of_nonneg_right hHigh hl0
    _ = ((H:ℝ)*Real.logb 2 n)*r := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hlarge' (mul_nonneg (by positivity) hl0)

end ExactPatternStream.Mission11MainProof

namespace ExactPatternStream.Mission11MainProof
open ExactPatternStream Mission11MachineProof MeasureTheory
open _root_.ExactPatternStream.Mission11MachineProof.Transducer (cfg readAddress emission)

private theorem bounded_states {σ A L w : ℕ} (P T : List (Fin σ))
    (hm : 1≤P.length) (hA : 0<A) (hw : 0<w) (hL : 3+P.length+T.length≤L)
    (hnA : T.length<A) (hmA : P.length<A) (hσA : σ<A)
    (hnw : 2*T.length<2^w) (hmw : 2*P.length<2^w) (hσw : 2*σ<2^w)
    (ω : ℕ → BitVec w) (j : ℕ) (hj : j≤P.length+T.length) :
    let D := historyDFA A L
    ∃ (s : History A L) (z : BitVec w) (wr : Finset ℕ), s.val.map Fin.val = prefixInput P T j ∧
      wr ⊆ {0,1} ∧
      streamState (D.program hA) P T ω j = some (cfg w (readAddress (A:=A) s) z []
        ((truthList P T).take (j+1-2*P.length)) wr) := by
  let D := historyDFA A L
  dsimp only
  induction j with
  | zero =>
    let xs : List (Fin A) := [⟨T.length,hnA⟩,⟨P.length,hmA⟩,⟨σ,hσA⟩]
    let s := xs.foldl D.next D.start
    have l0 : 0<L := by omega
    have l1 : 1<L := by omega
    have l2 : 2<L := by omega
    have hv : s.val = xs := by simp [s, xs, D, historyDFA, l0, l1, l2]
    have hstart : emission (D.emit D.start) = [] := rfl
    have hout : D.outputs D.start xs = [] := by
      simp [xs, D, historyDFA, Transducer.outputs, emission, historyOutput, l0, l1, l2,
        show ¬2*P.length≤0 by omega]
    have boot := D.boot_reaches ω hA hw [T.length,P.length,σ]
    rw [hstart] at boot
    obtain ⟨z,wr,hr,reach⟩ := D.consume ω hA hw xs D.start 0 [] [] {0} (by
      intro a ha
      simp only [xs, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl|rfl|rfl <;> assumption)
    rw [hout, List.nil_append] at reach
    have start : Reach (D.program hA) ω (startConfig w P T) (cfg w (readAddress (A:=A) s) z [] [] wr) :=
      boot.trans (by simpa [s, xs, Transducer.readAddress] using reach)
    refine ⟨s,z,wr,?_,?_,?_⟩
    · simp [hv,xs,prefixInput]
    · exact hr.trans (by intro b hb; simp at hb ⊢; tauto)
    · change DynBrooks.complete (D.program hA) ω (startConfig w P T) = _
      simpa [show 0+1-2*P.length=0 by omega] using start.complete (D.read_completed hA s z [] wr)
  | succ j ih =>
    have hj' : j < P.length+T.length := by omega
    obtain ⟨s,z,wr,hv,hr,hs⟩ := ih (by omega)
    have hlen1 := congrArg List.length hv
    rw [List.length_map, prefixInput_length P T hj'.le] at hlen1
    have hslen : s.val.length<L := by omega
    let v := (streamWords P T).getD j 0
    have hvσ : v≤σ := by
      have hp : j<(streamWords P T).length := by simpa [streamWords] using hj'
      have hm' : v∈streamWords P T := by
        dsimp [v]
        rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hp]
        exact List.getElem_mem hp
      obtain ⟨a,_,he⟩ := List.mem_map.mp hm'
      exact he ▸ a.isLt
    let a : Fin A := ⟨v,by omega⟩
    let s' := D.next s a
    have hv' : s'.val.map Fin.val = prefixInput P T (j+1) := by
      rw [prefixInput_succ P T hj']
      simp [s', D, history_step _ _ hslen, hv, a, v]
    have hemit : D.emit s' = historyOutput (prefixInput P T (j+1)) := congrArg historyOutput hv'
    have hread := D.read_reaches ω hA hw s a (by dsimp [a]; omega) z []
      ((truthList P T).take (j+1-2*P.length)) wr
    change Reach _ _ _ (cfg w (readAddress (A:=A) s') (-1) [] (_ ++ emission (D.emit s')) _) at hread
    rw [hemit,truth_prefix_succ P T hm hj'] at hread
    refine ⟨s',-1,insert 1 wr,hv', Finset.insert_subset (by simp) hr,?_⟩
    rw [streamState,hs]
    exact hread.complete (D.read_completed hA s' (-1) _ _)

/-- All inputs of bounded text length admit one deterministic RAM program, for any prescribed
word-size multiplier large enough to represent the alphabet. Space is charged at every step. -/
theorem bounded_patterns (N k cw : ℕ) (hcw : k+2≤cw) :
    ∃ (Q : DynBrooks.Program) (K : ℕ), ∀ (σ : ℕ) (P T : List (Fin σ)),
    T.length ≤ N → 1≤P.length → P.length≤T.length → T.length≤2*P.length → 3≤T.length →
    σ≤T.length^k → Guarantee Q cw K σ P T := by
  obtain ⟨H,hH⟩ := one_word_cost
  let A := max N (N^k)+1
  let L := 3+2*N
  have hA : 0<A := Nat.zero_lt_succ _
  let D := historyDFA A L
  let Q := D.program hA
  refine ⟨Q, cw*2*H, ?_⟩
  intro σ P T hN hm hmn _ hn3 hσ
  let n := T.length
  let m := P.length
  let w := cw*ell n
  have hw : 0<w := Nat.mul_pos (by omega) (ell_pos _)
  have hL : 3+m+n≤L := by dsimp [L,m,n]; omega
  have hfit : ∀ a ≤ max n (n^k), 2*a<2^w := fun _ => words_fit_signed hn3 hcw
  have hnA : n<A := Nat.lt_succ_of_le (hN.trans (le_max_left _ _))
  have hmA : m<A := hmn.trans_lt hnA
  have hσA : σ<A := by
    have hpow := Nat.pow_le_pow_left hN k
    dsimp [A]
    omega
  have hnw := hfit n (le_max_left _ _)
  have hmw := hfit m (hmn.trans (le_max_left _ _))
  have hσw := hfit σ (hσ.trans (le_max_right _ _))
  have trace := bounded_states P T hm hA hw hL hnA hmA hσA hnw hmw hσw
  let R : Finset ℕ := {0,1}
  have hregs : ∀ I ∈ Q, WritesWithin R I := D.registers hA
  have hlen : (truthList P T).length = n+1-m := by simp [truthList,n,m]
  have hcost (c : DynBrooks.Config w) (hc : c.written ⊆ R) :
      (spaceBits w c : ℝ) ≤ (↑(cw*2*H) : ℝ)*Real.logb 2 n*Real.logb 2 (Real.logb 2 n) := by
    have hcard : c.written.card ≤ 2 := (Finset.card_le_card hc).trans (by decide)
    dsimp [spaceBits, w]
    push_cast
    calc
      (cw:ℝ) * ell n * c.written.card ≤ (cw:ℝ) * ell n * 2 := by
        gcongr
        exact_mod_cast hcard
      _ = ((cw:ℝ)*2) * ell n := by ring
      _ ≤ ((cw:ℝ)*2) * ((H:ℝ)*Real.logb 2 n*Real.logb 2 (Real.logb 2 n)) :=
        mul_le_mul_of_nonneg_left (hH n hn3) (by positivity)
      _ = _ := by ring
  have hPartial (ω : ℕ → BitVec w) (j : ℕ) (hj : j≤ m+n) :
      ∃ c, streamState Q P T ω j = some c ∧ c.written ⊆ R ∧
        c.output = (truthList P T).take (j+1-2*m) := by
    obtain ⟨s,z,wr,_,hb,hs⟩ := trace ω j hj
    exact ⟨_,hs,hb,rfl⟩
  have ps : IsProbabilityMeasure (DynBrooks.coinMeasure w) := by unfold DynBrooks.coinMeasure; infer_instance
  letI := ps
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro ω t
    exact hcost _ (run_within ω hregs _ (Finset.empty_subset _) t)
  · intro ω j c hj hs t
    obtain ⟨d,hd,hr,_⟩ := hPartial ω j hj.le
    have e := Option.some.inj (hs.symm.trans hd)
    subst d
    exact hcost _ (run_within ω hregs (DynBrooks.feed c [(streamWords P T).getD j 0]) hr t)
  · intro ω j c hj hs
    obtain ⟨d,hd,_,ho⟩ := hPartial ω j hj
    have e := Option.some.inj (hs.symm.trans hd)
    subst d
    rw [ho, List.length_take_of_le]
    rw [hlen]
    dsimp [m,n]
    omega
  · refine ⟨Set.univ, MeasurableSet.univ, ?_, by simpa using le_rfl (a:=(1:ENNReal))⟩
    intro ω _ j hj
    obtain ⟨c,h,_,_⟩ := hPartial ω j hj
    simp [h]
  · intro ω i c hilo hihi hit hs
    have hj : m+i+1≤ m+n := by dsimp [m,n]; omega
    obtain ⟨d,hd,_,ho⟩ := hPartial ω (m+i+1) hj
    have e := Option.some.inj (hs.symm.trans hd)
    subst d
    apply yes_of_prefix P T hm hmn hilo hihi hit (occZ P T) (by rfl) c.output
    · rw [ho, answers_at_occ P T hm hmn]
      apply List.take_prefix
    · rw [ho, List.length_take, hlen]
      dsimp [m,n]
      omega
  · refine ⟨Set.univ, MeasurableSet.univ, ?_, ?_⟩
    · intro ω _
      obtain ⟨c,hs,_,ho⟩ := hPartial ω (m+n) le_rfl
      exact ⟨c,hs,by rw [ho, List.take_of_length_le (by rw [hlen]; dsimp [m,n]; omega)]⟩
    · change ENNReal.ofReal (1-1/Real.logb 2 n) ≤ DynBrooks.coinMeasure w Set.univ
      rw [measure_univ, ← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      have hlog : 0<Real.logb 2 n := Real.logb_pos (by norm_num) (by exact_mod_cast (show 1<n by omega))
      linarith [one_div_pos.mpr hlog]

end ExactPatternStream.Mission11MainProof

namespace ExactPatternStream.Mission11MainProof
open ExactPatternStream Mission11MachineProof MeasureTheory

private theorem prob_mono {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {a : ENNReal} {E F : Set Ω}
    (h : ProbAtLeast μ E a) (hEF : E ⊆ F) : ProbAtLeast μ F a := by
  obtain ⟨A,hA,hs,hμ⟩ := h
  exact ⟨A,hA,hs.trans hEF,hμ⟩

private theorem lift_guarantee {Q P : DynBrooks.Program} {base cw K K' H σ : ℕ}
    (pat txt : List (Fin σ)) (hn3 : 3 ≤ txt.length)
    (hcontains : Contains P Q base)
    (hinit : ∀ ω : ℕ → BitVec (cw*ell txt.length), SafeReach P ω {0} (startConfig _ pat txt)
      (liftCfg Q base {0} (startConfig _ pat txt)))
    (hword : (ell txt.length:ℝ) ≤ H * Real.logb 2 txt.length * Real.logb 2 (Real.logb 2 txt.length))
    (hK : K+cw*H ≤ K') (good : Guarantee Q cw K σ pat txt) : Guarantee P cw K' σ pat txt := by
  let n := txt.length
  let w := cw*ell n
  let g := Real.logb 2 n
  let h := Real.logb 2 g
  have hg : 1<g := by
    dsimp [g]
    rw [← Real.logb_self_eq_one (by norm_num : (1:ℝ)<2)]
    apply Real.logb_lt_logb (by norm_num) (by norm_num)
    exact_mod_cast (show 2<n by exact hn3)
  have hh : 0<h := Real.logb_pos (by norm_num) hg
  have hcost : (w:ℝ) ≤ (cw:ℝ)*H*g*h := by
    dsimp [w]
    push_cast
    calc
      (cw:ℝ)*ell n ≤ cw*(H*g*h) := mul_le_mul_of_nonneg_left hword (by positivity)
      _ = _ := by ring
  have hk (z : ℝ) (hz : z ≤ (K:ℝ)*g*h) : z+w ≤ (K':ℝ)*g*h := by
    have hK' : (K:ℝ) + cw*H ≤ K' := by exact_mod_cast hK
    have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK' (by linarith : 0≤g)) hh.le
    nlinarith
  have early (c : DynBrooks.Config w) (hc : c.written ⊆ {0}) :
      (spaceBits w c : ℝ) ≤ (K':ℝ)*g*h := by
    have hc' : c.written.card ≤ 1 := by simpa using Finset.card_le_card hc
    have h0 : (0:ℝ) ≤ K*g*h := mul_nonneg (mul_nonneg (by positivity) (by linarith)) hh.le
    calc
      (spaceBits w c : ℝ) ≤ w := by exact_mod_cast (by simpa [spaceBits] using Nat.mul_le_mul_left w hc')
      _ ≤ _ := by simpa using hk 0 h0
  have lift (c : DynBrooks.Config w) (hc : (spaceBits w c:ℝ) ≤ K*g*h) :
      (spaceBits w (liftCfg Q base {0} c):ℝ) ≤ K'*g*h := by
    have hc' : (c.written ∪ {0}).card ≤ c.written.card+1 := by
      simpa using Finset.card_union_le c.written {0}
    have hm := Nat.mul_le_mul_left w hc'
    calc
      (spaceBits w (liftCfg Q base {0} c):ℝ) ≤ (spaceBits w c:ℝ) + w := by
        exact_mod_cast (by simpa [spaceBits,liftCfg,Nat.mul_add] using hm)
      _ ≤ _ := hk _ hc
  have sim (ω : ℕ → BitVec w) (j : ℕ) := relocated_stream hcontains {0} ω pat txt (hinit ω).reach j
  obtain ⟨init,space,len,term,yes,truth⟩ := good
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro ω t
    rcases (hinit ω).split_time t with hr | ⟨u,he⟩
    · exact early _ hr
    · rw [he, relocated_run hcontains]
      exact lift _ (init ω u)
  · intro ω j c hj hs t
    obtain ⟨d,hd,rfl⟩ := Option.map_eq_some_iff.mp ((sim ω j).symm.trans hs)
    change (spaceBits w (DynBrooks.run P ω
      (liftCfg Q base {0} (DynBrooks.feed d [(streamWords pat txt).getD j 0])) t):ℝ) ≤ _
    rw [relocated_run hcontains]
    exact lift _ (space ω j d hj hd t)
  · intro ω j c hj hs
    obtain ⟨d,hd,rfl⟩ := Option.map_eq_some_iff.mp ((sim ω j).symm.trans hs)
    exact len ω j d hj hd
  · apply prob_mono term
    intro ω hω j hj
    simpa [sim] using hω j hj
  · intro ω i c hi hin hit hs
    obtain ⟨d,hd,rfl⟩ := Option.map_eq_some_iff.mp ((sim ω _).symm.trans hs)
    exact yes ω i d hi hin hit hd
  · apply prob_mono truth
    rintro ω ⟨d,hd,ho⟩
    exact ⟨liftCfg Q base {0} d,by rw [sim,hd]; rfl,ho⟩

/-- A uniform large-pattern theorem at every polynomial alphabet exponent extends to all
admissible inputs in the *same* RAM model, by a checked deterministic bounded-length fallback. -/
theorem remove_cutoff
    (large : ∀ k : ℕ, ∃ (Q : DynBrooks.Program) (cw K C : ℕ), ∀ (σ : ℕ) (P T : List (Fin σ)),
      C ≤ P.length → 1 ≤ P.length → P.length ≤ T.length → T.length ≤ 2 * P.length →
      3 ≤ T.length → σ ≤ T.length^k → Guarantee Q cw K σ P T) :
    ∀ k : ℕ, ∃ (Q : DynBrooks.Program) (cw K : ℕ), ∀ (σ : ℕ) (P T : List (Fin σ)),
      1 ≤ P.length → P.length ≤ T.length → T.length ≤ 2 * P.length →
      3 ≤ T.length → σ ≤ T.length^k → Guarantee Q cw K σ P T := by
  intro k
  obtain ⟨big,cw,K,C,hbig⟩ := large (k+2)
  have hcw := width_factor big cw K C (k+2) hbig
  let W := cw*ell (2*C)
  let N := 2^W
  obtain ⟨small,J,hsmall⟩ := bounded_patterns N k cw hcw
  obtain ⟨H,hH⟩ := one_word_cost
  refine ⟨select W big small,cw,max K J+cw*H,?_⟩
  intro σ P T hm hmn hn hn3 hσ
  let w := cw*ell T.length
  have hcw0 : 0<cw := by omega
  have hw : 0<w := Nat.mul_pos hcw0 (ell_pos _)
  have hs (ω : ℕ → BitVec w) := select_startup (W:=W) big small ω hw [T.length,P.length,σ]
  by_cases hle : w ≤ W
  · have he : ell T.length ≤ w := Nat.le_mul_of_pos_left _ hcw0
    have hnN : T.length ≤ N :=
      (lt_pow_ell T.length).le.trans (Nat.pow_le_pow_right (by decide) (he.trans hle))
    exact lift_guarantee P T hn3 (contains_small W big small)
      (fun ω => by simpa only [if_pos hle, startConfig, w] using hs ω) (hH _ hn3)
      (Nat.add_le_add_right (le_max_right _ _) _) (hsmall σ P T hnN hm hmn hn hn3 hσ)
  · have hc : C ≤ P.length := by
      by_contra! hc
      have he : ell T.length ≤ ell (2*C) := ell_mono (by omega)
      exact hle (Nat.mul_le_mul_left cw he)
    have hσ' : σ ≤ T.length^(k+2) := hσ.trans (Nat.pow_le_pow_right (by omega) (by omega))
    exact lift_guarantee P T hn3 (contains_big W big small)
      (fun ω => by simpa only [if_neg hle, startConfig, w] using hs ω) (hH _ hn3)
      (Nat.add_le_add_right (le_max_left _ _) _) (hbig σ P T hc hm hmn hn hn3 hσ')

/-- The complete Theorem 1.1 follows from exactly the three numbered paper lemmas cited in
its proof. This dependency reduction has no small-size or machine-dispatch hypothesis. -/
theorem main_of_paper_lemmas (hc : Completeness) (hs : Soundness) (hi : Implementation) :
    ∀ k : ℕ, ∃ (Q : DynBrooks.Program) (cw K : ℕ), ∀ (σ : ℕ) (P T : List (Fin σ)),
      1 ≤ P.length → P.length ≤ T.length → T.length ≤ 2 * P.length →
      3 ≤ T.length → σ ≤ T.length^k → Guarantee Q cw K σ P T :=
  remove_cutoff (large_patterns hc hs hi)

end ExactPatternStream.Mission11MainProof

open ExactPatternStream MeasureTheory

theorem solution : ∀ k : ℕ, ∃ (Q : DynBrooks.Program) (cw K : ℕ),
    ∀ (σ : ℕ) (P T : List (Fin σ)),
    1 ≤ P.length → P.length ≤ T.length → T.length ≤ 2 * P.length → 3 ≤ T.length →
    σ ≤ T.length ^ k →
    let m := P.length
    let n := T.length
    let w := cw * ell n
    let B : ℝ := (K : ℝ) * Real.logb 2 n * Real.logb 2 (Real.logb 2 n)
    (∀ (ω : ℕ → BitVec w) (t : ℕ),
      (spaceBits w (DynBrooks.run Q ω (startConfig w P T) t) : ℝ) ≤ B) ∧
    (∀ (ω : ℕ → BitVec w) (j : ℕ) (c : DynBrooks.Config w), j < m + n →
      streamState Q P T ω j = some c → ∀ t : ℕ,
        (spaceBits w (DynBrooks.run Q ω (DynBrooks.feed c [(streamWords P T).getD j 0]) t) : ℝ) ≤ B) ∧
    (∀ (ω : ℕ → BitVec w) (j : ℕ) (c : DynBrooks.Config w), j ≤ m + n →
      streamState Q P T ω j = some c → c.output.length = (j + 1) - 2 * m) ∧
    ProbAtLeast (DynBrooks.coinMeasure w)
      {ω | ∀ j ≤ m + n, (streamState Q P T ω j).isSome} 1 ∧
    (∀ (ω : ℕ → BitVec w) (i : ℕ) (c : DynBrooks.Config w), m ≤ i + 1 → i < n → EndsAt P T i →
      streamState Q P T ω (m + i + 1) = some c → c.output[i + 1 - m]? = some 1) ∧
    ProbAtLeast (DynBrooks.coinMeasure w)
      {ω | ∃ c, streamState Q P T ω (m + n) = some c ∧ c.output = truthList P T}
      (ENNReal.ofReal (1 - 1 / Real.logb 2 n)) := by
  exact Mission11MainProof.main_of_paper_lemmas
    (fun {_} _ => @ExactPatternStream.lemma_5_2 _ _)
    ExactPatternStream.lemma_8_5 ExactPatternStream.lemma_9_2
