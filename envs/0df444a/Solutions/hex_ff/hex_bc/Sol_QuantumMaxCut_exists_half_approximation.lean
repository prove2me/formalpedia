-- Prove2me | solution 1 for QuantumMaxCut.exists_half_approximation
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-12T01:44:50.11008+00:00
-- url     : https://prove2.me/submissions/d9d644c7-1467-4d82-81ac-3274be5b39fb

import Definitions.hex_5e.hex_b0.Def_QuantumMaxCutApproximationModel
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Theorems.hex_24.hex_ae.Thm_QuantumMaxCutEnergy_weighted_star_energy_upper_bound

/-!
# A uniform half-approximation for Quantum Max-Cut

We generate a matching by exact rational comparisons, prepare a singlet for
each vertex and its own ancilla, and reroute those singlets by disjoint swaps.
The weighted-star inequality is the only external theorem used from Prove2Me.
-/

/- The typed greedy trace, numeric simulation and bounded-fold implementation below
are adapted from marwahaha's Prove2Me submission 67244e7d-d192-417b-88e2-c61305a4815c
(QuantumMaxCutEnergy.exists_half_approximation, Apache-2.0). Here the selected
edges themselves drive a circuit generator. -/

noncomputable section
namespace QuantumMaxCutEnergy.Star
def endpoints {n : ℕ} (e : Edge n) : Finset (Fin n) := {e.val.1, e.val.2}

def remainingEdges {n : ℕ} (e : Edge n) (xs : List (Edge n)) : List (Edge n) :=
  xs.filter (fun f => decide (Disjoint (endpoints e) (endpoints f)))

/-- A trace records the actual choices of a greedy run. It permits any tie rule,
but every recorded choice must be maximum among the current residual edges. -/
inductive GreedyTrace {n : ℕ} (w : Weights n) : List (Edge n) → List (Edge n) → Prop
  | nil : GreedyTrace w [] []
  | cons (xs : List (Edge n)) (e : Edge n) (ys : List (Edge n))
      (he : e ∈ xs) (hmax : ∀ f ∈ xs, (w f : ℝ) ≤ (w e : ℝ))
      (tail : GreedyTrace w (remainingEdges e xs) ys) :
      GreedyTrace w xs (e :: ys)

lemma mem_remainingEdges {n : ℕ} (e f : Edge n) (xs : List (Edge n)) :
    f ∈ remainingEdges e xs ↔ f ∈ xs ∧ Disjoint (endpoints e) (endpoints f) := by
  simp [remainingEdges]

lemma remainingEdges_length_lt {n : ℕ} (e : Edge n) (xs : List (Edge n))
    (he : e ∈ xs) : (remainingEdges e xs).length < xs.length := by
  apply List.length_filter_lt_length_iff_exists.mpr
  refine ⟨e, he, ?_⟩
  have hnot : ¬Disjoint (endpoints e) (endpoints e) := by
    intro h
    have hi : e.val.1 ∈ endpoints e := by simp [endpoints]
    exact Finset.disjoint_left.mp h hi hi
  simpa only [decide_eq_true_eq] using hnot

def greedyLoop {n : ℕ} (choose : List (Edge n) → Option (Edge n)) :
    ℕ → List (Edge n) → List (Edge n)
  | 0, _ => []
  | k + 1, xs => match choose xs with
    | none => []
    | some e => e :: greedyLoop choose k (remainingEdges e xs)

lemma greedyLoop_of_none {n : ℕ} (choose : List (Edge n) → Option (Edge n))
    (k : ℕ) (xs : List (Edge n)) (h : choose xs = none) :
    greedyLoop choose k xs = [] := by
  cases k <;> simp [greedyLoop, h]

theorem greedyLoop_trace {n : ℕ} (w : Weights n)
    (choose : List (Edge n) → Option (Edge n))
    (hnone : ∀ xs, choose xs = none → xs = [])
    (hchoose : ∀ xs e, choose xs = some e →
      e ∈ xs ∧ ∀ f ∈ xs, (w f : ℝ) ≤ (w e : ℝ))
    (k : ℕ) (xs : List (Edge n)) (hlen : xs.length ≤ k) :
    GreedyTrace w xs (greedyLoop choose k xs) := by
  induction k generalizing xs with
  | zero =>
    have hx : xs = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hlen)
    subst xs
    exact GreedyTrace.nil
  | succ k ih =>
    cases hsel : choose xs with
    | none =>
      have hx := hnone xs hsel
      subst xs
      simpa [greedyLoop, hsel] using (GreedyTrace.nil (w := w))
    | some e =>
      obtain ⟨he, hmax⟩ := hchoose xs e hsel
      have hlt := remainingEdges_length_lt e xs he
      simp only [greedyLoop, hsel]
      exact GreedyTrace.cons xs e _ he hmax (ih _ (by omega))

def typedStep {n : ℕ} {γ : Type*} (choose : List (Edge n) → Option (Edge n))
    (s : List (Edge n) × List (Edge n)) (_ : γ) : List (Edge n) × List (Edge n) :=
  match choose s.1 with
  | none => s
  | some e => (remainingEdges e s.1, e :: s.2)

lemma typedStep_fold_output {n : ℕ} {γ : Type*}
    (choose : List (Edge n) → Option (Edge n)) (fuel : List γ)
    (xs acc : List (Edge n)) :
    (fuel.foldl (typedStep choose) (xs, acc)).2.reverse =
      acc.reverse ++ greedyLoop choose fuel.length xs := by
  induction fuel generalizing xs acc with
  | nil => simp [greedyLoop]
  | cons u fuel ih =>
    simp only [List.foldl_cons, List.length_cons]
    cases hsel : choose xs with
    | none =>
      simp only [typedStep, hsel]
      rw [ih]
      simp only [greedyLoop_of_none choose _ xs hsel, List.append_nil]
    | some e =>
      simp only [typedStep, hsel]
      rw [ih]
      simp [greedyLoop, hsel, List.append_assoc]

end QuantumMaxCutEnergy.Star

end

noncomputable section
namespace QuantumMaxCutEnergy.Star

abbrev RawEdge := (ℕ × ℕ) × ℚ

def edgeCode {n : ℕ} (w : Weights n) (e : Edge n) : RawEdge :=
  ((e.val.1.val, e.val.2.val), (w e : ℚ))

def rawDisjoint (b e : RawEdge) : Bool :=
  !(decide (e.1.1 = b.1.1)) && !(decide (e.1.1 = b.1.2)) &&
    !(decide (e.1.2 = b.1.1)) && !(decide (e.1.2 = b.1.2))

def rawRemaining (b : RawEdge) (xs : List RawEdge) : List RawEdge :=
  xs.filter (rawDisjoint b)

def rawStep (best : List RawEdge → RawEdge)
    (s : List RawEdge × List RawEdge) (_ : RawEdge) : List RawEdge × List RawEdge :=
  if s.1.isEmpty then s else
    let b := best s.1
    (rawRemaining b s.1, b :: s.2)

def rawMatching (best : List RawEdge → RawEdge) (xs : List RawEdge) : List RawEdge :=
  (xs.foldl (rawStep best) (xs, [])).2.reverse

lemma rawDisjoint_iff (b e : RawEdge) : rawDisjoint b e = true ↔
    e.1.1 ≠ b.1.1 ∧ e.1.1 ≠ b.1.2 ∧ e.1.2 ≠ b.1.1 ∧ e.1.2 ≠ b.1.2 := by
  simp [rawDisjoint, and_assoc]

variable (best : List RawEdge → RawEdge)
variable (hmem : ∀ xs : List RawEdge, xs ≠ [] → best xs ∈ xs)

def typedChoice {n : ℕ} (w : Weights n) (xs : List (Edge n)) (h : xs ≠ []) : Edge n :=
  Classical.choose (List.mem_map.mp
    (hmem (xs.map (edgeCode w)) (by simpa using h)))

lemma typedChoice_spec {n : ℕ} (w : Weights n) (xs : List (Edge n)) (h : xs ≠ []) :
    typedChoice best hmem w xs h ∈ xs ∧
      edgeCode w (typedChoice best hmem w xs h) = best (xs.map (edgeCode w)) := by
  exact Classical.choose_spec (List.mem_map.mp
    (hmem (xs.map (edgeCode w)) (by simpa using h)))

def codeSelector {n : ℕ} (w : Weights n) (xs : List (Edge n)) : Option (Edge n) :=
  if h : xs = [] then none else some (typedChoice best hmem w xs h)

lemma codeSelector_none {n : ℕ} (w : Weights n) (xs : List (Edge n))
    (h : codeSelector best hmem w xs = none) : xs = [] := by
  by_cases hx : xs = []
  · exact hx
  · simp [codeSelector, hx] at h

lemma codeSelector_spec {n : ℕ} (w : Weights n) (xs : List (Edge n)) (e : Edge n)
    (h : codeSelector best hmem w xs = some e) :
    e ∈ xs ∧ edgeCode w e = best (xs.map (edgeCode w)) := by
  by_cases hx : xs = []
  · simp [codeSelector, hx] at h
  · simp only [codeSelector, dif_neg hx, Option.some.injEq] at h
    subst e
    exact typedChoice_spec best hmem w xs hx

lemma codeSelector_max {n : ℕ} (w : Weights n)
    (hmax : ∀ xs : List RawEdge, ∀ e ∈ xs, e.2 ≤ (best xs).2)
    (xs : List (Edge n)) (e : Edge n)
    (h : codeSelector best hmem w xs = some e) :
    e ∈ xs ∧ ∀ f ∈ xs, (w f : ℝ) ≤ (w e : ℝ) := by
  have hs := codeSelector_spec best hmem w xs e h
  refine ⟨hs.1, ?_⟩
  intro f hf
  have hb := hmax (xs.map (edgeCode w)) (edgeCode w f)
    (List.mem_map.mpr ⟨f, hf, rfl⟩)
  rw [← hs.2] at hb
  change (w f : ℚ) ≤ (w e : ℚ) at hb
  exact_mod_cast hb

lemma rawDisjoint_edgeCode {n : ℕ} (w : Weights n) (e f : Edge n) :
    rawDisjoint (edgeCode w e) (edgeCode w f) =
      decide (Disjoint (endpoints e) (endpoints f)) := by
  apply Bool.eq_iff_iff.mpr
  rw [rawDisjoint_iff]
  simp [edgeCode, endpoints, Fin.ext_iff,
    ne_comm, and_left_comm, and_assoc]

lemma rawRemaining_map {n : ℕ} (w : Weights n) (e : Edge n) (xs : List (Edge n)) :
    rawRemaining (edgeCode w e) (xs.map (edgeCode w)) =
      (remainingEdges e xs).map (edgeCode w) := by
  simp only [rawRemaining, remainingEdges, List.filter_map]
  congr 1
  apply List.filter_congr
  intro f hf
  exact rawDisjoint_edgeCode w e f

def codeState {n : ℕ} (w : Weights n) (s : List (Edge n) × List (Edge n)) :
    List RawEdge × List RawEdge := (s.1.map (edgeCode w), s.2.map (edgeCode w))

lemma rawStep_codeState {n : ℕ} (w : Weights n)
    (s : List (Edge n) × List (Edge n)) (u : Edge n) :
    rawStep best (codeState w s) (edgeCode w u) =
      codeState w (typedStep (codeSelector best hmem w) s u) := by
  rcases s with ⟨xs, acc⟩
  by_cases hx : xs = []
  · subst xs
    simp [rawStep, codeState, typedStep, codeSelector]
  · have hs := typedChoice_spec best hmem w xs hx
    have hi : (xs.map (edgeCode w)).isEmpty = false := by
      cases xs with
      | nil => contradiction
      | cons x xs => rfl
    simp only [rawStep, codeState, hi, Bool.false_eq_true, if_false,
      typedStep, codeSelector, dif_neg hx]
    rw [← hs.2, rawRemaining_map]
    rfl

lemma rawFold_codeState {n : ℕ} (w : Weights n) (fuel : List (Edge n))
    (s : List (Edge n) × List (Edge n)) :
    (fuel.map (edgeCode w)).foldl (rawStep best) (codeState w s) =
      codeState w (fuel.foldl (typedStep (codeSelector best hmem w)) s) := by
  induction fuel generalizing s with
  | nil => rfl
  | cons u fuel ih =>
    simp only [List.map_cons, List.foldl_cons]
    rw [rawStep_codeState best hmem w s u, ih]

include hmem in
/-- The numeric implementation selects exactly the encoding of a typed greedy
trace, so its specific tie choices inherit the matching and price guarantees. -/
theorem rawMatching_has_trace {n : ℕ} (w : Weights n)
    (hmax : ∀ xs : List RawEdge, ∀ e ∈ xs, e.2 ≤ (best xs).2)
    (xs : List (Edge n)) :
    ∃ selected : List (Edge n), GreedyTrace w xs selected ∧
      rawMatching best (xs.map (edgeCode w)) = selected.map (edgeCode w) := by
  let choose := codeSelector best hmem w
  let selected := greedyLoop choose xs.length xs
  refine ⟨selected, ?_, ?_⟩
  · apply greedyLoop_trace w choose
    · exact codeSelector_none best hmem w
    · exact codeSelector_max best hmem w hmax
    · exact le_rfl
  · unfold rawMatching
    change ((xs.map (edgeCode w)).foldl (rawStep best) (codeState w (xs, []))).2.reverse = _
    rw [rawFold_codeState best hmem w xs (xs, [])]
    simp only [codeState]
    rw [← List.map_reverse, typedStep_fold_output]
    rfl

end QuantumMaxCutEnergy.Star

end

noncomputable section

namespace QMCNumericRuntime.Greedy

open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open OAI.MetricKMedian.Binary.Automatic.Poly
open Polynomial

abbrev NumericEdge := (ℕ × ℕ) × ℚ

def defaultEdge : NumericEdge := ((0, 0), 0)

def edgeEncoding : NumericEdge → List Bool :=
  encodePair (encodePair Nat.bits Nat.bits) Ratio.encode

def listEncoding : List NumericEdge → List Bool := encodeList edgeEncoding

def pick (a b : NumericEdge) : NumericEdge := if a.2 < b.2 then b else a

def best (xs : List NumericEdge) : NumericEdge :=
  xs.tail.foldl pick (xs.head?.getD defaultEdge)

def disjoint (b e : NumericEdge) : Bool :=
  !(decide (e.1.1 = b.1.1)) && !(decide (e.1.1 = b.1.2)) &&
    !(decide (e.1.2 = b.1.1)) && !(decide (e.1.2 = b.1.2))

def remaining (b : NumericEdge) (xs : List NumericEdge) : List NumericEdge :=
  xs.filter (disjoint b)

abbrev State := List NumericEdge × List NumericEdge

def stateEncoding : State → List Bool := encodePair listEncoding listEncoding

def step (s : State) (_ : NumericEdge) : State :=
  if s.1.isEmpty then s else
    let b := best s.1
    (remaining b s.1, b :: s.2)

def runState (xs : List NumericEdge) : State := xs.foldl step (xs, [])

def matching (xs : List NumericEdge) : List NumericEdge := (runState xs).2.reverse

lemma pick_eq_or (a b : NumericEdge) : pick a b = a ∨ pick a b = b := by
  unfold pick
  split_ifs <;> simp

lemma le_pick_left (a b : NumericEdge) : a.2 ≤ (pick a b).2 := by
  unfold pick
  split_ifs with h
  · exact h.le
  · exact le_rfl

lemma le_pick_right (a b : NumericEdge) : b.2 ≤ (pick a b).2 := by
  unfold pick
  split_ifs with h
  · exact le_rfl
  · exact le_of_not_gt h

lemma fold_pick_mem (xs : List NumericEdge) (a : NumericEdge) :
    xs.foldl pick a ∈ a :: xs := by
  induction xs generalizing a with
  | nil => simp
  | cons b xs ih =>
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp (ih (pick a b)) with he | hm
      · rw [he]
        rcases pick_eq_or a b with ha | hb
        · simp [ha]
        · simp [hb]
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)

lemma fold_pick_max (xs : List NumericEdge) (a : NumericEdge) :
    a.2 ≤ (xs.foldl pick a).2 ∧
      ∀ e ∈ xs, e.2 ≤ (xs.foldl pick a).2 := by
  induction xs generalizing a with
  | nil => simp
  | cons b xs ih =>
      have h := ih (pick a b)
      constructor
      · exact (le_pick_left a b).trans h.1
      · intro e he
        rcases List.mem_cons.mp he with he | hm
        · rw [he]
          exact (le_pick_right a b).trans h.1
        · exact h.2 e hm

theorem best_mem (xs : List NumericEdge) (hne : xs ≠ []) : best xs ∈ xs := by
  cases xs with
  | nil => exact (hne rfl).elim
  | cons a xs => simpa only [best, List.tail_cons, List.head?_cons, Option.getD_some]
      using fold_pick_mem xs a

theorem best_max (xs : List NumericEdge) (e : NumericEdge) (he : e ∈ xs) :
    e.2 ≤ (best xs).2 := by
  cases xs with
  | nil => simp at he
  | cons a xs =>
      simp only [best, List.tail_cons, List.head?_cons, Option.getD_some]
      rcases List.mem_cons.mp he with he | hm
      · rw [he]
        exact (fold_pick_max xs a).1
      · exact (fold_pick_max xs a).2 e hm

@[simp] lemma disjoint_self (e : NumericEdge) : disjoint e e = false := by
  simp [disjoint]

theorem disjoint_iff (b e : NumericEdge) : disjoint b e = true ↔
    e.1.1 ≠ b.1.1 ∧ e.1.1 ≠ b.1.2 ∧ e.1.2 ≠ b.1.1 ∧ e.1.2 ≠ b.1.2 := by
  simp [disjoint, and_assoc]

theorem mem_remaining (b e : NumericEdge) (xs : List NumericEdge) :
    e ∈ remaining b xs ↔ e ∈ xs ∧ disjoint b e = true := by
  simp [remaining]

theorem remaining_sublist (b : NumericEdge) (xs : List NumericEdge) :
    List.Sublist (remaining b xs) xs := List.filter_sublist

lemma remaining_length_lt (xs : List NumericEdge) (hne : xs ≠ []) :
    (remaining (best xs) xs).length < xs.length := by
  apply List.length_filter_lt_length_iff_exists.mpr
  exact ⟨best xs, best_mem xs hne, by simp⟩

lemma filter_encoding_bound (p : NumericEdge → Bool) (xs : List NumericEdge) :
    (listEncoding (xs.filter p)).length ≤ (listEncoding xs).length := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
      cases h : p e <;>
        simp [h, listEncoding, EncodedList.cons_length] at * <;> omega

lemma remaining_encoding_bound (b : NumericEdge) (xs : List NumericEdge) :
    (listEncoding (remaining b xs)).length ≤ (listEncoding xs).length :=
  filter_encoding_bound (disjoint b) xs

@[fun_prop] theorem pick_poly : Poly (fun x : NumericEdge × NumericEdge => pick x.1 x.2) := by
  unfold pick
  fun_prop

noncomputable def pickFoldProgram :
    PolyProgram (encodePair listEncoding edgeEncoding) edgeEncoding
      (fun x : List NumericEdge × NumericEdge => x.1.foldl pick x.2) :=
  pick_poly.program.listFoldLinear defaultEdge 1 (by
    intro b a
    change (edgeEncoding (pick b a)).length ≤
      (edgeEncoding b).length + 1 * (2 * (edgeEncoding a).length + 1)
    unfold pick
    split_ifs <;> omega)

@[fun_prop] theorem pickFold_poly :
    Poly (fun x : List NumericEdge × NumericEdge => x.1.foldl pick x.2) :=
  ⟨pickFoldProgram⟩

@[fun_prop] theorem best_poly : Poly best := by
  unfold best
  exact Poly.comp pickFold_poly (Poly.pair Poly.list_tail (Poly.list_head defaultEdge))

@[fun_prop] theorem disjoint_poly :
    Poly (fun x : NumericEdge × NumericEdge => disjoint x.1 x.2) := by
  unfold disjoint
  fun_prop

@[fun_prop] theorem remaining_poly :
    Poly (fun x : NumericEdge × List NumericEdge => remaining x.1 x.2) := by
  unfold remaining
  fun_prop

@[fun_prop] theorem step_poly :
    Poly (fun x : State × NumericEdge => step x.1 x.2) := by
  unfold step
  fun_prop

noncomputable def bestProgram : PolyProgram listEncoding edgeEncoding best := best_poly.program

noncomputable def bestBound : Polynomial ℕ := bestProgram.sizeBound

lemma best_encoding_bound (xs : List NumericEdge) :
    (edgeEncoding (best xs)).length ≤ bestBound.eval (listEncoding xs).length :=
  bestProgram.length_bound xs

lemma step_encoding_bounds (s : State) (e : NumericEdge) :
    (listEncoding (step s e).1).length ≤ (listEncoding s.1).length ∧
    (listEncoding (step s e).2).length ≤
      (listEncoding s.2).length + 2 * bestBound.eval (listEncoding s.1).length + 1 := by
  unfold step
  split_ifs
  · exact ⟨le_rfl, by omega⟩
  · constructor
    · exact remaining_encoding_bound _ _
    · have hb := best_encoding_bound s.1
      change (encodeList edgeEncoding (best s.1 :: s.2)).length ≤ _
      rw [EncodedList.cons_length]
      change (edgeEncoding (best s.1)).length ≤
        bestBound.eval (encodeList edgeEncoding s.1).length at hb
      change 2 * (edgeEncoding (best s.1)).length + 1 +
          (encodeList edgeEncoding s.2).length ≤
        (encodeList edgeEncoding s.2).length +
          2 * bestBound.eval (encodeList edgeEncoding s.1).length + 1
      omega

lemma fold_encoding_bounds (fuel : List NumericEdge) (remaining chosen : List NumericEdge) :
    (listEncoding (fuel.foldl step (remaining, chosen)).1).length ≤
        (listEncoding remaining).length ∧
    (listEncoding (fuel.foldl step (remaining, chosen)).2).length ≤
      (listEncoding chosen).length +
        fuel.length * (2 * bestBound.eval (listEncoding remaining).length + 1) := by
  induction fuel generalizing remaining chosen with
  | nil => simp only [List.foldl_nil, List.length_nil, zero_mul, add_zero, le_refl, and_self]
  | cons e fuel ih =>
      let s := step (remaining, chosen) e
      have hs := step_encoding_bounds (remaining, chosen) e
      have hi := ih s.1 s.2
      have hp := polynomial_eval_mono bestBound hs.1
      constructor
      · simpa only [List.foldl_cons, s] using hi.1.trans hs.1
      · have hm :
            fuel.length * (2 * bestBound.eval (listEncoding s.1).length + 1) ≤
              fuel.length * (2 * bestBound.eval (listEncoding remaining).length + 1) :=
          Nat.mul_le_mul_left _ (by simpa only [s] using
            (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hp) 1))
        change (listEncoding (fuel.foldl step (s.1, s.2)).2).length ≤ _
        simp only [List.length_cons]
        have hs' : (listEncoding s.2).length ≤
            (listEncoding chosen).length +
              2 * bestBound.eval (listEncoding remaining).length + 1 := hs.2
        nlinarith [hi.2]

lemma stateEncoding_length (s : State) :
    (stateEncoding s).length =
      2 * (listEncoding s.1).length + 1 + (listEncoding s.2).length := by
  simp only [stateEncoding, encodePair_length]

noncomputable def foldBound : Polynomial ℕ := X + X * (2 * bestBound + 1)

lemma fold_state_bound (as : List NumericEdge) (b : State)
    (pre suf : List NumericEdge) (he : as = pre ++ suf) :
    (stateEncoding (pre.foldl step b)).length ≤
      foldBound.eval (encodePair listEncoding stateEncoding (as, b)).length := by
  let N := (encodePair listEncoding stateEncoding (as, b)).length
  have hb : (stateEncoding b).length ≤ N := by
    simp only [N, encodePair_length]
    omega
  have hrem : (listEncoding b.1).length ≤ N := by
    rw [stateEncoding_length] at hb
    omega
  have hpre : pre.length ≤ N := by
    have hp : pre.length ≤ as.length := by rw [he, List.length_append]; omega
    have ha := EncodedList.length_le edgeEncoding as
    change as.length ≤ (listEncoding as).length at ha
    have hc : (listEncoding as).length ≤ N := by
      simp only [N, encodePair_length]
      omega
    omega
  have hf :
      (listEncoding (pre.foldl step b).1).length ≤ (listEncoding b.1).length ∧
      (listEncoding (pre.foldl step b).2).length ≤
        (listEncoding b.2).length +
          pre.length * (2 * bestBound.eval (listEncoding b.1).length + 1) := by
    simpa only [Prod.eta] using fold_encoding_bounds pre b.1 b.2
  have hgrowth : (stateEncoding (pre.foldl step b)).length ≤
      (stateEncoding b).length +
        pre.length * (2 * bestBound.eval (listEncoding b.1).length + 1) := by
    rw [stateEncoding_length, stateEncoding_length]
    omega
  have hp := polynomial_eval_mono bestBound hrem
  have hm : pre.length * (2 * bestBound.eval (listEncoding b.1).length + 1) ≤
      N * (2 * bestBound.eval N + 1) :=
    Nat.mul_le_mul hpre (by omega)
  change _ ≤ foldBound.eval N
  simp only [foldBound, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one]
  omega

noncomputable def foldProgram :
    PolyProgram (encodePair listEncoding stateEncoding) stateEncoding
      (fun x : List NumericEdge × State => x.1.foldl step x.2) :=
  step_poly.program.listFold defaultEdge foldBound fold_state_bound

@[fun_prop] theorem fold_poly :
    Poly (fun x : List NumericEdge × State => x.1.foldl step x.2) := ⟨foldProgram⟩

@[fun_prop] theorem runState_poly : Poly runState := by
  unfold runState
  have hs : Poly (fun xs : List NumericEdge => (xs, (xs, ([] : List NumericEdge)))) :=
    Poly.pair Poly.identity (Poly.pair Poly.identity
      (OAI.MetricKMedian.Binary.Automatic.Poly.const
        (α := List NumericEdge) (β := List NumericEdge) ([] : List NumericEdge)))
  exact Poly.comp fold_poly hs

@[fun_prop] theorem matching_reverse_poly :
    Poly (List.reverse : List NumericEdge → List NumericEdge) :=
  ⟨PolyProgram.listReverse edgeEncoding defaultEdge⟩

@[fun_prop] theorem matching_poly : Poly matching := by
  unfold matching
  fun_prop

noncomputable def matchingProgram : PolyProgram listEncoding listEncoding matching :=
  matching_poly.program

noncomputable def matchingCertificate :
    Turing.TM2ComputableInPolyTime listEncoding listEncoding matching := matchingProgram.stock

end QMCNumericRuntime.Greedy

end

noncomputable section
namespace QMCNumericRuntime
open QuantumMaxCutEnergy
open QuantumMaxCutEnergy.Star

lemma matching_eq_rawMatching (xs : List NumericEdge) :
    Greedy.matching xs = rawMatching Greedy.best xs := rfl

theorem matching_has_typed_trace (G : Input) :
    ∃ selected : List (Edge G.n),
      GreedyTrace G.weights (graphEdgeList G.n) selected ∧
        Greedy.matching (inputEdges G) = selected.map (numericEdge G) := by
  obtain ⟨selected, htrace, hmap⟩ := rawMatching_has_trace Greedy.best Greedy.best_mem
    G.weights Greedy.best_max (graphEdgeList G.n)
  refine ⟨selected, htrace, ?_⟩
  exact hmap

end QMCNumericRuntime
end

namespace QuantumMaxCutEnergy.Star

theorem GreedyTrace.properties {n : ℕ} {w : Weights n} {xs L : List (Edge n)}
    (h : GreedyTrace w xs L) :
    (∀ f ∈ L, f ∈ xs) ∧
    L.Pairwise (fun e f => e.val.1 ≠ f.val.1 ∧ e.val.1 ≠ f.val.2 ∧
      e.val.2 ≠ f.val.1 ∧ e.val.2 ≠ f.val.2) ∧
    ∀ e ∈ xs, ∃ f ∈ L, (e.val.1 = f.val.1 ∨ e.val.1 = f.val.2 ∨
      e.val.2 = f.val.1 ∨ e.val.2 = f.val.2) ∧ (w e : ℝ) ≤ (w f : ℝ) := by
  induction h with
  | nil => simp
  | cons xs e ys he hmax ht ih =>
    obtain ⟨hsub, hpair, hcover⟩ := ih
    refine ⟨?_, List.pairwise_cons.mpr ⟨?_, hpair⟩, ?_⟩
    · intro f hf
      rcases List.mem_cons.mp hf with rfl | hf
      · exact he
      · exact ((mem_remainingEdges e f xs).mp (hsub f hf)).1
    · intro f hf
      have hd := ((mem_remainingEdges e f xs).mp (hsub f hf)).2
      simpa [endpoints, and_assoc] using hd.symm
    · intro f hf
      by_cases hd : Disjoint (endpoints e) (endpoints f)
      · obtain ⟨g, hg, hfg⟩ := hcover f ((mem_remainingEdges e f xs).mpr ⟨hf, hd⟩)
        exact ⟨g, List.mem_cons_of_mem _ hg, hfg⟩
      · refine ⟨e, List.mem_cons_self, ?_, hmax _ hf⟩
        simp [endpoints] at hd
        grind

end QuantumMaxCutEnergy.Star

open scoped BigOperators
namespace QuantumMaxCut

/-- Every positive edge can be charged to one endpoint of a selected edge.
The selected edges need not be disjoint for this upper bound. -/
theorem star_bound {n : ℕ} (w : Weights n) (L : List (Edge n))
    (hcover : ∀ e : Edge n, (w e : ℝ) > 0 → ∃ f ∈ L,
      (e.val.1 = f.val.1 ∨ e.val.1 = f.val.2 ∨ e.val.2 = f.val.1 ∨ e.val.2 = f.val.2) ∧
      (w e : ℝ) ≤ (3 / 2 : ℝ) * (w f : ℝ))
    (ψ : Wave n) (hψ : squaredNorm ψ = 1) :
    energy w (Function.Embedding.refl _) ψ ≤ (∑ e, (w e : ℝ)) + 3 * ∑ e ∈ L.toFinset, (w e : ℝ) := by
  classical
  let D (e : Edge n) := (w e : ℝ) / 2 * (∑ x, Complex.normSq
    (ψ x - ψ (x ∘ Equiv.swap e.val.1 e.val.2))) - (w e : ℝ)
  let P (c : Fin n) (M : ℝ) (e : Edge n) :=
    (e.val.1 = c ∨ e.val.2 = c) ∧ (w e : ℝ) ≤ M ∧ 0 < D e
  let charge (c : Fin n) (M : ℝ) (e : Edge n) := if P c M e then D e else 0
  have hn (c : Fin n) (M : ℝ) (e : Edge n) : 0 ≤ charge c M e := by
    unfold charge
    split
    · next h => exact h.2.2.le
    · exact le_rfl
  have hstar (c : Fin n) (M : ℝ) (hM : 0 ≤ M) : (∑ e, charge c M e) ≤ M := by
    let s := Finset.univ.filter (P c M)
    let other (e : Edge n) := if e.val.1 = c then e.val.2 else e.val.1
    have hp (e : Edge n) (he : e ∈ s) : P c M e := (Finset.mem_filter.mp he).2
    have ho (e : Edge n) (he : e ∈ s) :
        (e.val.1 = c ∧ other e = e.val.2) ∨ (e.val.2 = c ∧ other e = e.val.1) := by
      rcases (hp e he).1 with h | h
      · exact .inl ⟨h, if_pos h⟩
      · exact .inr ⟨h, if_neg (e.property.ne.trans_eq h)⟩
    have hinj : Set.InjOn other ↑s := by
      intro e he f hf hef
      have he' : e.val.1 < e.val.2 := e.property
      have hf' : f.val.1 < f.val.2 := f.property
      apply Subtype.ext
      apply Prod.ext
      · rcases ho e he with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;>
          rcases ho f hf with ⟨h3,h4⟩ | ⟨h3,h4⟩ <;> omega
      · rcases ho e he with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;>
          rcases ho f hf with ⟨h3,h4⟩ | ⟨h3,h4⟩ <;> omega
    let u (i : Fin n) := if h : i ∈ s.image other then
        (w (Finset.mem_image.mp h).choose : ℝ) else 0
    have hu (e : Edge n) (he : e ∈ s) : u (other e) = (w e : ℝ) := by
      have h : other e ∈ s.image other := Finset.mem_image_of_mem other he
      have hh := (Finset.mem_image.mp h).choose_spec
      unfold u
      rw [dif_pos h, hinj hh.1 he hh.2]
    have hc : c ∉ s.image other := by
      intro h
      obtain ⟨e, he, hce⟩ := Finset.mem_image.mp h
      have he' : e.val.1 < e.val.2 := e.property
      rcases ho e he with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> omega
    have hpos : ∀ i ∈ s.image other, 0 ≤ u i := by
      intro i hi
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hi
      rw [hu e he]
      positivity
    have hle : ∀ i ∈ s.image other, u i ≤ M := by
      intro i hi
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hi
      rw [hu e he]
      exact (hp e he).2.1
    have hb := QuantumMaxCutEnergy.weighted_star_energy_upper_bound
      c (s.image other) u ψ M hc hpos hM hle hψ
    unfold charge
    rw [← Finset.sum_filter]
    calc
      ∑ e ∈ s, D e = ∑ i ∈ s.image other, (u i / 2 * (∑ x, Complex.normSq
          (ψ x - ψ (x ∘ Equiv.swap c i))) - u i) := by
        rw [Finset.sum_image hinj]
        refine Finset.sum_congr rfl ?_
        intro e he
        have hs : Equiv.swap c (other e) = Equiv.swap e.val.1 e.val.2 := by
          rcases ho e he with ⟨h1,h2⟩ | ⟨h1,h2⟩
          · rw [h1,h2]
          · rw [h1,h2,Equiv.swap_comm]
        rw [hu e he, hs]
      _ ≤ M := by
        rw [Finset.sum_sub_distrib, sub_le_iff_le_add, add_comm]
        exact hb
  let B (f : Edge n) := (3 / 2 : ℝ) * (w f : ℝ)
  let cost (f e : Edge n) := charge f.val.1 (B f) e + charge f.val.2 (B f) e
  have hcost (f e : Edge n) : 0 ≤ cost f e := add_nonneg (hn _ _ _) (hn _ _ _)
  have hsum (e : Edge n) : D e ≤ ∑ f ∈ L.toFinset, cost f e := by
    by_cases hd : 0 < D e
    · have hw : (w e : ℝ) > 0 := by
        by_contra! h
        have h' : (w e : ℝ) = 0 := le_antisymm h (by positivity)
        simp [D,h'] at hd
      obtain ⟨f, hf, hshare, hle⟩ := hcover e hw
      refine le_trans ?_ (Finset.single_le_sum (f := fun f => cost f e)
        (fun f _ => hcost f e) (List.mem_toFinset.mpr hf))
      have h1 (h : e.val.1 = f.val.1 ∨ e.val.2 = f.val.1) : D e ≤ cost f e := by
        refine le_add_of_le_of_nonneg ?_ (hn _ _ _)
        exact le_of_eq (if_pos (show P f.val.1 (B f) e from ⟨h, hle, hd⟩)).symm
      have h2 (h : e.val.1 = f.val.2 ∨ e.val.2 = f.val.2) : D e ≤ cost f e := by
        refine le_add_of_nonneg_of_le (hn _ _ _) ?_
        exact le_of_eq (if_pos (show P f.val.2 (B f) e from ⟨h, hle, hd⟩)).symm
      rcases hshare with h | h | h | h
      · exact h1 (.inl h)
      · exact h2 (.inl h)
      · exact h1 (.inr h)
      · exact h2 (.inr h)
    · exact le_trans (le_of_not_gt hd) (Finset.sum_nonneg (fun f _ => hcost f e))
  rw [add_comm, ← sub_le_iff_le_add]
  unfold energy
  rw [← Finset.sum_sub_distrib]
  change (∑ e, D e) ≤ _
  calc
    _ ≤ ∑ e, ∑ f ∈ L.toFinset, cost f e := Finset.sum_le_sum (fun e _ => hsum e)
    _ = ∑ f ∈ L.toFinset, ∑ e, cost f e := Finset.sum_comm
    _ ≤ _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum ?_
      intro f _
      unfold cost
      rw [Finset.sum_add_distrib]
      have hB : 0 ≤ B f := by unfold B; positivity
      refine le_trans (add_le_add (hstar _ _ hB) (hstar _ _ hB)) ?_
      unfold B
      exact le_of_eq (by ring)

end QuantumMaxCut

noncomputable section
open scoped BigOperators
namespace QuantumMaxCut.Singlet

def Anti {m : ℕ} (ψ : Wave m) (a b : Fin m) : Prop :=
  ∀ x, ψ (x ∘ Equiv.swap a b) = -ψ x

theorem pair_energy {m : ℕ} (ψ : Wave m) (hn : squaredNorm ψ = 1) (a b : Fin m)
    (h : Anti ψ a b) :
    (∑ x, Complex.normSq (ψ x - ψ (x ∘ Equiv.swap a b))) = 4 := by
  have he (x : Basis m) : Complex.normSq (ψ x - ψ (x ∘ Equiv.swap a b)) =
      4 * Complex.normSq (ψ x) := by
    rw [h x, sub_neg_eq_add]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im]
    ring
  simp_rw [he]
  rw [← Finset.mul_sum, ← squaredNorm, hn, mul_one]

private lemma same_swap {m : ℕ} (x : Basis m) (a b : Fin m) (h : x a = x b) :
    x ∘ Equiv.swap a b = x := by
  funext k
  by_cases hka : k = a
  · subst k
    simp [h]
  by_cases hkb : k = b
  · subst k
    simp [h]
  simp [Equiv.swap_apply_def, hka, hkb]

lemma Anti.zero_of_eq {m : ℕ} {ψ : Wave m} {a b : Fin m} (h : Anti ψ a b)
    (x : Basis m) (hx : x a = x b) : ψ x = 0 := by
  have he := h x
  rw [same_swap x a b hx] at he
  have hf : (2 : ℂ) * ψ x = 0 := by
    rw [two_mul, ← eq_neg_iff_add_eq_zero]
    exact he
  exact (mul_eq_zero.mp hf).resolve_left two_ne_zero

private def reindex {m : ℕ} (a b : Fin m) : Basis m ≃ Basis m where
  toFun x := x ∘ Equiv.swap a b
  invFun x := x ∘ Equiv.swap a b
  left_inv x := by funext i; simp [Function.comp_def]
  right_inv x := by funext i; simp [Function.comp_def]

theorem cross_energy {m : ℕ} (ψ : Wave m) (hn : squaredNorm ψ = 1) (a b c : Fin m)
    (h : Anti ψ a b) (hac : a ≠ c) (hbc : b ≠ c) :
    (∑ x, Complex.normSq (ψ x - ψ (x ∘ Equiv.swap a c))) = 1 := by
  let f : Basis m → ℝ := fun x => if x a = x c then 0 else Complex.normSq (ψ x)
  have re (i : Fin m) : (∑ x, f (x ∘ Equiv.swap a i)) = ∑ x, f x :=
    (reindex a i).sum_comp f
  have other (i j k : Bool) (hij : i ≠ j) (hik : i ≠ k) : k = j := by
    cases i <;> cases j <;> cases k <;> simp_all
  have step (x : Basis m) : Complex.normSq (ψ x - ψ (x ∘ Equiv.swap a c)) =
      f x + f (x ∘ Equiv.swap a c) := by
    by_cases hx : x a = x c
    · rw [same_swap x a c hx]
      simp [f, hx]
    have h1 : f x = Complex.normSq (ψ x) := if_neg hx
    have h2 : f (x ∘ Equiv.swap a c) = Complex.normSq (ψ (x ∘ Equiv.swap a c)) := by
      exact if_neg (by simpa using Ne.symm hx)
    rw [h1, h2]
    by_cases hy : x a = x b
    · simp [h.zero_of_eq x hy]
    have hba : b ≠ a := fun e => hy (congrArg x e.symm)
    have hw : (x ∘ Equiv.swap a c) a = (x ∘ Equiv.swap a c) b := by
      simpa only [Function.comp_apply, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne hba hbc] using other _ _ _ hy hx
    simp [h.zero_of_eq _ hw]
  have splitMass (x : Basis m) : f x + f (x ∘ Equiv.swap a b) = Complex.normSq (ψ x) := by
    dsimp only [f]
    rw [h x, Complex.normSq_neg]
    simp only [Function.comp_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne (Ne.symm hac) (Ne.symm hbc)]
    by_cases hx : x a = x b
    · simp [h.zero_of_eq x hx]
    by_cases hy : x a = x c
    · simp [← hy, Ne.symm hx]
    · rw [if_neg hy, if_pos (other _ _ _ hx hy).symm, add_zero]
  calc
    _ = ∑ x, (f x + f (x ∘ Equiv.swap a c)) := Finset.sum_congr rfl (fun x _ => step x)
    _ = ∑ x, (f x + f (x ∘ Equiv.swap a b)) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, re c, re b]
    _ = squaredNorm ψ := Finset.sum_congr rfl (fun x _ => splitMass x)
    _ = 1 := hn

end QuantumMaxCut.Singlet
end

noncomputable section
open scoped BigOperators
namespace QuantumMaxCut.Singlet

def left {n : ℕ} (i : Fin n) : Fin (n + n) := i.castAdd n
def right {n : ℕ} (i : Fin n) : Fin (n + n) := i.natAdd n

lemma left_ne_right {n : ℕ} (i j : Fin n) : left i ≠ right j := by
  intro h
  have hh := congrArg Fin.val h
  simp only [left, right, Fin.val_castAdd, Fin.val_natAdd] at hh
  omega

lemma right_ne_left {n : ℕ} (i j : Fin n) : right i ≠ left j :=
  Ne.symm (left_ne_right j i)

def pairGates {n : ℕ} (i : Fin n) : List (Gate (n + n)) :=
  let a := left i
  let b := right i
  [.h a, .cx a b (left_ne_right i i), .t a, .t a, .t a, .t a,
    .h b, .t b, .t b, .t b, .t b, .h b]

def swapGates {n : ℕ} (e : Edge n) : List (Gate (n + n)) :=
  let i := e.val.1
  let j := e.val.2
  [.cx (right i) (left j) (right_ne_left i j),
    .cx (left j) (right i) (left_ne_right j i),
    .cx (right i) (left j) (right_ne_left i j)]

def circuit {n : ℕ} (L : List (Edge n)) : Circuit :=
  ⟨n + n, (List.finRange n).flatMap pairGates ++ L.flatMap swapGates⟩

@[simp] lemma left_eq_left {n : ℕ} {i j : Fin n} : left i = left j ↔ i = j := by
  simp [left, Fin.ext_iff]

@[simp] lemma right_eq_right {n : ℕ} {i j : Fin n} : right i = right j ↔ i = j := by
  simp [right, Fin.ext_iff]

def run {m : ℕ} (g : List (Gate m)) (ψ : Wave m) : Wave m :=
  g.foldl (fun ψ gate => applyGate gate ψ) ψ

lemma run_append {m : ℕ} (g k : List (Gate m)) (ψ : Wave m) :
    run (g ++ k) ψ = run k (run g ψ) := List.foldl_append

def sign (b : Bool) : ℂ := if b then -1 else 1

lemma phase {m : ℕ} (i : Fin m) (ψ : Wave m) (x : Basis m) :
    run [.t i, .t i, .t i, .t i] ψ x = sign (x i) * ψ x := by
  have hr : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hz : (Real.sqrt 2 : ℂ) ≠ 0 := by
    intro h
    rw [h] at hr
    norm_num at hr
  have hp : ((1 + Complex.I) / (Real.sqrt 2 : ℂ)) ^ 2 = Complex.I := by
    rw [div_pow, hr, add_sq, Complex.I_sq]
    ring
  simp only [run, List.foldl_cons, List.foldl_nil, applyGate, sign]
  cases x i
  · simp
  · simp only [if_true]
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc]
    rw [show ∀ z : ℂ, z * z * z * z = z^2 * z^2 from by intro z; ring, hp, Complex.I_mul_I]

lemma flip {m : ℕ} (i : Fin m) (ψ : Wave m) (x : Basis m) :
    run [.h i, .t i, .t i, .t i, .t i, .h i] ψ x =
      ψ (Function.update x i (!(x i))) := by
  change applyGate (.h i) (run [.t i, .t i, .t i, .t i] (applyGate (.h i) ψ)) x = _
  simp only [applyGate, phase, Function.update_self, Function.update_idem]
  have hr : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hz : (Real.sqrt 2 : ℂ) ≠ 0 := by
    intro h
    rw [h] at hr
    norm_num at hr
  cases x i <;> simp [sign] <;> field_simp <;> rw [hr] <;> ring

lemma pair_action {n : ℕ} (i : Fin n) (ψ : Wave (n+n)) (x : Basis (n+n)) :
    run (pairGates i) ψ x =
    sign (x (left i)) *
      (ψ (Function.update
        (Function.update x (right i) (if x (left i) then x (right i) else !(x (right i))))
        (left i) false) +
        sign (x (left i)) * ψ (Function.update
        (Function.update x (right i) (if x (left i) then x (right i) else !(x (right i))))
        (left i) true)) / (Real.sqrt 2 : ℂ) := by
  let a := left i
  let b := right i
  change run [.h b, .t b, .t b, .t b, .t b, .h b] (run [.t a, .t a, .t a, .t a]
    (applyGate (.cx a b (left_ne_right i i)) (applyGate (.h a) ψ))) x = _
  rw [flip, phase]
  simp only [a, b, applyGate, Function.update_self, Function.update_of_ne
    (left_ne_right i i), Bool.not_not, Function.update_idem, sign, mul_div_assoc']

def condition {n : ℕ} (S : Finset (Fin n)) (x : Basis (n + n)) : Prop :=
  ∀ j, if j ∈ S then x (left j) ≠ x (right j)
    else x (left j) = false ∧ x (right j) = false

def fac {n : ℕ} (x : Basis (n+n)) (i : Fin n) : ℂ :=
  sign (x (left i)) / (Real.sqrt 2 : ℂ)

def partialState {n : ℕ} (S : Finset (Fin n)) : Wave (n + n) := by
  classical
  exact fun x => if condition S x then ∏ i ∈ S, fac x i else 0

def back {n : ℕ} (i : Fin n) (x : Basis (n+n)) (b : Bool) : Basis (n+n) :=
  Function.update
    (Function.update x (right i) (if x (left i) then x (right i) else !(x (right i))))
    (left i) b

lemma condition_step {n : ℕ} (S : Finset (Fin n)) (i : Fin n) (hi : i ∉ S)
    (x : Basis (n + n)) :
    condition S (back i x false) ↔ condition (insert i S) x := by
  unfold condition
  apply forall_congr'
  intro j
  by_cases hji : j = i
  · subst j
    simp only [back, hi, if_false, Function.update_self, true_and,
      Finset.mem_insert_self, if_true, Function.update_of_ne (right_ne_left i i)]
    cases x (left i) <;> cases x (right i) <;> decide
  · have hL : left j ≠ left i := by simpa using hji
    have hR : right j ≠ right i := by simpa using hji
    simp [back, hji, hL, hR, Function.update_of_ne, left_ne_right, right_ne_left]

lemma pair_step {n : ℕ} (S : Finset (Fin n)) (i : Fin n) (hi : i ∉ S) :
    run (pairGates i) (partialState S) = partialState (insert i S) := by
  classical
  funext x
  rw [pair_action]
  have hfalse : ¬condition S (back i x true) := by
    intro h
    have := h i
    simp [hi, back] at this
  have hprod : ∏ j ∈ S, fac (back i x false) j = ∏ j ∈ S, fac x j := by
    apply Finset.prod_congr rfl
    intro j hj
    have hji : j ≠ i := fun h => hi (h ▸ hj)
    have hL : left j ≠ left i := by simpa using hji
    simp [fac, back, Function.update_of_ne, hL, left_ne_right]
  change sign (x (left i)) *
    (partialState S (back i x false) +
      sign (x (left i)) * partialState S (back i x true)) / _ = _
  simp only [partialState, hfalse, if_false, mul_zero, add_zero, condition_step S i hi,
    hprod, Finset.prod_insert hi]
  split_ifs <;> simp [fac]
  ring

lemma partialState_empty {n : ℕ} :
    partialState (∅ : Finset (Fin n)) =
      (fun x => if x = (fun _ => false) then (1 : ℂ) else 0) := by
  funext x
  have hc : condition (∅ : Finset (Fin n)) x ↔ x = (fun _ => false) := by
    constructor
    · intro h
      have hh : ∀ j, x (left j) = false ∧ x (right j) = false := by
        simpa [condition] using h
      funext k
      exact Fin.addCases (fun i => (hh i).1) (fun i => (hh i).2) k
    · rintro rfl
      simp [condition]
  simp only [partialState, hc, Finset.prod_empty]

lemma fold_pairs {n : ℕ} (l : List (Fin n)) (hn : l.Nodup)
    (S : Finset (Fin n)) (hs : ∀ i ∈ l, i ∉ S) :
    run (l.flatMap pairGates) (partialState S) = partialState (S ∪ l.toFinset) := by
  induction l generalizing S with
  | nil => simp [run]
  | cons i l ih =>
      simp only [List.nodup_cons] at hn
      rw [List.flatMap_cons, run_append, pair_step S i (hs i (by simp))]
      have hs' : ∀ j ∈ l, j ∉ insert i S := by
        intro j hj
        simp only [Finset.mem_insert, not_or]
        constructor
        · rintro rfl
          exact hn.1 hj
        · exact hs j (by simp [hj])
      rw [ih hn.2 (insert i S) hs']
      congr 1
      ext j
      simp

lemma circuit_state {n : ℕ} (L : List (Edge n)) :
    (circuit L).state = run (L.flatMap swapGates) (partialState Finset.univ) := by
  change run ((List.finRange n).flatMap pairGates ++ L.flatMap swapGates)
    (fun x => if x = (fun _ => false) then 1 else 0) = _
  rw [← partialState_empty, run_append,
    fold_pairs (List.finRange n) (List.nodup_finRange n) ∅ (by simp)]
  have hl : (List.finRange n).toFinset = Finset.univ := by ext i; simp
  rw [hl, Finset.empty_union]

lemma norm_fac {n : ℕ} (x : Basis (n+n)) (i : Fin n) :
    Complex.normSq (fac x i) = 1 / 2 := by
  have hs : Complex.normSq (Real.sqrt 2 : ℂ) = 2 := by
    rw [Complex.normSq_ofReal]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  simp only [fac, div_eq_mul_inv, map_mul, Complex.normSq_inv, hs]
  cases x (left i) <;> simp [sign]

lemma norm_base (n : ℕ) :
    squaredNorm (partialState (Finset.univ : Finset (Fin n))) = 1 := by
  classical
  have hp (b a : Basis n) : condition Finset.univ (Fin.append b a) ↔ a = (fun j => !(b j)) := by
    simp only [condition, Finset.mem_univ, if_true, left, right, Fin.append_left, Fin.append_right]
    rw [funext_iff]
    apply forall_congr'
    intro j
    cases b j <;> cases a j <;> decide
  have hnorm (b a : Basis n) :
      Complex.normSq (partialState Finset.univ (Fin.append b a)) =
      if a = (fun j => !(b j)) then (1 / 2 : ℝ)^n else 0 := by
    simp only [partialState, hp, apply_ite Complex.normSq, map_prod, norm_fac,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, map_zero]
  unfold squaredNorm
  rw [← (Fin.appendEquiv n n).sum_comp]
  change (∑ ba : Basis n × Basis n,
    Complex.normSq (partialState Finset.univ (Fin.append ba.1 ba.2))) = _
  rw [Fintype.sum_prod_type]
  simp_rw [hnorm]
  have hb : Fintype.card (Basis n) = 2 ^ n := by simp [Basis]
  simp [hb]

lemma anti_base {n : ℕ} (i : Fin n) : Anti (partialState Finset.univ) (left i) (right i) := by
  classical
  intro x
  have hc : condition Finset.univ (x ∘ Equiv.swap (left i) (right i)) ↔ condition Finset.univ x := by
    simp only [condition, Function.comp_apply, Finset.mem_univ, if_true]
    apply forall_congr'
    intro j
    by_cases hji : j = i
    · subst j
      simp [ne_comm]
    · have hl : left j ≠ left i := by simpa using hji
      have hr : right j ≠ right i := by simpa using hji
      rw [Equiv.swap_apply_of_ne_of_ne hl (left_ne_right j i),
        Equiv.swap_apply_of_ne_of_ne (right_ne_left j i) hr]
  simp only [partialState, hc]
  split_ifs with h
  · have hfac : fac (x ∘ Equiv.swap (left i) (right i)) i = -fac x i := by
      have hi : x (left i) ≠ x (right i) := by simpa using h i
      simp only [fac, Function.comp_apply, Equiv.swap_apply_left]
      cases ha : x (left i) <;> cases hb : x (right i) <;>
        simp [ha, hb, sign, div_eq_mul_inv] at hi ⊢
    have heq : ∏ j ∈ Finset.univ.erase i, fac (x ∘ Equiv.swap (left i) (right i)) j =
        ∏ j ∈ Finset.univ.erase i, fac x j := by
      apply Finset.prod_congr rfl
      intro j hj
      have hl : left j ≠ left i := by simpa using (Finset.mem_erase.mp hj).1
      simp only [fac, Function.comp_apply,
        Equiv.swap_apply_of_ne_of_ne hl (left_ne_right j i)]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ (fac x) (Finset.mem_univ i), hfac, heq, neg_mul]
  · simp

lemma swap_action {m : ℕ} (a b : Fin m) (hab : a ≠ b) (ψ : Wave m) (x : Basis m) :
    run [.cx a b hab, .cx b a hab.symm, .cx a b hab] ψ x = ψ (x ∘ Equiv.swap a b) := by
  simp only [run, List.foldl_cons, List.foldl_nil, applyGate]
  congr 1
  funext i
  by_cases hia : i = a
  · subst i
    simp only [Function.update_of_ne hab, Function.update_of_ne hab.symm,
      Function.update_self, Function.comp_apply, Equiv.swap_apply_left]
    cases x a <;> cases x b <;> decide
  by_cases hib : i = b
  · subst i
    simp only [Function.update_of_ne hab, Function.update_of_ne hab.symm,
      Function.update_self, Function.comp_apply, Equiv.swap_apply_right]
    cases x a <;> cases x b <;> decide
  simp only [Function.update_of_ne hia, Function.update_of_ne hib, Function.comp_apply,
    Equiv.swap_apply_of_ne_of_ne hia hib]

def perm {n : ℕ} (e : Edge n) := Equiv.swap (right e.val.1) (left e.val.2)

lemma swapGates_action {n : ℕ} (e : Edge n) (ψ : Wave (n+n)) :
    run (swapGates e) ψ = fun x => ψ (x ∘ perm e) :=
  funext fun x => swap_action _ _ (right_ne_left _ _) ψ x

lemma swapGates_norm {n : ℕ} (e : Edge n) (ψ : Wave (n+n)) :
    squaredNorm (run (swapGates e) ψ) = squaredNorm ψ := by
  let p : Basis (n+n) ≃ Basis (n+n) := {
    toFun x := x ∘ perm e
    invFun x := x ∘ perm e
    left_inv := by intro x; funext i; simp [Function.comp_def, perm]
    right_inv := by intro x; funext i; simp [Function.comp_def, perm] }
  rw [swapGates_action]
  exact p.sum_comp (fun x => Complex.normSq (ψ x))

lemma swaps_norm {n : ℕ} (L : List (Edge n)) (ψ : Wave (n+n)) :
    squaredNorm (run (L.flatMap swapGates) ψ) = squaredNorm ψ := by
  induction L generalizing ψ with
  | nil => rfl
  | cons e L ih => rw [List.flatMap_cons, run_append, ih, swapGates_norm]

lemma Anti.move {n : ℕ} {ψ : Wave (n+n)} {a b : Fin (n+n)} (h : Anti ψ a b) (e : Edge n) :
    Anti (run (swapGates e) ψ) (perm e a) (perm e b) := by
  rw [swapGates_action]
  intro x
  have he : (x ∘ Equiv.swap (perm e a) (perm e b)) ∘ (perm e) =
      (x ∘ perm e) ∘ Equiv.swap a b := by
    funext i
    simp only [Function.comp_apply, (perm e).injective.swap_apply]
  exact (congrArg ψ he).trans (h (x ∘ perm e))

lemma Anti.fixed {n : ℕ} {ψ : Wave (n+n)} {a b : Fin (n+n)} (h : Anti ψ a b)
    (L : List (Edge n)) (hf : ∀ e ∈ L, perm e a = a ∧ perm e b = b) :
    Anti (run (L.flatMap swapGates) ψ) a b := by
  induction L generalizing ψ with
  | nil => exact h
  | cons e L ih =>
    rw [List.flatMap_cons, run_append]
    apply ih _ (fun f hf' => hf f (List.mem_cons_of_mem _ hf'))
    obtain ⟨ha,hb⟩ := hf e List.mem_cons_self
    simpa only [ha,hb] using h.move e

lemma perm_left {n : ℕ} (e : Edge n) (i : Fin n) (h : i ≠ e.val.2) :
    perm e (left i) = left i :=
  Equiv.swap_apply_of_ne_of_ne (left_ne_right _ _) (by simpa using h)

lemma perm_right {n : ℕ} (e : Edge n) (i : Fin n) (h : i ≠ e.val.1) :
    perm e (right i) = right i :=
  Equiv.swap_apply_of_ne_of_ne (by simpa using h) (right_ne_left _ _)

def separated {n : ℕ} (e f : Edge n) : Prop :=
  e.val.1 ≠ f.val.1 ∧ e.val.1 ≠ f.val.2 ∧ e.val.2 ≠ f.val.1 ∧ e.val.2 ≠ f.val.2

lemma matched {n : ℕ} (L : List (Edge n)) (hd : L.Pairwise separated)
    (e : Edge n) (he : e ∈ L) :
    Anti (circuit L).state (left e.val.1) (left e.val.2) := by
  obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp he
  obtain ⟨_,het,hst⟩ := List.pairwise_append.mp hd
  rw [circuit_state, List.flatMap_append, List.flatMap_cons, run_append, run_append]
  have hs := (anti_base e.val.1).fixed s (by
    intro f hf
    have hh := hst f hf e List.mem_cons_self
    exact ⟨perm_left _ _ hh.2.2.1.symm, perm_right _ _ hh.1.symm⟩)
  have h := hs.move e
  have hr : perm e (right e.val.1) = left e.val.2 := Equiv.swap_apply_left _ _
  rw [perm_left e _ e.property.ne, hr] at h
  apply h.fixed
  intro f hf
  have hh := (List.pairwise_cons.mp het).1 f hf
  exact ⟨perm_left _ _ hh.2.1, perm_left _ _ hh.2.2.2⟩

lemma Anti.symm {m : ℕ} {a b : Fin m} {ψ : Wave m} (h : Anti ψ a b) : Anti ψ b a := by
  intro x
  rw [Equiv.swap_comm]
  exact h x

lemma unmatched {n : ℕ} (L : List (Edge n)) (hd : L.Pairwise separated)
    (e : Edge n) (he : e ∉ L) :
    ∃ b, Anti (circuit L).state (left e.val.1) b ∧ b ≠ left e.val.2 := by
  by_cases h : ∃ f ∈ L, e.val.1 = f.val.1 ∨ e.val.1 = f.val.2
  · obtain ⟨f,hf,hf'⟩ := h
    have ha := matched L hd f hf
    rcases hf' with h1 | h2
    · rw [h1]
      refine ⟨left f.val.2, ha, ?_⟩
      intro h2
      have hef : e = f := Subtype.ext (Prod.ext h1 (left_eq_left.mp h2).symm)
      exact he (hef.symm ▸ hf)
    · rw [h2]
      refine ⟨left f.val.1, ?_, ?_⟩
      · exact ha.symm
      · intro h1
        have h1' := left_eq_left.mp h1
        have ht := e.property
        rw [h2, ← h1'] at ht
        exact (not_lt_of_ge f.property.le) ht
  · refine ⟨right e.val.1, ?_, right_ne_left _ _⟩
    rw [circuit_state]
    apply (anti_base e.val.1).fixed
    intro f hf
    exact ⟨perm_left _ _ (fun hi => h ⟨f,hf,.inr hi⟩),
      perm_right _ _ (fun hi => h ⟨f,hf,.inl hi⟩)⟩
theorem energy_circuit {n : ℕ} (w : Weights n) (L : List (Edge n))
    (hd : L.Pairwise (fun e f => e.val.1 ≠ f.val.1 ∧ e.val.1 ≠ f.val.2 ∧
      e.val.2 ≠ f.val.1 ∧ e.val.2 ≠ f.val.2)) :
    (∑ e, (w e : ℝ)) / 2 + (3 / 2 : ℝ) * ∑ e ∈ L.toFinset, (w e : ℝ) =
    energy w (Fin.castLEEmb (show n ≤ (circuit L).qubits from Nat.le_add_right n n))
      (circuit L).state := by
  have hn : @squaredNorm (n+n) (circuit L).state = 1 := by
    rw [circuit_state, swaps_norm, norm_base]
  have hs : (∑ e ∈ L.toFinset, (w e : ℝ)) =
      ∑ e, if e ∈ L then (w e : ℝ) else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext e
    simp
  unfold energy
  rw [hs, div_eq_mul_inv (∑ e, (w e : ℝ)), Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  rw [← div_eq_mul_inv]
  let ψ : Wave (n+n) := (circuit L).state
  change (w e : ℝ) / 2 + 3 / 2 * (if e ∈ L then (w e : ℝ) else 0) =
    (w e : ℝ) / 2 * ∑ x, Complex.normSq (ψ x -
      ψ (x ∘ Equiv.swap (left e.val.1) (left e.val.2)))
  split_ifs with he
  · rw [pair_energy ψ hn _ _ (matched L hd e he)]
    ring
  · obtain ⟨b,ha,hb⟩ := unmatched L hd e he
    have hne : left e.val.1 ≠ left e.val.2 := by simpa using e.property.ne
    rw [cross_energy ψ hn _ _ _ ha hne hb]
    ring

end QuantumMaxCut.Singlet
end

noncomputable section
namespace QuantumMaxCut.Generator
open Singlet QMCNumericRuntime
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open OAI.MetricKMedian.Binary.Automatic.Poly

/-- Bound unary expansion by the available register, even on malformed strings. -/
def wire (vs : List ℕ) (i : ℕ) : List Bool :=
  ((vs ++ vs).take i).map (fun _ => true) ++ [false]

def block (a b : List Bool) : List Bool :=
  ([false, false] ++ a) ++ ([true, false] ++ a ++ b) ++
  ([false, true] ++ a) ++ ([false, true] ++ a) ++
  ([false, true] ++ a) ++ ([false, true] ++ a) ++
  ([false, false] ++ b) ++
  ([false, true] ++ b) ++ ([false, true] ++ b) ++
  ([false, true] ++ b) ++ ([false, true] ++ b) ++
  ([false, false] ++ b)

def exchange (a b : List Bool) : List Bool :=
  ([true, false] ++ a ++ b) ++ ([true, false] ++ b ++ a) ++
  ([true, false] ++ a ++ b)

def emit (vs : List ℕ) (es : List NumericEdge) : List Bool :=
  wire vs (vs.length + vs.length) ++
    ((vs.flatMap fun i => block (wire vs i) (wire vs (vs.length + i))) ++
     (es.flatMap fun e => exchange (wire vs (vs.length + e.1.1)) (wire vs e.1.2)))

def generate (s : List Bool) : List Bool :=
  emit (parserVertices s) (Greedy.matching (parseEdges s))

@[fun_prop] theorem wire_poly : Poly (fun x : List ℕ × ℕ => wire x.1 x.2) := by
  have ht : Poly (fun x : List ℕ × ℕ => (x.1 ++ x.1).take x.2) :=
    Poly.comp parser_take_poly (Poly.pair (Poly.comp Poly.list_append (Poly.pair Poly.fst Poly.fst)) Poly.snd)
  have hm : Poly (fun x : List ℕ × ℕ => ((x.1 ++ x.1).take x.2).map (fun _ => true)) := by
    apply Poly.list_map (f := fun _ _ => true)
    · exact Automatic.Poly.const true
    · exact ht
  exact Poly.comp Poly.list_append (Poly.pair hm (Automatic.Poly.const [false]))

set_option maxHeartbeats 900000 in
@[fun_prop] theorem block_poly : Poly (fun x : List Bool × List Bool => block x.1 x.2) := by
  unfold block
  fun_prop

@[fun_prop] theorem exchange_poly : Poly (fun x : List Bool × List Bool => exchange x.1 x.2) := by
  unfold exchange
  fun_prop

set_option maxHeartbeats 900000 in
@[fun_prop] theorem emit_poly : Poly (fun x : List ℕ × List NumericEdge => emit x.1 x.2) := by
  unfold emit
  fun_prop

theorem generate_poly : Poly generate := by
  unfold generate
  fun_prop

lemma wire_range (n i : ℕ) (h : i ≤ n + n) :
    wire (List.range n) i = List.replicate i true ++ [false] := by
  simp [wire, Nat.min_eq_left h]

lemma block_spec {n : ℕ} (i : Fin n) :
    block (wire (List.range n) i.val) (wire (List.range n) (n + i.val)) =
      (pairGates i).flatMap encodeGate := by
  rw [wire_range n i.val (by omega), wire_range n (n+i.val) (by omega)]
  simp only [pairGates, List.flatMap_cons, List.flatMap_nil, encodeGate, left, right,
    Fin.val_castAdd, Fin.val_natAdd, block, List.append_assoc, List.append_nil]

lemma exchange_spec (G : QuantumMaxCutEnergy.Input) (e : Edge G.n) :
    exchange (wire (List.range G.n) (G.n + (numericEdge G e).1.1))
      (wire (List.range G.n) (numericEdge G e).1.2) =
    (swapGates e).flatMap encodeGate := by
  simp only [numericEdge]
  rw [wire_range _ (G.n + e.val.1.val) (by omega), wire_range _ e.val.2.val (by omega)]
  simp only [swapGates, List.flatMap_cons, List.flatMap_nil, encodeGate, left, right,
    Fin.val_castAdd, Fin.val_natAdd, exchange, List.append_assoc, List.append_nil]

lemma emit_spec (G : QuantumMaxCutEnergy.Input) (L : List (Edge G.n)) :
    emit (List.range G.n) (L.map (numericEdge G)) = encodeCircuit (circuit L) := by
  simp only [emit, List.length_range, wire_range _ _ le_rfl, circuit, encodeCircuit,
    List.flatMap_append, List.flatMap_assoc, List.flatMap_map]
  rw [← map_finRange_val G.n, List.flatMap_map]
  simp only [map_finRange_val, block_spec, exchange_spec]

def graph (G : Input) : QuantumMaxCutEnergy.Input := ⟨G.n, G.weights⟩

def selected (G : Input) : List (Edge G.n) :=
  Classical.choose (matching_has_typed_trace (graph G))

def algorithm : Algorithm := fun G => circuit (selected G)

lemma generate_spec (G : Input) : generate (encodeInput G) = encodeCircuit (algorithm G) := by
  have hin : encodeInput G = QuantumMaxCutEnergy.encodeRequest (graph G, []) := by
    rw [QuantumMaxCutEnergy.encodeRequest, List.append_nil]
    rfl
  unfold generate
  rw [hin, parserVertices_request, parseEdges_request,
    (Classical.choose_spec (matching_has_typed_trace (graph G))).2]
  exact emit_spec (graph G) (selected G)

theorem polynomial : PolynomialTime algorithm := by
  let P : PolyProgram id id generate :=
    (BooleanLists.packProgram.comp generate_poly.program).comp BooleanLists.unpackProgram
  let Q : PolyProgram encodeInput encodeCircuit algorithm :=
    P.recode encodeInput (fun _ => rfl) generate_spec
  exact ⟨Q.stock⟩

end QuantumMaxCut.Generator
end

open QuantumMaxCut QuantumMaxCut.Generator

theorem solution :
    ∃ A : QuantumMaxCut.Algorithm,
      QuantumMaxCut.PolynomialTime A ∧
      QuantumMaxCut.ApproximationRatio A (0.5 : ℝ) := by
  refine ⟨algorithm, polynomial, ?_⟩
  intro G
  have htrace : QuantumMaxCutEnergy.Star.GreedyTrace G.weights
      (QMCNumericRuntime.graphEdgeList G.n) (selected G) :=
    (Classical.choose_spec (QMCNumericRuntime.matching_has_typed_trace (graph G))).1
  obtain ⟨_, hp, hc⟩ := htrace.properties
  refine ⟨Nat.le_add_right G.n G.n, ?_⟩
  intro ψ hψ
  have hu := star_bound G.weights (selected G) (by
    intro e _
    obtain ⟨f, hf, ht, hw⟩ := hc e (QMCNumericRuntime.mem_graphEdgeList e)
    refine ⟨f, hf, ht, ?_⟩
    linarith [show (0 : ℝ) ≤ G.weights f by positivity]) ψ hψ
  have he := Singlet.energy_circuit G.weights (selected G) hp
  unfold algorithm
  rw [← he]
  linarith
