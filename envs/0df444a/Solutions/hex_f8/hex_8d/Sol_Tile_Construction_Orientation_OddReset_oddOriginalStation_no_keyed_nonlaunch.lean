-- Prove2me | solution 1 for Tile.Construction.Orientation.OddReset.oddOriginalStation_no_keyed_nonlaunch
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T18:55:14.622306+00:00
-- url     : https://prove2.me/submissions/81ab8167-9b50-4069-95a6-4335880b9523

import Definitions.hex_41.hex_8a.Def_Tile_Construction_Orientation_Projection_grp
import Batteries.Tactic.OpenPrivate

open private IsValidSearchFrom.splitFromSteps_eq_extend_split from Init.Data.String.Lemmas.Pattern.Split.Basic

open private splitFromSteps from Init.Data.String.Lemmas.Pattern.Split.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Family.DecimalOrderWeight
section

set_option autoImplicit false

namespace Tile.Construction.Family.DecimalOrderWeight

theorem wcount_append (f : Nat → Nat) :
    ∀ l l' : List Nat, wcount f (l ++ l') = wcount f l + wcount f l'
  | [], _ => by simp only [List.nil_append, wcount, Nat.zero_add]
  | _ :: l, l' => by
      simp only [List.cons_append, wcount, wcount_append f l l', Nat.add_assoc]

/-- The weighted count of a concatenation over `0, …, m - 1`. -/
theorem wcount_flatMap_range (f : Nat → Nat) (g : Nat → List Nat) :
    ∀ m, wcount f ((List.range m).flatMap g) = rsum (fun d => wcount f (g d)) m
  | 0 => by simp only [List.range_zero, List.flatMap_nil, wcount, rsum]
  | m + 1 => by
      rw [List.range_succ, List.flatMap_append, wcount_append, wcount_flatMap_range f g m]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, rsum]

/-- Telescoping, in additive form. -/
theorem rsum_telescope (S A : Nat → Nat) (h : ∀ d, S d + A d = A (d + 1)) :
    ∀ m, rsum S m + A 0 = A m
  | 0 => by simp only [rsum, Nat.zero_add]
  | m + 1 => by
      have ih := rsum_telescope S A h m
      have hm := h m
      simp only [rsum]
      omega

theorem rsum_succ' (g : Nat → Nat) :
    ∀ m, rsum g (m + 1) = g 0 + rsum (fun k => g (k + 1)) m
  | 0 => by simp only [rsum, Nat.zero_add, Nat.add_zero]
  | m + 1 => by
      have ih := rsum_succ' g m
      simp only [rsum] at ih ⊢
      omega

theorem rsum_four (g : Nat → Nat) : rsum g 4 = 0 + g 0 + g 1 + g 2 + g 3 := rfl

theorem rsum_one (g : Nat → Nat) : rsum g 1 = 0 + g 0 := rfl

theorem prefixW_succ (f : Nat → Nat) {N n : Nat} (h : n ≤ N) :
    prefixW f N (n + 1) = prefixW f N n + f n := by
  simp only [prefixW, Nat.min_eq_left (show n + 1 ≤ N + 1 by omega),
    Nat.min_eq_left (show n ≤ N + 1 by omega), rsum]

theorem prefixW_top (f : Nat → Nat) {N x : Nat} (h : N < x) :
    prefixW f N x = rsum f (N + 1) := by
  simp only [prefixW, Nat.min_eq_right (show N + 1 ≤ x by omega)]

theorem mul_ten_pow (a k : Nat) : a * 10 ^ (k + 1) = 10 * a * 10 ^ k := by
  rw [Nat.pow_succ, Nat.mul_comm (10 ^ k) 10, ← Nat.mul_assoc, Nat.mul_comm a 10]

theorem ten_mul_succ (n : Nat) : 10 * (n + 1) = 10 * n + 10 := by omega

theorem one_le_ten_pow : ∀ k : Nat, 1 ≤ 10 ^ k
  | 0 => Nat.le_of_eq (Nat.pow_zero 10).symm
  | k + 1 => by
      have ih := one_le_ten_pow k
      rw [Nat.pow_succ]
      omega

theorem lt_mul_ten_pow {N n : Nat} (h : N < n) (k : Nat) : N < n * 10 ^ k := by
  have hm := Nat.mul_le_mul_left n (one_le_ten_pow k)
  rw [Nat.mul_one] at hm
  exact Nat.lt_of_lt_of_le h hm

section Order

variable (F : Nat → Nat → Nat → List Nat)

/-- **The weighted count of the order started at `n`**: the weights of the intervals
`[n 10^k, (n + 1) 10^k)`, `k < fuel`, cut at `N`. -/
theorem wcount_from (hF0 : ∀ N n, F N 0 n = [])
    (hFs : ∀ N fuel n, F N (fuel + 1) n =
      if n ≤ N then n :: (List.range 10).flatMap (fun d => F N fuel (10 * n + d)) else [])
    (f : Nat → Nat) (N : Nat) :
    ∀ fuel n, wcount f (F N fuel n) + rsum (fun k => prefixW f N (n * 10 ^ k)) fuel =
      rsum (fun k => prefixW f N ((n + 1) * 10 ^ k)) fuel
  | 0, _ => by simp only [hF0, wcount, rsum, Nat.zero_add]
  | fuel + 1, n => by
      by_cases h : n ≤ N
      · rw [hFs, if_pos h]
        simp only [wcount]
        rw [wcount_flatMap_range]
        have htel : rsum (fun d => wcount f (F N fuel (10 * n + d))) 10 +
            rsum (fun k => prefixW f N ((10 * n + 0) * 10 ^ k)) fuel =
              rsum (fun k => prefixW f N ((10 * n + 10) * 10 ^ k)) fuel :=
          rsum_telescope (fun d => wcount f (F N fuel (10 * n + d)))
            (fun d => rsum (fun k => prefixW f N ((10 * n + d) * 10 ^ k)) fuel)
            (fun d => by
              have hd := wcount_from hF0 hFs f N fuel (10 * n + d)
              rw [show 10 * n + d + 1 = 10 * n + (d + 1) by omega] at hd
              exact hd) 10
        have h0 : rsum (fun k => prefixW f N (n * 10 ^ k)) (fuel + 1) =
            prefixW f N n + rsum (fun k => prefixW f N ((10 * n + 0) * 10 ^ k)) fuel := by
          rw [rsum_succ', Nat.pow_zero, Nat.mul_one, Nat.add_zero]
          simp only [mul_ten_pow]
        have h1 : rsum (fun k => prefixW f N ((n + 1) * 10 ^ k)) (fuel + 1) =
            prefixW f N (n + 1) + rsum (fun k => prefixW f N ((10 * n + 10) * 10 ^ k)) fuel := by
          rw [rsum_succ', Nat.pow_zero, Nat.mul_one]
          simp only [mul_ten_pow, ten_mul_succ]
        rw [h0, h1, prefixW_succ f h]
        omega
      · rw [hFs, if_neg h]
        simp only [wcount, Nat.zero_add]
        congr 1
        funext k
        rw [prefixW_top f (lt_mul_ten_pow (Nat.lt_of_not_le h) k),
          prefixW_top f (lt_mul_ten_pow (show N < n + 1 by omega) k)]

/-- **The weighted count of the whole order**: every number `1, …, N` once, for `N < 10000`. -/
theorem wcount_order (hF0 : ∀ N n, F N 0 n = [])
    (hFs : ∀ N fuel n, F N (fuel + 1) n =
      if n ≤ N then n :: (List.range 10).flatMap (fun d => F N fuel (10 * n + d)) else [])
    (f : Nat → Nat) (N : Nat) (hN : N < 10000) :
    wcount f ((List.range 9).flatMap (fun d => F N 4 (d + 1))) + f 0 = rsum f (N + 1) := by
  rw [wcount_flatMap_range]
  have htel : rsum (fun d => wcount f (F N 4 (d + 1))) 9 +
      rsum (fun k => prefixW f N ((0 + 1) * 10 ^ k)) 4 =
        rsum (fun k => prefixW f N ((9 + 1) * 10 ^ k)) 4 :=
    rsum_telescope (fun d => wcount f (F N 4 (d + 1)))
      (fun d => rsum (fun k => prefixW f N ((d + 1) * 10 ^ k)) 4)
      (fun d => wcount_from F hF0 hFs f N 4 (d + 1)) 9
  rw [rsum_four, rsum_four] at htel
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at htel
  have hp1 : prefixW f N 1 = 0 + f 0 := by
    rw [prefixW, Nat.min_eq_left (show 1 ≤ N + 1 by omega), rsum_one]
  have hpT : prefixW f N 10000 = rsum f (N + 1) := prefixW_top f hN
  omega

end Order

theorem gapW_eq_one {us : List Nat} {m : Nat} (h : us.contains m = false) : gapW us m = 1 := by
  unfold gapW
  rw [h]
  exact if_pos rfl

theorem gapW_eq_zero {us : List Nat} {m : Nat} (h : us.contains m = true) : gapW us m = 0 := by
  unfold gapW
  rw [h]
  exact if_neg Bool.false_ne_true

theorem length_filter_gap (us : List Nat) :
    ∀ l : List Nat, (l.filter (fun n => !us.contains n)).length = wcount (gapW us) l
  | [] => by simp only [List.filter_nil, List.length_nil, wcount]
  | m :: l => by
      have ih := length_filter_gap us l
      cases hc : us.contains m
      · have hp : (!us.contains m) = true := by simp only [hc, Bool.not_false]
        rw [List.filter_cons, if_pos hp, List.length_cons, ih, wcount, gapW_eq_one hc]
        omega
      · have hp : ¬ (!us.contains m) = true := by
          simp only [hc, Bool.not_true, Bool.false_eq_true, not_false_eq_true]
        rw [List.filter_cons, if_neg hp, ih, wcount, gapW_eq_zero hc, Nat.zero_add]

theorem gapW_off {u₁ u₂ u₃ u₄ m : Nat} (h₁ : m ≠ u₁) (h₂ : m ≠ u₂) (h₃ : m ≠ u₃)
    (h₄ : m ≠ u₄) : gapW [u₁, u₂, u₃, u₄] m = 1 := by
  apply gapW_eq_one
  rw [Bool.eq_false_iff]
  intro hc
  have hm := List.contains_iff_mem.mp hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  omega

theorem gapW_on {u₁ u₂ u₃ u₄ m : Nat} (h : m = u₁ ∨ m = u₂ ∨ m = u₃ ∨ m = u₄) :
    gapW [u₁, u₂, u₃, u₄] m = 0 := by
  apply gapW_eq_zero
  apply List.contains_iff_mem.mpr
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  exact h

theorem rsum_ones (g : Nat → Nat) (a : Nat) :
    ∀ b, (∀ k, k < b → g (a + k) = 1) → rsum g (a + b) = rsum g a + b
  | 0, _ => by simp only [Nat.add_zero]
  | b + 1, h => by
      have ih := rsum_ones g a b (fun k hk => h k (by omega))
      have hb := h b (by omega)
      rw [show a + (b + 1) = a + b + 1 from (Nat.add_assoc a b 1).symm]
      simp only [rsum]
      omega

theorem rsum_zero_step (g : Nat → Nat) (a : Nat) (h : g a = 0) : rsum g (a + 1) = rsum g a := by
  simp only [rsum, h, Nat.add_zero]

/-- The numbers below `M` off four numbers `0 < u₁ < u₂ < u₃ < u₄ < M`. -/
theorem rsum_gaps (u₁ u₂ u₃ u₄ M : Nat) (h₀ : 0 < u₁) (h₁₂ : u₁ < u₂) (h₂₃ : u₂ < u₃)
    (h₃₄ : u₃ < u₄) (h₄ : u₄ < M) : rsum (gapW [u₁, u₂, u₃, u₄]) M = M - 4 := by
  have r0 : rsum (gapW [u₁, u₂, u₃, u₄]) 0 = 0 := by simp only [rsum]
  have s0 := rsum_ones (gapW [u₁, u₂, u₃, u₄]) 0 u₁
    (fun k hk => gapW_off (by omega) (by omega) (by omega) (by omega))
  have z1 := rsum_zero_step (gapW [u₁, u₂, u₃, u₄]) u₁ (gapW_on (Or.inl rfl))
  have s1 := rsum_ones (gapW [u₁, u₂, u₃, u₄]) (u₁ + 1) (u₂ - u₁ - 1)
    (fun k hk => gapW_off (by omega) (by omega) (by omega) (by omega))
  have z2 := rsum_zero_step (gapW [u₁, u₂, u₃, u₄]) u₂ (gapW_on (Or.inr (Or.inl rfl)))
  have s2 := rsum_ones (gapW [u₁, u₂, u₃, u₄]) (u₂ + 1) (u₃ - u₂ - 1)
    (fun k hk => gapW_off (by omega) (by omega) (by omega) (by omega))
  have z3 := rsum_zero_step (gapW [u₁, u₂, u₃, u₄]) u₃ (gapW_on (Or.inr (Or.inr (Or.inl rfl))))
  have s3 := rsum_ones (gapW [u₁, u₂, u₃, u₄]) (u₃ + 1) (u₄ - u₃ - 1)
    (fun k hk => gapW_off (by omega) (by omega) (by omega) (by omega))
  have z4 := rsum_zero_step (gapW [u₁, u₂, u₃, u₄]) u₄ (gapW_on (Or.inr (Or.inr (Or.inr rfl))))
  have s4 := rsum_ones (gapW [u₁, u₂, u₃, u₄]) (u₄ + 1) (M - u₄ - 1)
    (fun k hk => gapW_off (by omega) (by omega) (by omega) (by omega))
  rw [Nat.zero_add] at s0
  rw [show u₁ + 1 + (u₂ - u₁ - 1) = u₂ by omega] at s1
  rw [show u₂ + 1 + (u₃ - u₂ - 1) = u₃ by omega] at s2
  rw [show u₃ + 1 + (u₄ - u₃ - 1) = u₄ by omega] at s3
  rw [show u₄ + 1 + (M - u₄ - 1) = M by omega] at s4
  omega

/-- **The order with four numbers removed** has `N - 4` entries. -/
theorem filter_length (F : Nat → Nat → Nat → List Nat) (hF0 : ∀ N n, F N 0 n = [])
    (hFs : ∀ N fuel n, F N (fuel + 1) n =
      if n ≤ N then n :: (List.range 10).flatMap (fun d => F N fuel (10 * n + d)) else [])
    (N : Nat) (hN : N < 10000) (u₁ u₂ u₃ u₄ : Nat) (h₀ : 0 < u₁) (h₁₂ : u₁ < u₂)
    (h₂₃ : u₂ < u₃) (h₃₄ : u₃ < u₄) (h₄ : u₄ ≤ N) :
    (((List.range 9).flatMap (fun d => F N 4 (d + 1))).filter
      (fun n => !([u₁, u₂, u₃, u₄].contains n))).length = N - 4 := by
  rw [length_filter_gap]
  have h1 := wcount_order F hF0 hFs (gapW [u₁, u₂, u₃, u₄]) N hN
  have h2 := rsum_gaps u₁ u₂ u₃ u₄ (N + 1) h₀ h₁₂ h₂₃ h₃₄ (by omega)
  have h3 : gapW [u₁, u₂, u₃, u₄] 0 = 1 := gapW_off (by omega) (by omega) (by omega) (by omega)
  omega

end Tile.Construction.Family.DecimalOrderWeight



end

-- source: Tile.Construction.Labels.StringReplaceCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Labels.StringReplaceCertificate

open String String.Slice String.Slice.Pattern String.Slice.Pattern.Model

theorem slice_concat {s : Slice} (p q r : s.Pos) (hpq : p ≤ q) (hqr : q ≤ r) :
    (s.slice p q hpq).copy ++ (s.slice q r hqr).copy =
      (s.slice p r (Std.le_trans hpq hqr)).copy := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append, Slice.toByteArray_copy_slice]
  exact (ByteArray.extract_eq_extract_append_extract q.offset.byteIdx hpq hqr).symm

theorem split_ne_nil {s : Slice} (p : s.Pos) (steps : List (SearchStep s)) :
    splitFromSteps p steps ≠ [] := by
  induction steps generalizing p with
  | nil => simp [splitFromSteps]
  | cons step steps ih => cases step <;> simp [splitFromSteps, ih]

/-- The rendered split list agrees with the certificate output, with an
initial unchanged interval retained explicitly. -/
theorem intercalate_split {s : Slice} {pattern : String} {p : s.Pos}
    {steps : List (SearchStep s)} (valid : IsValidSearchFrom pattern p steps)
    (replacement : String) (first : s.Pos) (hle : first ≤ p) :
    String.intercalate replacement ((splitFromSteps first steps).map (fun x => x.toSlice.copy)) =
      (s.slice first p hle).copy ++ output replacement steps := by
  induction valid generalizing first with
  | endPos => simp [splitFromSteps, output]
  | @matched steps p q hm hv ih =>
    simp only [splitFromSteps, List.map_cons]
    rw [String.intercalate_cons_of_ne_nil (by simpa using split_ne_nil q steps)]
    rw [ih q (Std.le_refl _)]
    simp [output, chunk, String.append_assoc, Slice.subslice!_eq_subslice hle]
  | @mismatched steps p q hpq hn hv ih =>
    rw [show splitFromSteps first (.rejected p q :: steps) = splitFromSteps first steps from rfl]
    rw [ih first (Std.le_trans hle (Std.le_of_lt hpq))]
    simp only [output, List.map_cons, List.foldr_cons, chunk]
    rw [← Slice.slice_eq_slice! (h := Std.le_of_lt hpq), ← String.append_assoc,
      slice_concat first p q hle (Std.le_of_lt hpq)]

theorem fold_chunks {s : Slice} (replacement acc : String) (steps : List (SearchStep s)) :
    steps.foldl (fun a step => a ++ chunk replacement step) acc = acc ++
        output replacement steps := by
  induction steps generalizing acc with
  | nil => simp [output]
  | cons step steps ih => simp [List.foldl_cons, ih, output, String.append_assoc]

/-- Any valid grouped-interval search certificate computes the actual library
replacement. This uses the searcher's semantic contract, not its implementation. -/
theorem replace_of_certificate (s pattern replacement : String) (hp : pattern ≠ "")
    (steps : List (SearchStep s.toSlice))
    (valid : IsValidSearchFrom pattern s.toSlice.startPos steps) :
    s.replace pattern replacement = output replacement steps := by
  letI := ForwardStringSearcher.lawfulToForwardSearcherModel hp
  letI := ForwardStringSearcher.strictPatternModel hp
  have actual : IsValidSearchFrom pattern s.toSlice.startPos
      (ToForwardSearcher.toSearcher pattern s.toSlice).toList :=
    LawfulToForwardSearcherModel.isValidSearchFrom_toList s.toSlice
  have same : splitFromSteps s.toSlice.startPos
      (ToForwardSearcher.toSearcher pattern s.toSlice).toList =
      splitFromSteps s.toSlice.startPos steps := by
    rw [IsValidSearchFrom.splitFromSteps_eq_extend_split pattern _ _ _ (Std.le_refl _)
        (by intro p h h'; exact False.elim ((Std.not_lt_of_ge h) h')) actual,
      IsValidSearchFrom.splitFromSteps_eq_extend_split pattern _ _ _ (Std.le_refl _)
        (by intro p h h'; exact False.elim ((Std.not_lt_of_ge h) h')) valid]
  have houtput := congrArg
    (fun xs => String.intercalate replacement (xs.map (fun x => x.toSlice.copy))) same
  rw [intercalate_split actual replacement _ (Std.le_refl _),
    intercalate_split valid replacement _ (Std.le_refl _)] at houtput
  simp only [Slice.copy_slice_self, String.empty_append] at houtput
  unfold String.replace String.Slice.replace
  rw [← Std.Iter.foldl_toList]
  change _ = output replacement steps
  trans (ToForwardSearcher.toSearcher pattern s.toSlice).toList.foldl
    (fun a step => a ++ chunk replacement step) ""
  · congr 1
    funext a step
    cases step <;> simp [chunk, String.ToSlice.toSlice]
  · rw [fold_chunks, String.empty_append, houtput]

end Tile.Construction.Labels.StringReplaceCertificate



end

-- source: Tile.Construction.Select.Side
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BFSide

/-- A row predicate survives an overwrite when it holds for the new row. -/
theorem all_set (p : List (Bool × Nat) → Bool) (t : List (List (Bool × Nat)))
    (index : Nat) (row : List (Bool × Nat))
    (ht : t.all p = true) (hr : p row = true) :
    (t.set index row).all p = true := by
  induction t generalizing index with
  | nil => simp
  | cons head tail ih =>
      simp only [List.all_cons, Bool.and_eq_true] at ht
      cases index with
      | zero =>
          change (row :: tail).all p = true
          simpa only [List.all_cons, Bool.and_eq_true] using And.intro hr ht.2
      | succ index =>
          change (head :: tail.set index row).all p = true
          simpa only [List.all_cons, Bool.and_eq_true] using
            And.intro ht.1 (ih index ht.2)

/-- Every overwrite preserves a row predicate certified for each replacement. -/
theorem setRows_all (p : List (Bool × Nat) → Bool)
    (t : List (List (Bool × Nat))) (rows : List (Nat × List (Bool × Nat)))
    (ht : t.all p = true) (hr : rows.all (fun row => p row.2) = true) :
    (setRows t rows).all p = true := by
  induction rows generalizing t with
  | nil => exact ht
  | cons row rows ih =>
      simp only [List.all_cons, Bool.and_eq_true] at hr
      change (setRows (t.set row.1 row.2) rows).all p = true
      exact ih _ (all_set p t row.1 row.2 ht hr.1) hr.2

/-- Side-digit changes preserve any row property shared by the base and the
six replacement rows, without inspecting the generated table. -/
theorem optTable_all (p : List (Bool × Nat) → Bool)
    (base : List (List (Bool × Nat))) (d : Nat)
    (hb : base.all p = true)
    (hzero : bit0Rows.all (fun row => p row.2) = true)
    (hone : bit1Rows.all (fun row => p row.2) = true) :
    (optTable base d).all p = true := by
  have hzero' : (if d % 2 = 1 then bit0Rows else []).all
      (fun row => p row.2) = true := by
    split
    · exact hzero
    · rfl
  have hone' : (if d / 2 % 2 = 1 then bit1Rows else []).all
      (fun row => p row.2) = true := by
    split
    · exact hone
    · rfl
  unfold optTable
  exact setRows_all p _ _ (setRows_all p base _ hb hzero') hone'

end Tile.Construction.Select.Select.BFSide



end

-- source: Tile.Checker.LocatedTree
section

set_option autoImplicit false

namespace Tile.Checker

namespace LocatedTree

variable {D : Nat → Type} {α : Type}

/-- Every rendered subtree has its intrinsic interval length. -/
@[simp] theorem render_size (f : (i : Nat) → D i → α)
    {lo n : Nat} (t : LocatedTree D lo n) : (render f t).size = n := by
  cases t <;> rfl

/-- Well-formed numeric sizes require no generated certificate: they follow
by structural induction from the interval-indexed constructors. -/
theorem render_wf (f : (i : Nat) → D i → α)
    {lo n : Nat} (t : LocatedTree D lo n) : (render f t).wfB = true := by
  induction t with
  | leaf => rfl
  | node l v r hl hr =>
      simp [render, IndexTree.T.wfB, hl, hr]

/-- Public arrays can be defined from the same rendered tree. This equation
connects their actual Lean lookup to the structural lookup; no comparison
with a historical literal array or external regression is a premise. -/
theorem array_lookup_eq (f : (i : Nat) → D i → α)
    {lo n : Nat} (t : LocatedTree D lo n) (i : Nat) :
    (render f t).toList.toArray[i]? = (render f t).get? i := by
  rw [List.getElem?_toArray]
  exact ((render f t).get?_eq (render_wf f t) i).symm

end LocatedTree

end Tile.Checker



end

-- source: Tile.Checker.FiniteSingletonTraceCertificate
section

set_option autoImplicit false

namespace Tile.Checker.FiniteSingletonTrace

open Tile.ATAM

open Tile.Checker.FiniteSeed

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

namespace PortIndex

variable (index : PortIndex d Label)

end PortIndex

namespace ExactSupport

variable {S : System d Label} {st : S.State}

variable {occupied : Finset (Geometry.Position d)}

end ExactSupport

namespace KernelSnapshot

@[simp] theorem replay_nil (snapshot : KernelSnapshot d Label) :
    replay snapshot [] = snapshot := rfl

@[simp] theorem replay_cons (snapshot : KernelSnapshot d Label)
    (row : SingletonRow d Label) (rest : List (SingletonRow d Label)) :
    replay snapshot (row :: rest) = replay (advance snapshot row) rest := rfl

end KernelSnapshot

@[simp]
theorem mem_directions (direction : Geometry.Direction d) :
    direction ∈ directions d := by
  rcases direction with ⟨axis, sign⟩
  cases sign <;> simp [directions]

namespace Move

end Move

namespace CertifiedTrace

variable {S : System d Label} {start : S.State}

variable {snapshot : KernelSnapshot d Label}

variable {rows : List (SingletonRow d Label)}

end CertifiedTrace

end Tile.Checker.FiniteSingletonTrace



end

-- source: Tile.Construction.Select.Base
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Choice

namespace Data

variable (D : Data)

theorem complete_of_completeB (h : D.completeB = true) : D.Complete := by
  unfold completeB at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hs, he⟩ := h
  constructor
  · intro b bp x hx q c hc
    have hbb : (b, bp) ∈ ([(false, false), (false, true), (true, false), (true, true)] :
        List (Bool × Bool)) := by cases b <;> cases bp <;> simp
    have := hs _ hbb x hx q (mem_directions q)
    rw [hc] at this
    simpa using this
  · intro v hv q L hL
    have := he v hv q (mem_directions q)
    rw [hL] at this
    simpa using this

end Data

namespace Data

variable (D : Data)

end Data

end Tile.Construction.Select.Select



end

-- source: Tile.Construction.Family.SelectSpelling
section

set_option autoImplicit false

namespace Tile.Construction.Family.SelectSpelling

open Tile.Checker (LocatedTree)

open Tile.Checker.CBPDescriptor (Template Private)

open Tile.Construction.Select.Select

open Tile.Construction.Native.CommonSelectSourceDecoder (StateName)

/-- The size of the positive order, from its rule (`Tile.Construction.Family.DecimalOrderWeight.filter_length`): the decimal
order lists `1, …, 2903` once each, and the four unused numbers are removed. -/
theorem stationPositiveQOrder_size : stationPositiveQOrder.size = 2899 := by
  have h := Tile.Construction.Family.DecimalOrderWeight.filter_length decimalOrderFrom
    (fun _ _ => by simp only [decimalOrderFrom]) (fun _ _ _ => by simp only [decimalOrderFrom])
    2903 (by omega) 1314 2549 2701 2841 (by omega) (by omega) (by omega) (by omega) (by omega)
  simp only [stationPositiveQOrder, usedQOrder, decimalOrder, unusedQ, List.size_toArray,
    List.length_map]
  exact h

theorem stationStateNames_size : stationStateNames.size = 2904 := by
  simp [stationStateNames, stationPositiveQOrder_size]

end Tile.Construction.Family.SelectSpelling



end

-- source: Tile.Construction.Select.StoreSpelling
section

set_option autoImplicit false

namespace Tile.Construction.Select.StoreSpelling

open String String.Slice String.Slice.Pattern String.Slice.Pattern.Model

open Tile.Construction.Labels.StringReplaceCertificate

section Replace

theorem NoByte.append {b : UInt8} {x y : String} (hx : NoByte b x) (hy : NoByte b y) :
    NoByte b (x ++ y) := by
  intro i hi
  simp only [String.toByteArray_append] at hi ⊢
  by_cases h : i < x.toByteArray.size
  · rw [ByteArray.getElem_append_left h]
    exact hx i h
  · rw [ByteArray.getElem_append_right (by omega)]
    exact hy _ (by rw [ByteArray.size_append] at hi; omega)

/-- A string avoiding the first byte of `pat` admits no start of `pat`. -/
theorem noStartIn_of_noByte {p pat : String} (h0 : 0 < pat.toByteArray.size)
    (hp : NoByte (pat.toByteArray[0]'h0) p) : NoStartIn p pat := by
  intro q hq
  refine ⟨0, h0, by omega, ?_⟩
  rw [getElem?_pos p.toByteArray _ (by omega), getElem?_pos pat.toByteArray _ h0]
  intro he
  exact hp q hq (Option.some.inj he)

/-- A prefix admitting no start, followed by a string avoiding the first byte. -/
theorem noStartIn_append {p q pat : String} (h0 : 0 < pat.toByteArray.size)
    (hp : NoStartIn p pat) (hq : NoByte (pat.toByteArray[0]'h0) q) :
    NoStartIn (p ++ q) pat := by
  intro i hi
  simp only [String.toByteArray_append, ByteArray.size_append] at hi ⊢
  by_cases h : i < p.toByteArray.size
  · obtain ⟨k, hk, hik, hne⟩ := hp i h
    refine ⟨k, hk, by omega, ?_⟩
    rw [getElem?_pos (p.toByteArray ++ q.toByteArray) _ (by rw [ByteArray.size_append]; omega),
      ByteArray.getElem_append_left hik]
    rwa [getElem?_pos p.toByteArray _ hik] at hne
  · refine ⟨0, h0, by omega, ?_⟩
    rw [getElem?_pos (p.toByteArray ++ q.toByteArray) _ (by rw [ByteArray.size_append]; omega),
      getElem?_pos pat.toByteArray _ h0, ByteArray.getElem_append_right (by omega)]
    intro he
    exact hq _ _ (by simpa using Option.some.inj he)

theorem slice_concat (s : Slice) (a b c : s.Pos) (hab : a ≤ b) (hbc : b ≤ c) :
    (s.slice a b hab).copy ++ (s.slice b c hbc).copy =
      (s.slice a c (Std.le_trans hab hbc)).copy := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append, Slice.toByteArray_copy_slice]
  exact (ByteArray.extract_eq_extract_append_extract b.offset.byteIdx hab hbc).symm

/-- No match of `pat` starts in `[lo, lo + |p|)` of `s` when those bytes are `p`. -/
theorem noMatch_of_noStartIn (pat : String) (hpat : pat ≠ "") (s : Slice)
    (p : String) (lo : Nat) (hn : NoStartIn p pat)
    (hbytes : ∀ i, i < p.toByteArray.size → s.copy.toByteArray[lo + i]? = p.toByteArray[i]?)
    (q : s.Pos) (hlo : lo ≤ q.offset.byteIdx) (hhi : q.offset.byteIdx < lo + p.toByteArray.size) :
    ¬ MatchesAt pat q := by
  intro hm
  obtain ⟨hlen, hb⟩ := (ForwardStringSearcher.matchesAt_iff_getElem hpat).mp hm
  obtain ⟨k, hk, hqk, hne⟩ := hn (q.offset.byteIdx - lo) (by omega)
  have hz := hb k hk
  apply hne
  have h1 := hbytes (q.offset.byteIdx - lo + k) hqk
  have he : lo + (q.offset.byteIdx - lo + k) = q.offset.byteIdx + k := by omega
  rw [he] at h1
  rw [← h1, getElem?_pos pat.toByteArray _ hk, hz]
  exact getElem?_pos s.copy.toByteArray _ (by omega)

/-- Kept prefix of a search (the kept-prefix part of the `Tile.Construction.Return.RetReplacePrefix`
argument). -/
theorem keep_from (pat r : String) (hp : pat ≠ "")
    (s : Slice) (pos bound : s.Pos) (xs : List (SearchStep s))
    (hv : IsValidSearchFrom pat pos xs) (hb : pos ≤ bound)
    (hn : ∀ q, pos ≤ q → q < bound → ¬ MatchesAt pat q) :
    ∃ tail, output r xs = (s.slice pos bound hb).copy ++ tail := by
  letI := ForwardStringSearcher.strictPatternModel hp
  induction hv with
  | endPos =>
    have he : bound = s.endPos := Std.le_antisymm (Slice.Pos.le_endPos _) hb
    subst bound
    exact ⟨"", by simp [output]⟩
  | @matched xs a b hab hv ih =>
    have he : a = bound := by
      by_contra he
      exact hn a (Std.le_refl _) (by grind) hab.matchesAt
    subst bound
    exact ⟨r ++ output r xs, by simp [output, chunk]⟩
  | @mismatched xs a b hab hnom hv ih =>
    by_cases hbb : b ≤ bound
    · obtain ⟨tail, ht⟩ :=
        ih hbb (fun q hq hqb => hn q (Std.le_trans (Std.le_of_lt hab) hq) hqb)
      have hsplit : (s.slice! a b).copy = (s.slice a b (Std.le_of_lt hab)).copy := by
        rw [← String.Slice.slice_eq_slice! (h := Std.le_of_lt hab)]
      refine ⟨tail, ?_⟩
      simp only [output, List.map_cons, List.foldr_cons, chunk] at ht ⊢
      rw [ht, hsplit, ← String.append_assoc, slice_concat]
    · have hlt : bound < b := by grind
      refine ⟨(s.slice bound b (Std.le_of_lt hlt)).copy ++ output r xs, ?_⟩
      simp only [output, List.map_cons, List.foldr_cons, chunk]
      rw [← String.Slice.slice_eq_slice! (h := Std.le_of_lt hab),
        ← String.append_assoc, slice_concat]

/-- A search with no match in `[pos, bound)` and a match `[bound, finish)` renders the slice
`[pos, bound)`, then the replacement, then the rendering of a valid search from `finish`. -/
theorem output_hit (pat r : String) (hp : pat ≠ "")
    (s : Slice) (pos bound finish : s.Pos) (xs : List (SearchStep s))
    (hv : IsValidSearchFrom pat pos xs) (hb : pos ≤ bound)
    (hn : ∀ q, pos ≤ q → q < bound → ¬ MatchesAt pat q)
    (hm : IsLongestMatchAt pat bound finish) :
    ∃ ys, IsValidSearchFrom pat finish ys ∧
      output r xs = (s.slice pos bound hb).copy ++ (r ++ output r ys) := by
  letI := ForwardStringSearcher.strictPatternModel hp
  induction hv with
  | endPos =>
    have he : bound = s.endPos := Std.le_antisymm (Slice.Pos.le_endPos _) hb
    subst bound
    exact False.elim ((Std.not_lt_of_ge finish.le_endPos) hm.lt)
  | @matched xs a b hab hv ih =>
    have he : a = bound := by
      by_contra he
      exact hn a (Std.le_refl _) (by grind) hab.matchesAt
    subst bound
    have hbf : b = finish := hab.eq hm
    subst hbf
    refine ⟨xs, hv, ?_⟩
    simp [output, chunk]
  | @mismatched xs a b hab hnom hv ih =>
    by_cases hbb : b ≤ bound
    · obtain ⟨ys, hys, ht⟩ :=
        ih hbb (fun q hq hqb => hn q (Std.le_trans (Std.le_of_lt hab) hq) hqb)
      have hsplit : (s.slice! a b).copy = (s.slice a b (Std.le_of_lt hab)).copy := by
        rw [← String.Slice.slice_eq_slice! (h := Std.le_of_lt hab)]
      refine ⟨ys, hys, ?_⟩
      simp only [output, List.map_cons, List.foldr_cons, chunk] at ht ⊢
      rw [ht, hsplit, ← String.append_assoc, slice_concat]
    · have hlt : bound < b := by grind
      exact False.elim (hnom bound hb hlt hm.matchesAt)

/-- **Prefix kept.** No match starts in `p`, so every replacement keeps `p`. -/
theorem replace_keep (p tail pat r : String) (hpat : pat ≠ "") (hn : NoStartIn p pat) :
    ∃ tail', (p ++ tail).replace pat r = p ++ tail' := by
  let s := (p ++ tail).toSlice
  have he : s.copy = p ++ tail := String.copy_toSlice
  let bound := Slice.Pos.ofEqAppend he
  have key : s.copy.toByteArray = p.toByteArray ++ tail.toByteArray := by
    rw [he, String.toByteArray_append]
  have hno : ∀ q : s.Pos, s.startPos ≤ q → q < bound → ¬ MatchesAt pat q := by
    intro q _ hq
    have hq' : q.offset.byteIdx < p.toByteArray.size := hq
    apply noMatch_of_noStartIn pat hpat s p 0 hn _ q (Nat.zero_le _) (by omega)
    intro i hi
    rw [key, Nat.zero_add,
      getElem?_pos (p.toByteArray ++ tail.toByteArray) i (by rw [ByteArray.size_append]; omega),
      getElem?_pos p.toByteArray i hi, ByteArray.getElem_append_left hi]
  have hv := (ForwardStringSearcher.lawfulToForwardSearcherModel hpat).isValidSearchFrom_toList s
  obtain ⟨rest, hr⟩ := keep_from pat r hpat s s.startPos bound _ hv
    (Slice.Pos.startPos_le _) hno
  refine ⟨rest, ?_⟩
  rw [replace_of_certificate _ pat r hpat _ hv, hr, Slice.slice_startPos,
    (Slice.Pos.splits_ofEqAppend he).copy_sliceTo_eq]

/-- **Hit, then prefix kept.** No match starts in `A`; `pat` follows; no match starts in `Q`.
The rendering is `A`, the replacement, then `Q` and an unknown remainder. -/
theorem replace_hit_keep (A pat Q T r : String) (hpat : pat ≠ "")
    (hA : NoStartIn A pat) (hQ : NoStartIn Q pat) :
    ∃ T', (A ++ (pat ++ (Q ++ T))).replace pat r = A ++ (r ++ (Q ++ T')) := by
  let s := (A ++ (pat ++ (Q ++ T))).toSlice
  have he : s.copy = A ++ (pat ++ (Q ++ T)) := String.copy_toSlice
  let bound := Slice.Pos.ofEqAppend he
  have he' : s.copy = (A ++ pat) ++ (Q ++ T) := he.trans (String.append_assoc ..).symm
  let finish := Slice.Pos.ofEqAppend he'
  have he'' : s.copy = ((A ++ pat) ++ Q) ++ T := he'.trans (String.append_assoc ..).symm
  let bound2 := Slice.Pos.ofEqAppend he''
  have hbf : bound ≤ finish := by
    change A.utf8ByteSize ≤ (A ++ pat).utf8ByteSize
    simp
  have hfb : finish ≤ bound2 := by
    change (A ++ pat).utf8ByteSize ≤ (A ++ pat ++ Q).utf8ByteSize
    simp
  have hm : IsLongestMatchAt pat bound finish := by
    apply (ForwardStringSearcher.isLongestMatchAt_iff_extract hpat).mpr
    have hsplit := Slice.Pos.splits_ofEqAppend he'
    have hsplit0 := Slice.Pos.splits_ofEqAppend he
    have hc : (s.slice bound finish hbf).copy = pat := by
      have hh := slice_concat s s.startPos bound finish (Slice.Pos.startPos_le _) hbf
      rw [Slice.slice_startPos, Slice.slice_startPos, hsplit.copy_sliceTo_eq,
        hsplit0.copy_sliceTo_eq] at hh
      exact (String.append_right_inj A).mp hh
    simpa only [Slice.toByteArray_copy_slice] using congrArg String.toByteArray hc
  have key0 : s.copy.toByteArray = A.toByteArray ++ (pat ++ (Q ++ T)).toByteArray := by
    rw [he, String.toByteArray_append]
  have key1 : s.copy.toByteArray = ((A ++ pat) ++ Q).toByteArray ++ T.toByteArray := by
    rw [he'', String.toByteArray_append]
  have hno1 : ∀ q : s.Pos, s.startPos ≤ q → q < bound → ¬ MatchesAt pat q := by
    intro q _ hq
    have hq' : q.offset.byteIdx < A.toByteArray.size := hq
    apply noMatch_of_noStartIn pat hpat s A 0 hA _ q (Nat.zero_le _) (by omega)
    intro i hi
    rw [key0, Nat.zero_add,
      getElem?_pos (A.toByteArray ++ (pat ++ (Q ++ T)).toByteArray) i
        (by rw [ByteArray.size_append]; omega),
      getElem?_pos A.toByteArray i hi, ByteArray.getElem_append_left hi]
  have hno2 : ∀ q : s.Pos, finish ≤ q → q < bound2 → ¬ MatchesAt pat q := by
    intro q hq hq2
    have hlo : (A ++ pat).toByteArray.size ≤ q.offset.byteIdx := hq
    have hhi : q.offset.byteIdx < (A ++ pat).toByteArray.size + Q.toByteArray.size := by
      have : q.offset.byteIdx < (A ++ pat ++ Q).utf8ByteSize := hq2
      simp only [String.utf8ByteSize_append, String.size_toByteArray] at this ⊢
      omega
    apply noMatch_of_noStartIn pat hpat s Q _ hQ _ q hlo hhi
    intro i hi
    have hsz : ((A ++ pat) ++ Q).toByteArray.size =
        (A ++ pat).toByteArray.size + Q.toByteArray.size := by
      simp [String.toByteArray_append, ByteArray.size_append]
    rw [key1, getElem?_pos (((A ++ pat) ++ Q).toByteArray ++ T.toByteArray) _
        (by rw [ByteArray.size_append]; omega),
      getElem?_pos Q.toByteArray i hi, ByteArray.getElem_append_left (by omega)]
    simp only [String.toByteArray_append]
    rw [ByteArray.getElem_append_right (by simp)]
    congr 2
    simp
  have hv := (ForwardStringSearcher.lawfulToForwardSearcherModel hpat).isValidSearchFrom_toList s
  obtain ⟨ys, hys, hout⟩ := output_hit pat r hpat s s.startPos bound finish _ hv
    (Slice.Pos.startPos_le _) hno1 hm
  obtain ⟨T', hT'⟩ := keep_from pat r hpat s finish bound2 ys hys hfb hno2
  refine ⟨T', ?_⟩
  have hQ' : (s.slice finish bound2 hfb).copy = Q := by
    have hh := slice_concat s s.startPos finish bound2 (Slice.Pos.startPos_le _) hfb
    rw [Slice.slice_startPos, Slice.slice_startPos,
      (Slice.Pos.splits_ofEqAppend he'').copy_sliceTo_eq,
      (Slice.Pos.splits_ofEqAppend he').copy_sliceTo_eq] at hh
    exact (String.append_right_inj (A ++ pat)).mp hh
  rw [replace_of_certificate _ pat r hpat _ hv, hout, hT', hQ', Slice.slice_startPos,
    (Slice.Pos.splits_ofEqAppend he).copy_sliceTo_eq]

end Replace

end Tile.Construction.Select.StoreSpelling



end

-- source: Tile.Construction.Select.Transfer
section

set_option autoImplicit false

namespace Tile.Construction.Select.TraceTable

open Tile.Construction.Select.Select

end Tile.Construction.Select.TraceTable

namespace Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

namespace Data

section WithTable

variable (D : Data) (kt : List ℕ) (ot : List (List (Bool × ℕ)))

/-- The class-site check reads the stock only. -/
theorem withTable_completeB : (D.withTable kt ot).completeB = D.completeB := rfl

end WithTable

namespace TablesAgree

variable {R : List ℕ} {D E : Data}

section Scan

variable {σ : Type} [DecidableEq σ]

end Scan

end TablesAgree

end Data

end Tile.Construction.Select.Select



end

-- source: Tile.Construction.Select.StoreSpellingClass
section

set_option autoImplicit false

namespace Tile.Construction.Select.StoreSpelling

open Tile.Construction.Family.SelectSpelling Tile.Construction.Prefix.Q6ECodebook

open Tile.Construction.Native.CommonSelectSourceDecoder (StateName)

open Tile.Construction.Select.Select (Label)

theorem noStartIn_of_noByte' {p pat : String} (b : UInt8) (h0 : 0 < pat.toByteArray.size)
    (hb : pat.toByteArray[0]'h0 = b) (hp : NoByte b p) : NoStartIn p pat :=
  noStartIn_of_noByte h0 (hb ▸ hp)

theorem noStartIn_append' {p q pat : String} (b : UInt8) (h0 : 0 < pat.toByteArray.size)
    (hb : pat.toByteArray[0]'h0 = b) (hp : NoStartIn p pat) (hq : NoByte b q) :
    NoStartIn (p ++ q) pat :=
  noStartIn_append h0 hp (hb ▸ hq)

theorem h0BF : 0 < "BF0".toByteArray.size := by decide

theorem hbBF : "BF0".toByteArray[0]'h0BF = 66 := by decide

theorem h0FUP : 0 < "FUP0".toByteArray.size := by decide

theorem hbFUP : "FUP0".toByteArray[0]'h0FUP = 70 := by decide

theorem h0P0 : 0 < "{0}".toByteArray.size := by decide

theorem hbP0 : "{0}".toByteArray[0]'h0P0 = 123 := by decide

theorem h0P1 : 0 < "{1}".toByteArray.size := by decide

theorem hbP1 : "{1}".toByteArray[0]'h0P1 = 123 := by decide

/-- The side prefix `c43-r1-BFd` admits no start of `FUP0`. -/
theorem prefix_noFUP : ∀ n < 4, NoStartIn ("c43-r1-" ++ ("BF" ++ toString n)) "FUP0" := by
  decide +kernel

/-- `c43-r1-BF0` and a head `Q` without `B`, `F`: the side changes and the head is kept. -/
theorem side_bf (d : Fin 4) (Q R : String) (hB : NoByte 66 Q) (hF : NoByte 70 Q) :
    ∃ R', sideSpell d ("c43-r1-BF0" ++ Q ++ R) =
      "c43-r1-" ++ ("BF" ++ toString d.val) ++ Q ++ R' := by
  unfold sideSpell
  have e : "c43-r1-BF0" ++ Q ++ R = "c43-r1-" ++ ("BF0" ++ (Q ++ R)) := by
    rw [show ("c43-r1-BF0" : String) = "c43-r1-" ++ "BF0" by decide]
    simp only [String.append_assoc]
  rw [e]
  obtain ⟨T1, h1⟩ := replace_hit_keep "c43-r1-" "BF0" Q R ("BF" ++ toString d.val) (by decide)
    (by decide +kernel) (noStartIn_of_noByte' 66 h0BF hbBF hB)
  rw [h1]
  have e2 : "c43-r1-" ++ (("BF" ++ toString d.val) ++ (Q ++ T1)) =
      ("c43-r1-" ++ ("BF" ++ toString d.val) ++ Q) ++ T1 := by
    simp only [String.append_assoc]
  rw [e2]
  exact replace_keep _ T1 "FUP0" _ (by decide)
    (noStartIn_append' 70 h0FUP hbFUP (prefix_noFUP d.val d.isLt) hF)

end Tile.Construction.Select.StoreSpelling



end

-- source: Tile.Construction.Select.SpellHead
section

set_option autoImplicit false

namespace Tile.Construction.Select.StoreSpelling

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Select.Select (Label)

/-- `nativeSpell?` at a template class returns one of its three substitution forms. -/
theorem nativeSpell_of_template (odd : Bool) (l : Label) (e : Nat × Bool × String) (v : String)
    (ht : (if odd then oddTemplates else evenTemplates)[l.1]? = some e)
    (h : nativeSpell? odd l = some v) :
    v = e.2.2 ∨ (∃ x : String, v = e.2.2.replace "{0}" x) ∨
      ∃ x y : String, v = (e.2.2.replace "{0}" x).replace "{1}" y := by
  unfold nativeSpell? at h
  generalize (if odd then oddTemplates else evenTemplates) = T at h ht
  generalize (if odd then oddPrivate else evenPrivate) = P at h
  dsimp only at h
  rw [ht] at h
  obtain ⟨ar, km, t⟩ := e
  dsimp only at h ⊢
  split at h
  · exact Or.inl (Option.some.inj h).symm
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨x, -, hx⟩ := h
    exact Or.inr (Or.inl ⟨x, (Option.some.inj hx).symm⟩)
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨x, -, y, -, hv⟩ := h
    exact Or.inr (Or.inr ⟨x, y, (Option.some.inj hv).symm⟩)
  · cases h

end Tile.Construction.Select.StoreSpelling



end

-- source: Tile.Construction.Select.ReachTable
section

set_option autoImplicit false

namespace Tile.Construction.Select.ReachTable

open Tile.Construction.Select.Select

/-- A row of `D` comes from an option of its source state. -/
theorem row_opt (D : Data) (r : Row) (hr : r ∈ D.rows) :
    ∃ o ∈ D.opts r.s r.b, r.t = o.2 := by
  unfold Data.rows at hr
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_cons,
    List.not_mem_nil, or_false] at hr
  obtain ⟨s, -, b, -, o, ho, rfl⟩ := hr
  exact ⟨o, ho, rfl⟩

end Tile.Construction.Select.ReachTable



end

-- source: Tile.Construction.Select.Certificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

theorem data_opts : data.optTable.all (fun l => decide (1 ≤ l.length) && decide (l.length ≤ 2) &&
    l.all fun o => decide (o.2 < data.n)) = true := by decide +kernel

end Tile.Construction.Select.Select.BF



end

-- source: Tile.Construction.Select.StockSpell
section

set_option autoImplicit false

namespace Tile.Construction.Select.StoreSpelling

open Tile.ATAM Tile.Geometry

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Select.Select

open Tile.Checker.FiniteSingletonTrace (directions mem_directions)

/-- Twelve fixed names, one per used state number (`stationPositiveQOrder_size`), and `halt`. -/
theorem keyNames_size : keyNames.size = 2912 := by
  have h := stationPositiveQOrder_size
  simp [stationPositiveQOrder] at h
  simp [keyNames, h]

theorem stationNames_size : stationNames.size = 2904 := by
  unfold stationNames
  rw [Array.size_map, stationStateNames_size]

/-- A label whose template has its arity (at most `2`) and whose values index the template's
name table is spelled. -/
theorem nativeSpell_isSome (odd : Bool) (l : Label) (ar : Nat) (km : Bool) (t : String)
    (ht : (if odd then oddTemplates else evenTemplates)[l.1]? = some (ar, km, t))
    (hlen : l.2.length = ar) (hle : ar ≤ 2)
    (hn : ∀ a ∈ l.2, a < (if km then keyNames else stationNames).size) :
    ∃ v, nativeSpell? odd l = some v := by
  unfold nativeSpell?
  generalize (if odd then oddTemplates else evenTemplates) = T at ht ⊢
  generalize (if odd then oddPrivate else evenPrivate) = P
  dsimp only
  rw [ht]
  dsimp only
  generalize (if km = true then keyNames else stationNames) = N at hn ⊢
  obtain ⟨c, vs⟩ := l
  dsimp only at hlen hn ⊢
  rcases vs with _ | ⟨a, _ | ⟨b, _ | ⟨e, rest⟩⟩⟩
  · simp only [List.length_nil] at hlen
    subst hlen
    exact ⟨_, rfl⟩
  · simp only [List.length_cons, List.length_nil] at hlen
    subst hlen
    have ha := hn a (by simp)
    exact ⟨t.replace "{0}" N[a], by simp [Array.getElem?_eq_getElem ha]⟩
  · simp only [List.length_cons, List.length_nil] at hlen
    subst hlen
    have ha := hn a (by simp)
    have hb := hn b (by simp)
    exact ⟨(t.replace "{0}" N[a]).replace "{1}" N[b],
      by simp [Array.getElem?_eq_getElem ha, Array.getElem?_eq_getElem hb]⟩
  · simp only [List.length_cons] at hlen
    omega

/-- `spell_head` when `nativeSpell?` succeeds. -/
theorem spell_head_some (odd : Bool) (d : Fin 4) (l : Label) (Q R : String) (ar : Nat)
    (km : Bool) (ht : (if odd then oddTemplates else evenTemplates)[l.1]? =
      some (ar, km, "c43-r1-BF0" ++ Q ++ R))
    (hQ : NoB Q) (v : String) (hv : nativeSpell? odd l = some v) :
    ∃ R', spell d (odd, l) = "c43-r1-" ++ ("BF" ++ toString d.val) ++ Q ++ R' := by
  unfold spell
  rw [hv, Option.getD_some]
  have hn : NoByte 123 ("c43-r1-BF0" ++ Q) := NoByte.append (by decide) hQ.1
  have n0 := noStartIn_of_noByte' 123 h0P0 hbP0 hn
  have n1 := noStartIn_of_noByte' 123 h0P1 hbP1 hn
  have hkeep : ∃ R1, v = "c43-r1-BF0" ++ Q ++ R1 := by
    rcases nativeSpell_of_template odd l _ v ht hv with rfl | ⟨x, rfl⟩ | ⟨x, y, rfl⟩
    · exact ⟨R, rfl⟩
    · exact replace_keep _ R "{0}" x (by decide) n0
    · obtain ⟨R1, h1⟩ := replace_keep _ R "{0}" x (by decide) n0
      rw [h1]
      exact replace_keep _ R1 "{1}" y (by decide) n1
  obtain ⟨R1, rfl⟩ := hkeep
  exact side_bf d Q R1 hQ.2.1 hQ.2.2

end Tile.Construction.Select.StoreSpelling



end

-- source: Tile.Construction.Select.BF0oCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF0o

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

theorem data_opts : data.optTable.all (fun l => decide (1 ≤ l.length) && decide (l.length ≤ 2) &&
    l.all fun o => decide (o.2 < data.n)) = true :=
  BF.data_opts

/-- **The class sites of the BF0o stock are complete.** -/
theorem data_complete : data.completeB = true := by decide +kernel

end Tile.Construction.Select.Select.BF0o



end

-- source: Tile.Construction.Select.BF1oCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF1o

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF1o data is the `BF0o` stock with the BF1o machine tables.** -/
theorem data_eq : data = BF0o.data.withTable BF1o.keyTable BF1o.optTable := id rfl

/-- All BF tables have the same key table. -/
theorem keyTable_eq : BF1o.keyTable = BF0o.keyTable := id rfl

/-- Any row invariant transfers through the three source-side rewires. -/
theorem data_optAll (p : List (Bool × Nat) → Bool)
    (base : BF.data.optTable.all p = true)
    (bit0 : BFSide.bit0Rows.all (fun row => p row.2) = true)
    (bit1 : BFSide.bit1Rows.all (fun row => p row.2) = true) :
    data.optTable.all p = true :=
  BFSide.optTable_all p BF.optTable 1 base bit0 bit1

theorem data_opts : data.optTable.all (fun l => decide (1 ≤ l.length) && decide (l.length ≤ 2) &&
    l.all fun o => decide (o.2 < data.n)) = true := by
  apply data_optAll
  · exact BF0o.data_opts
  · change (BFSide.bit0Rows.all fun row =>
      decide (1 ≤ row.2.length) && decide (row.2.length ≤ 2) &&
        row.2.all fun o => decide (o.2 < 2904)) = true
    decide
  · change (BFSide.bit1Rows.all fun row =>
      decide (1 ≤ row.2.length) && decide (row.2.length ≤ 2) &&
        row.2.all fun o => decide (o.2 < 2904)) = true
    decide

/-- **The class sites of the BF1o stock are complete** (the `BF0o` stock). -/
theorem data_complete : data.completeB = true := by
  rw [data_eq, Data.withTable_completeB]
  exact BF0o.data_complete

end Tile.Construction.Select.Select.BF1o



end

-- source: Tile.Construction.Select.BF2oCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF2o

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF2o data is the `BF0o` stock with the BF2o machine tables.** -/
theorem data_eq : data = BF0o.data.withTable BF2o.keyTable BF2o.optTable := id rfl

/-- Any row invariant transfers through the three source-side rewires. -/
theorem data_optAll (p : List (Bool × Nat) → Bool)
    (base : BF.data.optTable.all p = true)
    (bit0 : BFSide.bit0Rows.all (fun row => p row.2) = true)
    (bit1 : BFSide.bit1Rows.all (fun row => p row.2) = true) :
    data.optTable.all p = true :=
  BFSide.optTable_all p BF.optTable 2 base bit0 bit1

theorem data_opts : data.optTable.all (fun l => decide (1 ≤ l.length) && decide (l.length ≤ 2) &&
    l.all fun o => decide (o.2 < data.n)) = true := by
  apply data_optAll
  · exact BF0o.data_opts
  · change (BFSide.bit0Rows.all fun row =>
      decide (1 ≤ row.2.length) && decide (row.2.length ≤ 2) &&
        row.2.all fun o => decide (o.2 < 2904)) = true
    decide
  · change (BFSide.bit1Rows.all fun row =>
      decide (1 ≤ row.2.length) && decide (row.2.length ≤ 2) &&
        row.2.all fun o => decide (o.2 < 2904)) = true
    decide

/-- **The class sites of the BF2o stock are complete** (the `BF0o` stock). -/
theorem data_complete : data.completeB = true := by
  rw [data_eq, Data.withTable_completeB]
  exact BF0o.data_complete

end Tile.Construction.Select.Select.BF2o



end

-- source: Tile.Construction.Select.BF3oCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF3o

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF3o data is the `BF0o` stock with the BF3o machine tables.** -/
theorem data_eq : data = BF0o.data.withTable BF3o.keyTable BF3o.optTable := id rfl

/-- All BF tables have the same key table. -/
theorem keyTable_eq : BF3o.keyTable = BF0o.keyTable := id rfl

/-- Any row invariant transfers through the three source-side rewires. -/
theorem data_optAll (p : List (Bool × Nat) → Bool)
    (base : BF.data.optTable.all p = true)
    (bit0 : BFSide.bit0Rows.all (fun row => p row.2) = true)
    (bit1 : BFSide.bit1Rows.all (fun row => p row.2) = true) :
    data.optTable.all p = true :=
  BFSide.optTable_all p BF.optTable 3 base bit0 bit1

theorem data_opts : data.optTable.all (fun l => decide (1 ≤ l.length) && decide (l.length ≤ 2) &&
    l.all fun o => decide (o.2 < data.n)) = true := by
  apply data_optAll
  · exact BF0o.data_opts
  · change (BFSide.bit0Rows.all fun row =>
      decide (1 ≤ row.2.length) && decide (row.2.length ≤ 2) &&
        row.2.all fun o => decide (o.2 < 2904)) = true
    decide
  · change (BFSide.bit1Rows.all fun row =>
      decide (1 ≤ row.2.length) && decide (row.2.length ≤ 2) &&
        row.2.all fun o => decide (o.2 < 2904)) = true
    decide

/-- **The class sites of the BF3o stock are complete** (the `BF0o` stock). -/
theorem data_complete : data.completeB = true := by
  rw [data_eq, Data.withTable_completeB]
  exact BF0o.data_complete

end Tile.Construction.Select.Select.BF3o



end

-- source: Tile.Construction.Passes.Cbp.Elbow
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.Elbow

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Construction.Select.Select

theorem tile_elbow (D : Data) (κ : Kind) (r : Row) : D.elbow.tile κ r = D.tile κ r := rfl

end Tile.Construction.Passes.Cbp.Elbow



end

-- source: Tile.Construction.Select.OddSpell
section

set_option autoImplicit false

namespace Tile.Construction.Select.StoreSpelling

open Tile.ATAM Tile.Geometry Tile.Construction.Prefix.Q6ECodebook

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Select.Select

open Tile.Checker.FiniteSingletonTrace (directions mem_directions)

theorem faceOKP_spec {odd : Bool} {c : ℕ} {A : List Sel} (h : faceOKP odd c A = true) :
    ∃ ar km t, (if odd then oddTemplates else evenTemplates)[c]? = some (ar, km, t) ∧ A.length =
        ar ∧ ar ≤ 2 ∧
      (km = true → ∀ a ∈ A, a = Sel.key) ∧ (km = false → ∀ a ∈ A, a ≠ Sel.key) := by
  unfold faceOKP at h
  split at h
  · rename_i ar km t ht
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    refine ⟨ar, km, t, ht, h1, h2, fun hk => ?_, fun hk => ?_⟩
    · subst hk
      simpa using h3
    · subst hk
      simpa using h3
  · cases h

/-- **Every stock label is spelled from a template** (either parity). -/
theorem stock_validP (odd : Bool) (D : Data) (hc : stockCheckP odd D = true) (l : Label)
    (hl : ∃ s ∈ D.stock, ∃ e, s e = some l) :
    (∃ e', (if odd then oddTemplates else evenTemplates)[l.1]? = some e') ∧ ∃ v,
        nativeSpell? odd l = some v := by
  unfold stockCheckP at hc
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hslots, hextras⟩, hkeys⟩, hopts⟩, hn⟩ := hc
  obtain ⟨s, hs, e, hse⟩ := hl
  unfold Data.stock at hs
  rw [List.mem_toFinset, List.mem_append, List.mem_flatMap] at hs
  rcases hs with ⟨r, hr, hsr⟩ | hs
  · unfold Data.stationTiles at hsr
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hsr
    unfold Data.tile at hse
    obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.mp hse
    have hbb : (r.b, r.bp) ∈ shapes := by
      cases r.b <;> cases r.bp <;> simp [shapes]
    have h1 := hslots _ hbb x hx e (mem_directions e)
    simp only [hf] at h1
    obtain ⟨ar, km, t, ht, hlen, hle, hkm, hnkm⟩ := faceOKP_spec h1
    refine ⟨⟨_, ht⟩, nativeSpell_isSome odd _ ar km t ht
      (by simpa using hlen) hle ?_⟩
    intro a ha
    obtain ⟨sl, hsl, rfl⟩ := List.mem_map.mp ha
    obtain ⟨o, ho, hto⟩ := Tile.Construction.Select.ReachTable.row_opt D r hr
    have hrs : r.s < D.n := by
      unfold Data.rows at hr
      simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_cons,
        List.not_mem_nil, or_false] at hr
      obtain ⟨s', hs', b', -, o', -, rfl⟩ := hr
      exact hs'
    have hrt : r.t < 2904 := by
      rw [hto]
      unfold Data.opts at ho
      rw [List.getD_eq_getElem?_getD] at ho
      cases hget : D.optTable[2 * r.s + r.b.toNat]? with
      | none => rw [hget] at ho; simp at ho
      | some os =>
        rw [hget] at ho
        exact hopts os (List.mem_of_getElem? hget) o ho
    cases km
    · have hne := hnkm rfl sl hsl
      simp only [Bool.false_eq_true, ↓reduceIte, stationNames_size]
      cases sl with
      | s => simp only [evalSel]; omega
      | t => simp only [evalSel]; omega
      | key => exact absurd rfl hne
    · have heq := hkm rfl sl hsl
      subst heq
      simp only [↓reduceIte, keyNames_size, evalSel]
      unfold Data.keyOf
      rw [List.getD_eq_getElem?_getD]
      cases hget : D.keyTable[r.t]? with
      | none => simp
      | some k => simpa using hkeys k (List.mem_of_getElem? hget)
  · have h1 := hextras s hs e (mem_directions e)
    rw [hse] at h1
    simp only [Bool.and_eq_true, Option.isSome_iff_exists] at h1
    exact h1

theorem stockCheckP_BF0o : stockCheckP true BF0o.data.elbow = true := by decide +kernel

/-- **The stock check with other machine tables.**  The check reads the shapes and the extras
(kept by `Data.withTable`), the key table (here the base's), the option targets and the size; the
option targets of the new table are bounded by the size, and the base check bounds the size. -/
theorem stockCheckP_withTable (odd : Bool) (D : Data) (kt : List ℕ)
    (ot : List (List (Bool × ℕ))) (hD : stockCheckP odd D.elbow = true) (hk : kt = D.keyTable)
    (ho : ot.all (fun l => decide (1 ≤ l.length) && decide (l.length ≤ 2) &&
      l.all fun o => decide (o.2 < D.n)) = true) :
    stockCheckP odd (D.withTable kt ot).elbow = true := by
  subst hk
  unfold stockCheckP at hD ⊢
  simp only [Bool.and_eq_true] at hD ⊢
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, -⟩, h5⟩ := hD
  have hn : D.n ≤ 2904 := of_decide_eq_true h5
  refine ⟨⟨⟨⟨h1, h2⟩, h3⟩, ?_⟩, h5⟩
  rw [List.all_eq_true] at ho ⊢
  intro os hos
  have h := ho os hos
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h ⊢
  intro o hoo
  have := h.2 o hoo
  omega

/-- The sides `1`, `2`, `3` are the `BF0o` stock with their own machine tables
(`BF{d}o.data_eq`, `keyTable_eq`, `data_opts`). -/
theorem stockCheckP_BF1o : stockCheckP true BF1o.data.elbow = true := by
  rw [BF1o.data_eq]
  exact stockCheckP_withTable true _ _ _ stockCheckP_BF0o BF1o.keyTable_eq BF1o.data_opts

theorem stockCheckP_BF2o : stockCheckP true BF2o.data.elbow = true := by
  rw [BF2o.data_eq]
  exact stockCheckP_withTable true _ _ _ stockCheckP_BF0o BF2o.keyTable_eq BF2o.data_opts

theorem stockCheckP_BF3o : stockCheckP true BF3o.data.elbow = true := by
  rw [BF3o.data_eq]
  exact stockCheckP_withTable true _ _ _ stockCheckP_BF0o BF3o.keyTable_eq BF3o.data_opts

end Tile.Construction.Select.StoreSpelling



end

-- source: Tile.Construction.Orientation.OddReset
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.OddReset

open Tile.ATAM Tile.Geometry

open Tile.Checker

open Tile.Checker.CBPDescriptor

open Tile.Construction.Select.Select

open Tile.Construction.Family.SelectSpelling

theorem original_station_tree_ok :
    stationTreeOK oddTemplatesDescTree = true := by
  rfl

theorem prefix_to_string (a b : String)
    (h : a.toList <+: b.toList) :
    ∃ R, b = a ++ R := by
  rcases h with ⟨cs, hcs⟩
  refine ⟨String.ofList cs, ?_⟩
  apply String.toList_injective
  simpa only [String.toList_append, String.toList_ofList] using hcs.symm

theorem north_suffix (h : Head)
    (he : h ≠ .edge) (hg : h ≠ .guide) (hr : h ≠ .reset) :
    ∃ R, h.suffix = "north[" ++ R := by
  apply prefix_to_string
  cases h <;> simp_all [Head.suffix] <;> decide

theorem odd_store_north (r : StoreRole true) :
    ∃ R, r.text = "c43-r1-BF0:north[" ++ R := by
  apply prefix_to_string
  cases r <;> decide

open Tile.Construction.Family.SelectKeyedRoute (parityName phaseName keyName)

theorem odd_first_four_sites_empty
    (k : Fin 4) (c : Nat) (hc : c < 4) :
    (Tile.Construction.Family.Select.oddData k).sitesOf c = [] := by
  fin_cases k <;> interval_cases c <;> rfl

theorem odd_source_complete (k : Fin 4) :
    (Tile.Construction.Family.Select.oddData k).Complete := by
  fin_cases k
  · exact Data.complete_of_completeB _ BF0o.data_complete
  · exact Data.complete_of_completeB _ BF1o.data_complete
  · exact Data.complete_of_completeB _ BF2o.data_complete
  · exact Data.complete_of_completeB _ BF3o.data_complete

theorem good_none : GoodFace none := by
  intro c v h
  cases h

theorem good_sa (κ : Kind) (h : GoodKind κ) :
    GoodKind (Tile.Construction.Passes.Cbp.Elbow.saKind κ) := by
  rcases h with ⟨hm, hp, hym, hyp, hzm, hzp⟩
  exact ⟨good_none, hp, hym, hyp, hzm, hm⟩

theorem good_elbow (a b : Kind)
    (ha : GoodKind a) (hb : GoodKind b) :
    GoodKind (Tile.Construction.Passes.Cbp.Elbow.elbowKind a b) := by
  rcases ha with ⟨ham, hap, haym, hayp, hazm, hazp⟩
  rcases hb with ⟨hbm, hbp, hbym, hbyp, hbzm, hbpz⟩
  exact ⟨hbpz, good_none, good_none, good_none, ham, good_none⟩

theorem good_sb (a b : Kind)
    (ha : GoodKind a) (hb : GoodKind b) :
    GoodKind (Tile.Construction.Passes.Cbp.Elbow.sbKind a b) := by
  rcases ha with ⟨ham, hap, haym, hayp, hazm, hazp⟩
  rcases hb with ⟨hbm, hbp, hbym, hbyp, hbzm, hbpz⟩
  exact ⟨hbm, hazp, hbym, hbyp, good_none, hbpz⟩

theorem elbowSlots_good (xs : List Slot)
    (h : ∀ x ∈ xs, GoodKind x.2.1) :
    ∀ x ∈ Tile.Construction.Passes.Cbp.Elbow.elbowSlots xs, GoodKind x.2.1 := by
  induction xs with
  | nil =>
      intro x hx
      simp [Tile.Construction.Passes.Cbp.Elbow.elbowSlots] at hx
  | cons a xs ih =>
      cases xs with
      | nil =>
          simpa [Tile.Construction.Passes.Cbp.Elbow.elbowSlots] using h
      | cons b ys =>
          cases ys with
          | nil =>
              simpa [Tile.Construction.Passes.Cbp.Elbow.elbowSlots] using h
          | cons c rest =>
              by_cases hm : Tile.Construction.Passes.Cbp.Elbow.storeMatch a b c
              · have heq :
                    Tile.Construction.Passes.Cbp.Elbow.elbowSlots (a :: b :: c :: rest) =
                      (a.1, Tile.Construction.Passes.Cbp.Elbow.saKind a.2.1, a.2.2) ::
                      (a.1 + Tile.Construction.Select.Select.pos 0 0 1,
                        Tile.Construction.Passes.Cbp.Elbow.elbowKind a.2.1 b.2.1, b.2.2) ::
                      (c.1, Tile.Construction.Passes.Cbp.Elbow.sbKind b.2.1 c.2.1, c.2.2) ::
                      rest := by
                    simp [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, hm]
                intro x hx
                rw [heq] at hx
                simp only [List.mem_cons] at hx
                rcases hx with hxa | hxb | hxc | hrest
                · subst x
                  exact good_sa _ (h a (by simp))
                · subst x
                  exact good_elbow _ _
                    (h a (by simp)) (h b (by simp))
                · subst x
                  exact good_sb _ _
                    (h b (by simp)) (h c (by simp))
                · exact h x (by simp [hrest])
              · have heq :
                    Tile.Construction.Passes.Cbp.Elbow.elbowSlots (a :: b :: c :: rest) =
                      a :: Tile.Construction.Passes.Cbp.Elbow.elbowSlots (b :: c :: rest) := by
                    simp [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, hm]
                intro x hx
                rw [heq] at hx
                rcases List.mem_cons.mp hx with hxa | hx
                · subst x
                  exact h a (by simp)
                · exact ih (by
                    intro y hy
                    exact h y (by simp [hy])) x hx

theorem good_source_slot (k : Fin 4) (b bp : Bool)
    (x : Slot)
    (hx : x ∈ (Tile.Construction.Family.Select.oddData k).slots b bp) :
    GoodKind x.2.1 := by
  let D : Data := Tile.Construction.Family.Select.oddData k
  have hcomplete : D.Complete := odd_source_complete k
  have good_dir (q : Direction 3) (c : Nat) (v : List Sel)
      (hf : x.2.1.face q = some (c, v)) : 4 ≤ c := by
    by_contra hn
    have hlt : c < 4 := by omega
    have hc : x.2.1.classAt q = some c := by
      simp [Kind.classAt, hf]
    have hs := (hcomplete.slots b bp x hx q c hc).2
    have hnil : D.sitesOf c = [] := odd_first_four_sites_empty k c hlt
    rw [hnil] at hs
    cases hs
  unfold GoodKind
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c v hf
    apply good_dir xm c v
    simpa [Kind.face, xm, xp, ym, yp, zm, zp] using hf
  · intro c v hf
    apply good_dir xp c v
    simpa [Kind.face, xm, xp, ym, yp, zm, zp] using hf
  · intro c v hf
    apply good_dir ym c v
    simpa [Kind.face, xm, xp, ym, yp, zm, zp] using hf
  · intro c v hf
    apply good_dir yp c v
    simpa [Kind.face, xm, xp, ym, yp, zm, zp] using hf
  · intro c v hf
    apply good_dir zm c v
    simpa [Kind.face, xm, xp, ym, yp, zm, zp] using hf
  · intro c v hf
    apply good_dir zp c v
    simpa [Kind.face, xm, xp, ym, yp, zm, zp] using hf

theorem good_kind_class (κ : Kind) (hg : GoodKind κ)
    (q : Direction 3) (c : Nat)
    (hc : κ.classAt q = some c) : 4 ≤ c := by
  have hface : GoodFace (κ.face q) := by
    unfold Kind.face
    split_ifs <;>
      first
      | exact hg.1
      | exact hg.2.1
      | exact hg.2.2.1
      | exact hg.2.2.2.1
      | exact hg.2.2.2.2.1
      | exact hg.2.2.2.2.2
  cases hf : κ.face q with
  | none =>
      simp [Kind.classAt, hf] at hc
  | some v =>
      rcases v with ⟨b, vs⟩
      have hbc : b = c := by
        simpa [Kind.classAt, hf] using hc
      subst c
      exact hface b vs hf

/-- Strong exact station-face bound after the ORIGINAL elbowSlots rewrite. -/
theorem odd_original_slot_class_ge_four
    (k : Fin 4) (r : Row)
    (x : Slot)
    (hx : x ∈ Tile.Construction.Passes.Cbp.Elbow.elbowSlots
      ((Tile.Construction.Family.Select.oddData k).slots r.b r.bp))
    (q : Direction 3) (l : Label)
    (hf : ((Tile.Construction.Family.Select.oddData k).tile x.2.1 r) q = some l) :
    4 ≤ l.1 := by
  let D : Data := Tile.Construction.Family.Select.oddData k
  have hg : GoodKind x.2.1 :=
    elbowSlots_good (D.slots r.b r.bp)
      (fun y hy => good_source_slot k r.b r.bp y hy) x hx
  change (x.2.1.face q).map
    (fun f => (f.1, f.2.map (evalSel D.keyOf r))) = some l at hf
  obtain ⟨f, hf0, hvalue⟩ := Option.map_eq_some_iff.mp hf
  have hfst : f.1 = l.1 := congrArg Prod.fst hvalue
  have hclass : x.2.1.classAt q = some l.1 := by
    simp only [Kind.classAt, hf0, Option.map_some]
    exact congrArg some hfst
  exact good_kind_class _ hg q l.1 hclass

theorem station_node_heads {i : Nat} (d : Template true i)
    (hd : stationNodeOK d = true) :
    i < 4 ∨ StationHeads (Template.render i d).2.2 := by
  cases d with
  | nonStore ar km h body =>
      by_cases he : h = .edge
      · subst h
        by_cases hi : i < 4
        · exact Or.inl hi
        · have hp : "dge[guide,o,".toList <+: body.toList := by
            simpa only [stationNodeOK, Bool.or_eq_true, decide_eq_true_eq, hi, false_or] using hd
          obtain ⟨R, hR⟩ :=
            prefix_to_string "dge[guide,o," body hp
          subst body
          exact Or.inr (Or.inl
            ⟨R, by
              simp only [Template.render, Head.text, Head.suffix, ←String.append_assoc]
              rfl⟩)
      by_cases hg : h = .guide
      · subst h
        exact Or.inr (Or.inr (Or.inl
          ⟨body, by simp [Template.render, Head.text, Head.suffix]⟩))
      by_cases hr : h = .reset
      · subst h
        have hb : body = "eset-start[o,{0}]" := by
          simpa [stationNodeOK] using hd
        subst body
        exact Or.inr (Or.inr (Or.inr (Or.inr
          ⟨"{0}]", by simp [Template.render, Head.text, Head.suffix]⟩)))
      obtain ⟨R, hR⟩ := north_suffix h he hg hr
      exact Or.inr (Or.inr (Or.inr (Or.inl
        ⟨R ++ body, by
          simp only [Template.render, Head.text, hR,
            ← String.append_assoc]
          rfl⟩)))
  | store role =>
      obtain ⟨R, hR⟩ := odd_store_north role
      exact Or.inr (Or.inr (Or.inr (Or.inl
        ⟨R, by simpa [Template.render] using hR⟩)))

theorem stationTree_get_heads :
    {lo n : Nat} → (t : LocatedTree (Template true) lo n) →
      stationTreeOK t = true → ∀ i v,
        (t.render (fun i d => Template.render i d)).get? i = some v →
        lo + i < 4 ∨ StationHeads v.2.2 := by
  intro lo n t ht
  induction t with
  | leaf =>
      intro i v hv
      simp [LocatedTree.render, IndexTree.T.get?] at hv
  | @node lo nl nr l d r ihl ihr =>
      have hp : stationTreeOK l = true ∧
          stationNodeOK d = true ∧ stationTreeOK r = true := by
        simpa only [stationTreeOK, Bool.and_eq_true, and_assoc] using ht
      intro i v hv
      simp only [LocatedTree.render, IndexTree.T.get?,
        LocatedTree.render_size] at hv
      split_ifs at hv with hlt heq
      · exact ihl hp.1 i v hv
      · have hd : Template.render (lo + nl) d = v :=
          Option.some.inj hv
        subst v
        simpa only [heq] using station_node_heads d hp.2.1
      · have hh := ihr hp.2.2 (i - nl - 1) v hv
        have hi :
            lo + nl + 1 + (i - nl - 1) = lo + i := by omega
        simpa only [hi] using hh

theorem original_station_template_heads
    (c ar : Nat) (km : Bool) (t : String)
    (hc : 4 ≤ c)
    (ht : oddTemplates[c]? = some (ar, km, t)) :
    StationHeads t := by
  change ((oddTemplatesDescTree.render
      (fun i d => Template.render i d)).toList.toArray)[c]? =
      some (ar, km, t) at ht
  rw [LocatedTree.array_lookup_eq
      (fun i d => Template.render i d) oddTemplatesDescTree c] at ht
  rcases stationTree_get_heads oddTemplatesDescTree
      original_station_tree_ok c (ar, km, t) ht with hsmall | hhead
  · omega
  · exact hhead

theorem station_spelled
    (k : Fin 4) (l : Label) (ar : Nat) (km : Bool)
    (t v : String) (hc : 4 ≤ l.1)
    (ht : oddTemplates[l.1]? = some (ar, km, t))
    (hv : nativeSpell? true l = some v) :
    ∃ Q ∈ stationPrefix, ∃ R,
      spell k (true, l) = sideBase k ++ Q ++ R := by
  have emit (Q R : String) (hQ : Q ∈ stationPrefix)
      (he : t = "c43-r1-BF0" ++ Q ++ R) :
      ∃ Q ∈ stationPrefix, ∃ S,
        spell k (true, l) = sideBase k ++ Q ++ S := by
    have htt : oddTemplates[l.1]? =
        some (ar, km, "c43-r1-BF0" ++ Q ++ R) := by
      simpa only [he] using ht
    have hQB : Tile.Construction.Select.StoreSpelling.NoB Q := by
      simp only [stationPrefix, List.mem_cons,
        List.not_mem_nil, or_false] at hQ
      rcases hQ with rfl | rfl | rfl | rfl <;> decide
    obtain ⟨S, hs⟩ := Tile.Construction.Select.StoreSpelling.spell_head_some
      true k l Q R ar km (by simpa using htt) hQB v hv
    exact ⟨Q, hQ, S,
      by simpa only [sideBase, String.append_assoc] using hs⟩
  rcases original_station_template_heads l.1 ar km t hc ht with
    ⟨R, hR⟩ | ⟨R, hR⟩ | ⟨R, hR⟩ | ⟨R, hR⟩
  · exact emit ":edge[guide,o," R (by simp [stationPrefix]) hR
  · exact emit ":g" R (by simp [stationPrefix]) hR
  · exact emit ":north[" R (by simp [stationPrefix]) hR
  · exact emit ":reset-start[o," R (by simp [stationPrefix]) hR

theorem original_odd_face_spelled
    (k : Fin 4) (r : Row)
    (hr : r ∈ (Tile.Construction.Family.Select.oddData k).rows)
    (x : Slot)
    (hx : x ∈ Tile.Construction.Passes.Cbp.Elbow.elbowSlots
      ((Tile.Construction.Family.Select.oddData k).slots r.b r.bp))
    (q : Direction 3) (l : Label)
    (hf : ((Tile.Construction.Family.Select.oddData k).tile x.2.1 r) q = some l) :
    ∃ Q ∈ stationPrefix, ∃ R,
      spell k (true, l) = sideBase k ++ Q ++ R := by
  let D : Data := Tile.Construction.Family.Select.oddData k
  have hcheck : Tile.Construction.Select.StoreSpelling.stockCheckP true D.elbow = true := by
    fin_cases k
    · simpa [D, Tile.Construction.Family.Select.oddData] using
        Tile.Construction.Select.StoreSpelling.stockCheckP_BF0o
    · simpa [D, Tile.Construction.Family.Select.oddData] using
        Tile.Construction.Select.StoreSpelling.stockCheckP_BF1o
    · simpa [D, Tile.Construction.Family.Select.oddData] using
        Tile.Construction.Select.StoreSpelling.stockCheckP_BF2o
    · simpa [D, Tile.Construction.Family.Select.oddData] using
        Tile.Construction.Select.StoreSpelling.stockCheckP_BF3o
  have hr' : r ∈ D.elbow.rows := by
    simpa only [Tile.Construction.Passes.Cbp.Elbow.rows_elbow] using hr
  have hx' : x ∈ D.elbow.slots r.b r.bp := hx
  have hs : D.elbow.tile x.2.1 r ∈ D.elbow.stock :=
    D.elbow.tile_mem_stock r hr' x hx'
  have hnative : D.elbow.tile x.2.1 r q = some l := by
    simpa only [Tile.Construction.Passes.Cbp.Elbow.tile_elbow] using hf
  obtain ⟨⟨entry, heTemplate⟩, ⟨v, hv⟩⟩ :=
    Tile.Construction.Select.StoreSpelling.stock_validP true D.elbow hcheck l
      ⟨D.elbow.tile x.2.1 r, hs, q, hnative⟩
  rcases entry with ⟨ar, km, t⟩
  have ht : oddTemplates[l.1]? = some (ar, km, t) := by
    simpa using heTemplate
  exact station_spelled k l ar km t v
    (odd_original_slot_class_ge_four k r x hx q l hf) ht hv

theorem route_spelled
    (k : Fin 4) (parity : Bool)
    (key : Tile.Construction.Family.SelectKeyedRoute.Key)
    (p : Tile.Construction.Family.SelectKeyedRoute.Port)
    (hp : p ≠ .launch) :
    ∃ S, Tile.Construction.Family.SelectKeyedRoute.spell k parity key p =
      sideBase k ++ routeHead p ++ S := by
  have str (t : String) : toString t = t := rfl
  cases p with
  | tailEdge i =>
      refine ⟨((((((toString (parityName parity)) ++ (toString ",")) ++ (toString (i.val))) ++ (toString "]#")) ++ (toString (keyName key))) : String), ?_⟩
      apply String.toList_injective
      simp [Tile.Construction.Family.SelectKeyedRoute.spell,
        Tile.Construction.Family.SelectKeyedRoute.stem,sideBase,routeHead,str,
        String.toList_append,List.append_assoc]
  | tailFork =>
      refine ⟨((((toString (parityName parity)) ++ (toString "]#")) ++ (toString (keyName key))) : String), ?_⟩
      apply String.toList_injective
      simp [Tile.Construction.Family.SelectKeyedRoute.spell,
        Tile.Construction.Family.SelectKeyedRoute.stem,sideBase,routeHead,str,
        String.toList_append,List.append_assoc]
  | resetLower ph =>
      refine ⟨((((((toString (parityName parity)) ++ (toString ",")) ++ (toString (phaseName ph))) ++ (toString "]#")) ++ (toString (keyName key))) : String), ?_⟩
      apply String.toList_injective
      simp [Tile.Construction.Family.SelectKeyedRoute.spell,
        Tile.Construction.Family.SelectKeyedRoute.stem,sideBase,routeHead,str,
        String.toList_append,List.append_assoc]
  | lowerEdge ph i =>
      refine ⟨((((((((toString (parityName parity)) ++ (toString ",")) ++ (toString (phaseName ph))) ++ (toString ",")) ++ (toString (i.val))) ++ (toString "]#")) ++ (toString (keyName key))) : String), ?_⟩
      apply String.toList_injective
      simp [Tile.Construction.Family.SelectKeyedRoute.spell,
        Tile.Construction.Family.SelectKeyedRoute.stem,sideBase,routeHead,str,
        String.toList_append,List.append_assoc]
  | resetWestIn =>
      refine ⟨((((toString (parityName parity)) ++ (toString "]#")) ++ (toString (keyName key))) : String), ?_⟩
      apply String.toList_injective
      simp [Tile.Construction.Family.SelectKeyedRoute.spell,
        Tile.Construction.Family.SelectKeyedRoute.stem,sideBase,routeHead,str,
        String.toList_append,List.append_assoc]
  | westEdge i =>
      refine ⟨((((((toString (parityName parity)) ++ (toString ",")) ++ (toString (i.val))) ++ (toString "]#")) ++ (toString (keyName key))) : String), ?_⟩
      apply String.toList_injective
      simp [Tile.Construction.Family.SelectKeyedRoute.spell,
        Tile.Construction.Family.SelectKeyedRoute.stem,sideBase,routeHead,str,
        String.toList_append,List.append_assoc]
  | resetArrive =>
      refine ⟨((((toString (parityName parity)) ++ (toString "]#")) ++ (toString (keyName key))) : String), ?_⟩
      apply String.toList_injective
      simp [Tile.Construction.Family.SelectKeyedRoute.spell,
        Tile.Construction.Family.SelectKeyedRoute.stem,sideBase,routeHead,str,
        String.toList_append,List.append_assoc]
  | resetUpper =>
      refine ⟨((((toString (parityName parity)) ++ (toString "]#")) ++ (toString (keyName key))) : String), ?_⟩
      apply String.toList_injective
      simp [Tile.Construction.Family.SelectKeyedRoute.spell,
        Tile.Construction.Family.SelectKeyedRoute.stem,sideBase,routeHead,str,
        String.toList_append,List.append_assoc]
  | headEdge i =>
      refine ⟨((((((toString (parityName parity)) ++ (toString ",")) ++ (toString (i.val))) ++ (toString "]#")) ++ (toString (keyName key))) : String), ?_⟩
      apply String.toList_injective
      simp [Tile.Construction.Family.SelectKeyedRoute.spell,
        Tile.Construction.Family.SelectKeyedRoute.stem,sideBase,routeHead,str,
        String.toList_append,List.append_assoc]
  | launch =>
      exact False.elim (hp rfl)

theorem head_disjoint
    (k : Fin 4) (Q : String) (hQ : Q ∈ stationPrefix)
    (p : Tile.Construction.Family.SelectKeyedRoute.Port)
    (hp : p ≠ .launch)
    (R S : String) (f j : Fin 4) :
    Tile.Construction.Frames.Frozen.label f (sideBase k ++ Q ++ R) ≠
    Tile.Construction.Frames.Frozen.label j (sideBase k ++ routeHead p ++ S) := by
  intro he
  have ht :
      (Q ++ (R ++ Tile.Construction.Frames.Frozen.suffix f)).toList =
      (routeHead p ++ (S ++ Tile.Construction.Frames.Frozen.suffix j)).toList := by
    have hh := congrArg String.toList he
    simp only [Tile.Construction.Frames.Frozen.label, String.toList_append,
      String.append_assoc, List.append_assoc] at hh ⊢
    exact List.append_cancel_left hh
  simp only [stationPrefix, List.mem_cons,
    List.not_mem_nil, or_false] at hQ
  rcases hQ with rfl | rfl | rfl | rfl
  all_goals
    cases p with
    | launch => exact False.elim (hp rfl)
    | tailEdge i => simp [routeHead, String.toList_append] at ht
    | tailFork => simp [routeHead, String.toList_append] at ht
    | resetLower ph => simp [routeHead, String.toList_append] at ht
    | lowerEdge ph i => simp [routeHead, String.toList_append] at ht
    | resetWestIn => simp [routeHead, String.toList_append] at ht
    | westEdge i => simp [routeHead, String.toList_append] at ht
    | resetArrive => simp [routeHead, String.toList_append] at ht
    | resetUpper => simp [routeHead, String.toList_append] at ht
    | headEdge i => simp [routeHead, String.toList_append] at ht

/-- Exact stronger rendered theorem: same original r and post-elbow x,
    arbitrary physical e, keyed parity/key/Port and independent frame j.
    No equality between full tiles is deduced from a label equality. -/
theorem oddOriginalStation_no_keyed_nonlaunch_proof
    (k : Fin 4) (r : Row)
    (hr : r ∈ (Tile.Construction.Family.Select.oddData k).rows)
    (x : Slot)
    (hx : x ∈ Tile.Construction.Passes.Cbp.Elbow.elbowSlots
      ((Tile.Construction.Family.Select.oddData k).slots r.b r.bp))
    (e : Direction 3)
    (parity : Bool)
    (key : Tile.Construction.Family.SelectKeyedRoute.Key)
    (p : Tile.Construction.Family.SelectKeyedRoute.Port)
    (hp : p ≠ .launch)
    (j : Fin 4) :
    Tile.Construction.Native.SelectClassifier.renderSelect k true
      ((Tile.Construction.Family.Select.oddData k).tile x.2.1 r) e ≠
      some (Tile.Construction.Frames.Frozen.label j
        (Tile.Construction.Family.SelectKeyedRoute.spell k parity key p)) := by
  let D : Data := Tile.Construction.Family.Select.oddData k
  let q : Direction 3 :=
    (Tile.Construction.Family.FrameAction.dirPerm
      (Tile.Construction.Native.QT.rhoPow (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
          k).val)).symm e
  intro he
  cases hf : D.tile x.2.1 r q with
  | none =>
      dsimp only [D, q] at hf
      simp only [Tile.Construction.Native.SelectClassifier.renderSelect,
        Tile.Construction.Frames.Frozen.tile_apply, GlueLift.liftTile_apply,
        hf, Option.map_none] at he
      cases he
  | some l =>
      dsimp only [D, q] at hf
      obtain ⟨Q, hQ, R, hR⟩ :=
        original_odd_face_spelled k r hr x hx q l hf
      obtain ⟨S, hS⟩ := route_spelled k parity key p hp
      have hwhole :
          Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex k)
            (spell k (true, l)) =
          Tile.Construction.Frames.Frozen.label j
            (Tile.Construction.Family.SelectKeyedRoute.spell k parity key p) := by
        simpa only [Tile.Construction.Native.SelectClassifier.renderSelect,
          Tile.Construction.Frames.Frozen.tile_apply, GlueLift.liftTile_apply,
          hf, Option.map_some, Option.some.injEq] using he
      rw [hR, hS] at hwhole
      exact head_disjoint k Q hQ p hp R S
        (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex k) j hwhole

end Tile.Construction.Orientation.OddReset



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Orientation in
open Tile.Construction.Orientation.OddReset in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker in
open Tile.Checker.CBPDescriptor in
open Tile.Construction.Select.Select in
open Tile.Construction.Family.SelectSpelling in
open Tile.Construction.Family.SelectKeyedRoute (parityName phaseName keyName) in
theorem solution :
    ∀ (k : Fin 4) (r : Row)
    (hr : r ∈ (Tile.Construction.Family.Select.oddData k).rows)
    (x : Slot)
    (hx : x ∈ Tile.Construction.Passes.Cbp.Elbow.elbowSlots
      ((Tile.Construction.Family.Select.oddData k).slots r.b r.bp))
    (e : Direction 3)
    (parity : Bool)
    (key : Tile.Construction.Family.SelectKeyedRoute.Key)
    (p : Tile.Construction.Family.SelectKeyedRoute.Port)
    (hp : p ≠ .launch)
    (j : Fin 4),
    Tile.Construction.Native.SelectClassifier.renderSelect k true
      ((Tile.Construction.Family.Select.oddData k).tile x.2.1 r) e ≠
      some (Tile.Construction.Frames.Frozen.label j
        (Tile.Construction.Family.SelectKeyedRoute.spell k parity key p)) :=
  @Tile.Construction.Orientation.OddReset.oddOriginalStation_no_keyed_nonlaunch_proof
end
