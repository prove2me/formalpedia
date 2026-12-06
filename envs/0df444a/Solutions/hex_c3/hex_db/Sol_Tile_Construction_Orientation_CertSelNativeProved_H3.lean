-- Prove2me | solution 1 for Tile.Construction.Orientation.CertSelNativeProved.H3
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T09:30:40.706903+00:00
-- url     : https://prove2.me/submissions/e3146488-a307-4eef-af58-87d916c69515

import Definitions.hex_7d.hex_39.Def_Tile_Construction_Orientation_CertSelNativeProved
import Theorems.hex_d9.hex_c0.Thm_Tile_Construction_Select_StoreSpelling_launch_noKeyed
import Theorems.hex_19.hex_12.Thm_Tile_Construction_Select_StoreSpelling_path_noKeyed
import Definitions.hex_06.hex_77.Def_Tile_Construction_Select_ShapeFacts_grp
import Definitions.hex_48.hex_5e.Def_Tile_Construction_Select_CertSel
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

theorem withTable_slots : (D.withTable kt ot).slots = D.slots := rfl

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

/-- A prefix with no start of `BF0` or `FUP0` is kept. -/
theorem side_keep (d : Fin 4) (P R : String) (hB : NoStartIn P "BF0")
    (hF : NoStartIn P "FUP0") : ∃ R', sideSpell d (P ++ R) = P ++ R' := by
  unfold sideSpell
  obtain ⟨R1, h1⟩ := replace_keep P R "BF0" ("BF" ++ toString d.val) (by decide) hB
  rw [h1]
  exact replace_keep P R1 "FUP0" _ (by decide) hF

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

theorem slots_BF1e : BF1e.data.slots = BF.data.slots := show BF.slots = BF.slots from rfl

theorem slots_BF2e : BF2e.data.slots = BF.data.slots := show BF.slots = BF.slots from rfl

theorem slots_BF3e : BF3e.data.slots = BF.data.slots := show BF.slots = BF.slots from rfl

theorem keyTable_BF1e : BF1e.data.keyTable = BF.data.keyTable :=
  show BF.keyTable = BF.keyTable from rfl

theorem keyTable_BF2e : BF2e.data.keyTable = BF.data.keyTable :=
  show BF.keyTable = BF.keyTable from rfl

theorem keyTable_BF3e : BF3e.data.keyTable = BF.data.keyTable :=
  show BF.keyTable = BF.keyTable from rfl

theorem n_BF1e : BF1e.data.n = BF.data.n := show 2904 = 2904 from rfl

theorem n_BF2e : BF2e.data.n = BF.data.n := show 2904 = 2904 from rfl

theorem n_BF3e : BF3e.data.n = BF.data.n := show 2904 = 2904 from rfl

theorem extras_BF1e : BF1e.data.extras = BF.data.extras := by
  simp only [BF1e.data, BF.data, BF1e.extras, BF.extras, BF1e.guardTile, BF.guardTile,
    BF1e.headALIGN, BF.headALIGN, BF1e.headPACE, BF.headPACE, BF1e.headFUP, BF.headFUP,
    BF1e.headbterm, BF.headbterm]

theorem extras_BF2e : BF2e.data.extras = BF.data.extras := by
  simp only [BF2e.data, BF.data, BF2e.extras, BF.extras, BF2e.guardTile, BF.guardTile,
    BF2e.headALIGN, BF.headALIGN, BF2e.headPACE, BF.headPACE, BF2e.headFUP, BF.headFUP,
    BF2e.headbterm, BF.headbterm]

theorem extras_BF3e : BF3e.data.extras = BF.data.extras := by
  simp only [BF3e.data, BF.data, BF3e.extras, BF.extras, BF3e.guardTile, BF.guardTile,
    BF3e.headALIGN, BF.headALIGN, BF3e.headPACE, BF.headPACE, BF3e.headFUP, BF.headFUP,
    BF3e.headbterm, BF.headbterm]

/-- A row property survives an overwrite when it holds for the new row. -/
theorem optRows_all_set (p : List (Bool × ℕ) → Bool) (t : List (List (Bool × ℕ)))
    (index : ℕ) (row : List (Bool × ℕ)) (ht : t.all p = true) (hr : p row = true) :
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

/-- Overwrites preserve a row property that every replacement row has. -/
theorem optRows_setRows_all (p : List (Bool × ℕ) → Bool)
    (t : List (List (Bool × ℕ))) (rows : List (ℕ × List (Bool × ℕ)))
    (ht : t.all p = true) (hr : rows.all (fun row => p row.2) = true) :
    (BFSide.setRows t rows).all p = true := by
  induction rows generalizing t with
  | nil => exact ht
  | cons row rows ih =>
      simp only [List.all_cons, Bool.and_eq_true] at hr
      change (BFSide.setRows (t.set row.1 row.2) rows).all p = true
      exact ih _ (optRows_all_set p t row.1 row.2 ht hr.1) hr.2

/-- The side-digit rewiring preserves a row property of the base table that the six
replacement rows have. -/
theorem optRows_optTable_all (p : List (Bool × ℕ) → Bool)
    (base : List (List (Bool × ℕ))) (d : ℕ) (hb : base.all p = true)
    (hzero : BFSide.bit0Rows.all (fun row => p row.2) = true)
    (hone : BFSide.bit1Rows.all (fun row => p row.2) = true) :
    (BFSide.optTable base d).all p = true := by
  have hzero' : (if d % 2 = 1 then BFSide.bit0Rows else []).all
      (fun row => p row.2) = true := by
    split
    · exact hzero
    · rfl
  have hone' : (if d / 2 % 2 = 1 then BFSide.bit1Rows else []).all
      (fun row => p row.2) = true := by
    split
    · exact hone
    · rfl
  unfold BFSide.optTable
  exact optRows_setRows_all p _ _ (optRows_setRows_all p base _ hb hzero') hone'

/-- A row property of the `BF` option table and of the six replacement rows holds on the
side-`d` option table. -/
theorem optAll_BF1e (p : List (Bool × ℕ) → Bool) (h : BF.data.optTable.all p = true)
    (h0 : BFSide.bit0Rows.all (fun row => p row.2) = true)
    (h1 : BFSide.bit1Rows.all (fun row => p row.2) = true) :
    BF1e.data.optTable.all p = true :=
  optRows_optTable_all p BF.optTable 1 h h0 h1

theorem optAll_BF2e (p : List (Bool × ℕ) → Bool) (h : BF.data.optTable.all p = true)
    (h0 : BFSide.bit0Rows.all (fun row => p row.2) = true)
    (h1 : BFSide.bit1Rows.all (fun row => p row.2) = true) :
    BF2e.data.optTable.all p = true :=
  optRows_optTable_all p BF.optTable 2 h h0 h1

theorem optAll_BF3e (p : List (Bool × ℕ) → Bool) (h : BF.data.optTable.all p = true)
    (h0 : BFSide.bit0Rows.all (fun row => p row.2) = true)
    (h1 : BFSide.bit1Rows.all (fun row => p row.2) = true) :
    BF3e.data.optTable.all p = true :=
  optRows_optTable_all p BF.optTable 3 h h0 h1

end Tile.Construction.Select.ReachTable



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

theorem faceOK_spec {c : ℕ} {A : List Sel} (h : faceOK c A = true) :
    ∃ ar km t, evenTemplates[c]? = some (ar, km, t) ∧ A.length = ar ∧ ar ≤ 2 ∧
      (km = true → ∀ a ∈ A, a = Sel.key) ∧ (km = false → ∀ a ∈ A, a ≠ Sel.key) := by
  unfold faceOK at h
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

/-- **Every stock label is spelled from a template.** -/
theorem stock_valid (D : Data) (hc : stockCheck D = true) (l : Label)
    (hl : ∃ s ∈ D.stock, ∃ e, s e = some l) :
    (∃ e', evenTemplates[l.1]? = some e') ∧ ∃ v, nativeSpell? false l = some v := by
  unfold stockCheck at hc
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
    obtain ⟨ar, km, t, ht, hlen, hle, hkm, hnkm⟩ := faceOK_spec h1
    refine ⟨⟨_, ht⟩, nativeSpell_isSome false _ ar km t (by simpa using ht)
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

theorem stockCheck_BF : stockCheck BF.data = true := by decide +kernel

/-- `stockCheck` reads the shapes, the extras, the key table, the state count and the option
targets: it holds on a data with the stock and key table of a checked data whose option targets
are states. -/
theorem stockCheck_of_stock {D E : Data} (hs : D.slots = E.slots) (he : D.extras = E.extras)
    (hk : D.keyTable = E.keyTable) (hn : D.n = E.n)
    (ho : D.optTable.all (fun os => os.all fun o => decide (o.2 < 2904)) = true)
    (hE : stockCheck E = true) : stockCheck D = true := by
  unfold stockCheck at hE ⊢
  rw [hs, he, hk, hn, ho, Bool.and_true]
  simp only [Bool.and_eq_true] at hE ⊢
  exact ⟨hE.1.1, hE.2⟩

/-- The option-target part of `stockCheck`. -/
theorem stockCheck_opts {D : Data} (h : stockCheck D = true) :
    D.optTable.all (fun os => os.all fun o => decide (o.2 < 2904)) = true := by
  unfold stockCheck at h
  simp only [Bool.and_eq_true] at h
  exact h.1.2

/-- The six replacement rows of the side digit target states. -/
theorem sideRows_targets :
    BFSide.bit0Rows.all (fun row => row.2.all fun o => decide (o.2 < 2904)) = true ∧
      BFSide.bit1Rows.all (fun row => row.2.all fun o => decide (o.2 < 2904)) = true := by
  decide

theorem stockCheck_BF1e : stockCheck BF1e.data = true :=
  stockCheck_of_stock Tile.Construction.Select.ReachTable.slots_BF1e
      Tile.Construction.Select.ReachTable.extras_BF1e
    Tile.Construction.Select.ReachTable.keyTable_BF1e Tile.Construction.Select.ReachTable.n_BF1e
    (Tile.Construction.Select.ReachTable.optAll_BF1e _ (stockCheck_opts stockCheck_BF)
        sideRows_targets.1
      sideRows_targets.2)
    stockCheck_BF

theorem stockCheck_BF2e : stockCheck BF2e.data = true :=
  stockCheck_of_stock Tile.Construction.Select.ReachTable.slots_BF2e
      Tile.Construction.Select.ReachTable.extras_BF2e
    Tile.Construction.Select.ReachTable.keyTable_BF2e Tile.Construction.Select.ReachTable.n_BF2e
    (Tile.Construction.Select.ReachTable.optAll_BF2e _ (stockCheck_opts stockCheck_BF)
        sideRows_targets.1
      sideRows_targets.2)
    stockCheck_BF

theorem stockCheck_BF3e : stockCheck BF3e.data = true :=
  stockCheck_of_stock Tile.Construction.Select.ReachTable.slots_BF3e
      Tile.Construction.Select.ReachTable.extras_BF3e
    Tile.Construction.Select.ReachTable.keyTable_BF3e Tile.Construction.Select.ReachTable.n_BF3e
    (Tile.Construction.Select.ReachTable.optAll_BF3e _ (stockCheck_opts stockCheck_BF)
        sideRows_targets.1
      sideRows_targets.2)
    stockCheck_BF

end Tile.Construction.Select.StoreSpelling



end

-- source: Tile.Construction.Select.BF1eCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF1e

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF1e data is the `BF` stock with the BF1e machine tables.** -/
theorem data_eq : data = BF.data.withTable BF1e.keyTable BF1e.optTable := id rfl

/-- Any row invariant transfers through the three source-side rewires. -/
theorem data_optAll (p : List (Bool × Nat) → Bool)
    (base : BF.data.optTable.all p = true)
    (bit0 : BFSide.bit0Rows.all (fun row => p row.2) = true)
    (bit1 : BFSide.bit1Rows.all (fun row => p row.2) = true) :
    data.optTable.all p = true :=
  BFSide.optTable_all p BF.optTable 1 base bit0 bit1

end Tile.Construction.Select.Select.BF1e



end

-- source: Tile.Construction.Select.BF2eCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF2e

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF2e data is the `BF` stock with the BF2e machine tables.** -/
theorem data_eq : data = BF.data.withTable BF2e.keyTable BF2e.optTable := id rfl

/-- Any row invariant transfers through the three source-side rewires. -/
theorem data_optAll (p : List (Bool × Nat) → Bool)
    (base : BF.data.optTable.all p = true)
    (bit0 : BFSide.bit0Rows.all (fun row => p row.2) = true)
    (bit1 : BFSide.bit1Rows.all (fun row => p row.2) = true) :
    data.optTable.all p = true :=
  BFSide.optTable_all p BF.optTable 2 base bit0 bit1

end Tile.Construction.Select.Select.BF2e



end

-- source: Tile.Construction.Select.BF3eCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF3e

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF3e data is the `BF` stock with the BF3e machine tables.** -/
theorem data_eq : data = BF.data.withTable BF3e.keyTable BF3e.optTable := id rfl

/-- Any row invariant transfers through the three source-side rewires. -/
theorem data_optAll (p : List (Bool × Nat) → Bool)
    (base : BF.data.optTable.all p = true)
    (bit0 : BFSide.bit0Rows.all (fun row => p row.2) = true)
    (bit1 : BFSide.bit1Rows.all (fun row => p row.2) = true) :
    data.optTable.all p = true :=
  BFSide.optTable_all p BF.optTable 3 base bit0 bit1

end Tile.Construction.Select.Select.BF3e



end

-- source: Tile.Construction.Family.SelectStock
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select

theorem BF1e.slots_eq : BF1e.data.slots = BF.data.slots :=
  (congrArg Data.slots BF1e.data_eq).trans (Data.withTable_slots _ _ _)

theorem BF2e.slots_eq : BF2e.data.slots = BF.data.slots :=
  (congrArg Data.slots BF2e.data_eq).trans (Data.withTable_slots _ _ _)

theorem BF3e.slots_eq : BF3e.data.slots = BF.data.slots :=
  (congrArg Data.slots BF3e.data_eq).trans (Data.withTable_slots _ _ _)

end Tile.Construction.Select.Select

namespace Tile.Construction.Family.Select

open Tile.Construction.Select.Select

end Tile.Construction.Family.Select



end

-- source: Tile.Construction.Select.LaunchHeadSep
section

set_option autoImplicit false

namespace Tile.Construction.Select.StoreSpelling

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Select.Select (Label)

open Tile.Construction.Native.CommonSelectSourceDecoder (StateName)

theorem evenTemplates_37 :
    evenTemplates[37]? = some (1, true, ("c43-r1-BF0" ++ P37) ++ ("{0}" ++ "]")) := by
  decide +kernel

/-- `nativeSpell_one` with key names. -/
theorem nativeSpell_one_key (odd : Bool) (c a : ℕ) (t : String)
    (ht : (if odd then oddTemplates else evenTemplates)[c]? = some (1, true, t))
    (ha : a < keyNames.size) :
    nativeSpell? odd (c, [a]) = some (t.replace "{0}" (keyNames[a]'ha)) := by
  unfold nativeSpell?
  generalize (if odd then oddTemplates else evenTemplates) = T at ht ⊢
  generalize (if odd then oddPrivate else evenPrivate) = P
  dsimp only
  rw [ht]
  simp only [↓reduceIte]
  generalize keyNames = N at ha ⊢
  simp [Array.getElem?_eq_getElem ha]

/-- `nativeSpell?` at an arity-one template and an index out of range. -/
theorem nativeSpell_one_none (odd : Bool) (c a : ℕ) (km : Bool) (t : String)
    (ht : (if odd then oddTemplates else evenTemplates)[c]? = some (1, km, t))
    (ha : ¬ a < (if km then keyNames else stationNames).size) :
    nativeSpell? odd (c, [a]) = none := by
  unfold nativeSpell?
  generalize (if odd then oddTemplates else evenTemplates) = T at ht ⊢
  generalize (if odd then oddPrivate else evenPrivate) = P
  dsimp only
  rw [ht]
  dsimp only
  generalize (if km = true then keyNames else stationNames) = N at ha ⊢
  simp [Array.getElem?_eq_none (Nat.le_of_not_gt ha)]

theorem P37_noB : NoB P37 := by decide

/-- **The even head label has the head `P37`**, for a key index in range. -/
theorem head_prefix (k : Fin 4) (v : Nat) (hv : v < keyNames.size) :
    ∃ R', spell k (false, (37, [v])) = "c43-r1-" ++ ("BF" ++ toString k.val) ++ P37 ++ R' :=
  spell_head_some false k (37, [v]) P37 ("{0}" ++ "]") 1 true (by simpa using evenTemplates_37)
    P37_noB _ (nativeSpell_one_key false 37 v _ (by simpa using evenTemplates_37) hv)

/-- An invalid arity-one label spells with a leading `~`. -/
theorem invalid_tilde (odd : Bool) (k : Fin 4) (c a : Nat) (h : nativeSpell? odd (c, [a]) = none) :
    ∃ R, spell k (odd, (c, [a])) = "~" ++ R := by
  unfold spell
  rw [h, Option.getD_none,
    show ("~CBP-invalid:" : String) = "~" ++ "CBP-invalid:" by decide, String.append_assoc]
  exact side_keep k "~" _ (by decide +kernel) (by decide +kernel)

end Tile.Construction.Select.StoreSpelling



end

-- source: Tile.Construction.Select.KeyedSep
section

set_option autoImplicit false

namespace Tile.Construction.Select.StoreSpelling

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Select.Select (Label)

open Tile.Construction.Family.SelectKeyedRoute (Key Port)

theorem htoString (s : String) : toString s = s := rfl

theorem stemHead_prefix (parity : Bool) (p : Port) :
    stemHead p <+: (Tile.Construction.Family.SelectKeyedRoute.stem parity p).toList := by
  cases p <;>
    simp [Tile.Construction.Family.SelectKeyedRoute.stem, stemHead, htoString, String.toList_append]

theorem stemHead_mem (p : Port) (hp : p ≠ .launch) : stemHead p ∈ heads := by
  cases p <;> first | exact absurd rfl hp | simp [stemHead, heads]

/-- Side `k`, prefix `c43-r1-BF<k>:` and any stem head: incomparable with `P5full k` and
`P37full k`, and beginning with `c`. -/
theorem heads_ok (k : Fin 4) : ∀ h ∈ heads,
    ¬ P5full k <+: preK k ++ h ∧ ¬ preK k ++ h <+: P5full k ∧
      ¬ P37full k <+: preK k ++ h ∧ ¬ preK k ++ h <+: P37full k ∧ ['c'] <+: preK k := by
  match k with
  | 0 => decide +kernel
  | 1 => decide +kernel
  | 2 => decide +kernel
  | 3 => decide +kernel

theorem spell_prefix (k : Fin 4) (parity : Bool) (key : Key) (p : Port)
    (hp : p ≠ .launch) :
    preK k ++ stemHead p <+: (Tile.Construction.Family.SelectKeyedRoute.spell k parity key
        p).toList := by
  have hs : Tile.Construction.Family.SelectKeyedRoute.spell k parity key p =
      ("c43-r1-BF" ++ toString k.val ++ ":") ++
        (Tile.Construction.Family.SelectKeyedRoute.stem parity p ++
          ("#" ++ Tile.Construction.Family.SelectKeyedRoute.keyName key)) := by
    cases p with
    | launch => exact absurd rfl hp
    | _ => unfold Tile.Construction.Family.SelectKeyedRoute.spell; simp
            [String.append_assoc, htoString]
  rw [hs, String.toList_append, preK]
  refine (List.prefix_append_right_inj _).mpr ((stemHead_prefix parity p).trans ?_)
  rw [String.toList_append]
  exact List.prefix_append _ _

theorem keyed_spec (k : Fin 4) (parity : Bool) (key : Key) (p : Port) :
    ((p = .launch ∧ parity = true ∧ (key = .align ∨ key = .pace)) ∨
      ¬ P5full k <+: (Tile.Construction.Family.SelectKeyedRoute.spell k parity key p).toList) ∧
    ¬ P37full k <+: (Tile.Construction.Family.SelectKeyedRoute.spell k parity key p).toList ∧
    ['c'] <+: (Tile.Construction.Family.SelectKeyedRoute.spell k parity key p).toList := by
  by_cases hp : p = .launch
  · subst hp
    match k with
    | 0 => cases parity <;> cases key <;> decide +kernel
    | 1 => cases parity <;> cases key <;> decide +kernel
    | 2 => cases parity <;> cases key <;> decide +kernel
    | 3 => cases parity <;> cases key <;> decide +kernel
  · have hA := spell_prefix k parity key p hp
    obtain ⟨h1, h2, h3, h4, h5⟩ := heads_ok k (stemHead p) (stemHead_mem p hp)
    refine ⟨Or.inr fun h => ?_, fun h => ?_, h5.trans ((List.prefix_append _ _).trans hA)⟩
    · rcases List.prefix_or_prefix_of_prefix h hA with h' | h'
      · exact h1 h'
      · exact h2 h'
    · rcases List.prefix_or_prefix_of_prefix h hA with h' | h'
      · exact h3 h'
      · exact h4 h'

/-- No keyed spelling has the even head-label prefix; every keyed spelling begins with `c`. -/
theorem keyed37 (k : Fin 4) (parity : Bool) (key : Key) (p : Port) :
    ¬ P37full k <+: (Tile.Construction.Family.SelectKeyedRoute.spell k parity key p).toList ∧
    ['c'] <+: (Tile.Construction.Family.SelectKeyedRoute.spell k parity key p).toList :=
  (keyed_spec k parity key p).2

theorem tilde_not_c (s R : String) (h : s = "~" ++ R) : ¬ ['c'] <+: s.toList := by
  rw [h]
  rintro ⟨u, hu⟩
  simp [String.toList_append] at hu

/-- **`headSep.noKeyed`.** -/
theorem head_noKeyed (k : Fin 4) (w : Nat) (parity : Bool) (key : Key) (p : Port) :
    Tile.Construction.Family.SelectKeyedRoute.spell k parity key p ≠
        spell k (false, (37, [w])) := by
  intro h
  by_cases hw : w < keyNames.size
  · obtain ⟨R', hR'⟩ := head_prefix k w hw
    apply (keyed37 k parity key p).1
    rw [h, hR']
    exact ⟨R'.toList, by simp [P37full, String.toList_append]⟩
  · obtain ⟨R', hR'⟩ := invalid_tilde false k 37 w
      (nativeSpell_one_none false 37 w true _ (by simpa using evenTemplates_37) (by simpa using hw))
    exact tilde_not_c _ R' (h.trans hR') (keyed37 k parity key p).2

end Tile.Construction.Select.StoreSpelling



end

-- source: Tile.Construction.Select.StaticProved
section

set_option autoImplicit false

namespace Tile.Construction.Select.StaticProved

open Tile.Construction.Select.Select (Data Row)

open Tile.Construction.Seed.MacroSeedLane (sideIdx)

theorem evenData_stockCheck (k : Fin 4) :
    Tile.Construction.Select.StoreSpelling.stockCheck (Tile.Construction.Family.Select.evenData k) =
        true :=
  match k with
  | 0 => Tile.Construction.Select.StoreSpelling.stockCheck_BF
  | 1 => Tile.Construction.Select.StoreSpelling.stockCheck_BF1e
  | 2 => Tile.Construction.Select.StoreSpelling.stockCheck_BF2e
  | 3 => Tile.Construction.Select.StoreSpelling.stockCheck_BF3e

section GateKinds

open Tile.ATAM Tile.Geometry

open Tile.Construction.Select.Select (Slot PTile)

open Tile.Construction.Labels.SelExhaustion (σk)

open Tile.Construction.Native.SelectClassifier (renderSelect)

end GateKinds

section PathSep

open Tile.ATAM Tile.Geometry

open Tile.Construction.Select.Select (Slot Sel evalSel)

open Tile.Construction.Select.ShapeFacts (boundary)

end PathSep

end Tile.Construction.Select.StaticProved



end

-- source: Tile.Construction.Orientation.CertSelNativeProved
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.CertSelNativeProved

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Select.Select

open Tile.Construction.Family.SelectSpelling (spell nativeSpell? evenTemplates stationNames keyNames stationStateNames stationPositiveQOrder)

open Tile.Construction.Select.StoreSpelling

open Tile.Construction.Native.CommonSelectSourceDecoder (StateName)

open Tile.Construction.Select.Fibres (StockLabel)

open Tile.Construction.Select.CertNative (Checked X0 SelExhaustion)

open Tile.Construction.Labels.SelExhaustion (CL tab oddD σk DigitBF)

open Tile.Construction.Labels.BFNamespaceCensus (BFNs ForeignBF bfTails Stem Pre)

open Tile.Construction.Native.SelectClassifier (renderSelect)

open Tile.Construction.Select.CertSel (CertSel)

section Checks

theorem mem_shapes4 (b bp : Bool) : (b, bp) ∈ shapes4 := by
  cases b <;> cases bp <;> decide

/-- `faceCheck` reads only the shapes. -/
theorem faceCheck_congr {D E : Data} (hs : D.slots = E.slots) : faceCheck D = faceCheck E := by
  unfold faceCheck
  rw [hs]

theorem faceCheck_BF : faceCheck BF.data = true := by decide +kernel

theorem faceCheck_BF1e : faceCheck BF1e.data = true :=
  (faceCheck_congr BF1e.slots_eq).trans faceCheck_BF

theorem faceCheck_BF2e : faceCheck BF2e.data = true :=
  (faceCheck_congr BF2e.slots_eq).trans faceCheck_BF

theorem faceCheck_BF3e : faceCheck BF3e.data = true :=
  (faceCheck_congr BF3e.slots_eq).trans faceCheck_BF

theorem optCheck_BF : optCheck BF.data = true := by decide +kernel

theorem optCheck_BF1e : optCheck BF1e.data = true := by
  apply BF1e.data_optAll
  · exact optCheck_BF
  · decide
  · decide

theorem optCheck_BF2e : optCheck BF2e.data = true := by
  apply BF2e.data_optAll
  · exact optCheck_BF
  · decide
  · decide

theorem optCheck_BF3e : optCheck BF3e.data = true := by
  apply BF3e.data_optAll
  · exact optCheck_BF
  · decide
  · decide

theorem faceCheck_tab (k : Fin 4) : faceCheck (tab k).base.data = true :=
  match k with
  | 0 => faceCheck_BF
  | 1 => faceCheck_BF1e
  | 2 => faceCheck_BF2e
  | 3 => faceCheck_BF3e

theorem optCheck_tab (k : Fin 4) : optCheck (tab k).base.data = true :=
  match k with
  | 0 => optCheck_BF
  | 1 => optCheck_BF1e
  | 2 => optCheck_BF2e
  | 3 => optCheck_BF3e

theorem faceOK_of {D : Data} (hf : faceCheck D = true) (b bp : Bool) (x : Slot)
    (hx : x ∈ D.slots b bp) (e : Direction 3) : faceOK b x e = true := by
  unfold faceCheck at hf
  have h1 := List.all_eq_true.mp hf (b, bp) (mem_shapes4 b bp)
  have h2 := List.all_eq_true.mp h1 x hx
  exact List.all_eq_true.mp h2 e (mem_directions e)

theorem optTable_opts {D : Data} (hW : D.WF) (s : ℕ) (hs : s < D.n) (b : Bool) :
    D.optTable[2 * s + b.toNat]? = some (D.opts s b) := by
  have hi : 2 * s + b.toNat < D.optTable.length := by
    rw [hW.optLen]; cases b <;> simp [Bool.toNat] <;> omega
  unfold Data.opts
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

theorem opts_mem {D : Data} (hW : D.WF) (s : ℕ) (hs : s < D.n) (b : Bool) :
    D.opts s b ∈ D.optTable :=
  List.mem_of_getElem? (optTable_opts hW s hs b)

/-- **Every target state is `≥ 4`.** -/
theorem target_ge {D : Data} (hW : D.WF) (ho : optCheck D = true) (r : Row) (hr : r ∈ D.rows) :
    4 ≤ r.t := by
  obtain ⟨hs, hmem⟩ := (D.mem_rows r).1 hr
  have h1 := List.all_eq_true.mp ho _ (opts_mem hW r.s hs r.b)
  have h2 := List.all_eq_true.mp h1 _ hmem
  exact of_decide_eq_true h2

end Checks

section Checked

set_option backward.isDefEq.respectTransparency false in
/-- **A checked face is a non-exempt slot face at a row of its shape**, carrying an internal
class, the fork head label or the fork launch label. -/
theorem checked_data (T : BFSelectTable) (hf : faceCheck T.base.data = true) (t : PTile)
    (e : Direction 3) (hc : Checked T t e) (l : Label) (hte : t e = some l) :
    ∃ (r : Row) (x : Slot) (c : ℕ) (A : List Sel), r ∈ T.base.data.rows ∧
      x ∈ T.base.data.slots r.b r.bp ∧ x.2.1.face e = some (c, A) ∧
      l = (c, A.map (evalSel T.base.data.keyOf r)) ∧ FaceKind c A e := by
  obtain ⟨s, σ, final, m, hm, rfl, hn⟩ := hc
  change m ∈ (T.base.data.slots σ.1 (T.base.data.pick s σ.1 σ.2).1).map
    (T.base.data.slotEntry (T.base.data.rowOf s σ.1 σ.2) (T.base.data.altOf s σ.1 σ.2)) at hm
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
  have hr : T.base.data.rowOf s σ.1 σ.2 ∈ T.base.data.rows :=
    T.base.wf.rowOf_mem s s.isLt σ.1 σ.2
  change T.base.data.tile x.2.1 (T.base.data.rowOf s σ.1 σ.2) e = some l at hte
  rw [Data.tile_apply] at hte
  obtain ⟨⟨c, A⟩, hface, hl⟩ := Option.map_eq_some_iff.mp hte
  change Tile.ATAM.nbr x.1 e ∉
    ({Data.readGuard σ.1, Data.exitGuard final} : Finset (Position 3)) ∪ {pos (-1) 1 0} at hn
  have hnp : Tile.ATAM.nbr x.1 e ≠ pos (-1) 1 0 := fun h =>
    hn (Finset.mem_union_right _ (Finset.mem_singleton.mpr h))
  have hng : Tile.ATAM.nbr x.1 e ≠ Data.readGuard σ.1 := fun h =>
    hn (Finset.mem_union_left _ (h ▸ Finset.mem_insert_self _ _))
  have hok := faceOK_of hf σ.1 (T.base.data.pick s σ.1 σ.2).1 x hx e
  unfold faceOK at hok
  rw [hface] at hok
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hok
  refine ⟨T.base.data.rowOf s σ.1 σ.2, x, c, A, hr, hx, hface, hl.symm, ?_⟩
  rcases hok with (((h1 | h2) | h3) | h4) | h5
  · exact absurd h1 hnp
  · exact absurd h2 hng
  · exact Or.inl h3
  · exact Or.inr (Or.inl ⟨h4.1.1, h4.1.2, h4.2⟩)
  · exact Or.inr (Or.inr ⟨h5.1.1, h5.1.2, h5.2⟩)

/-- `checked_data` for a checked label (`CL`). -/
theorem cl_data (T : BFSelectTable) (hf : faceCheck T.base.data = true) (l : Label)
    (hl : CL T l) :
    ∃ (r : Row) (x : Slot) (e : Direction 3) (c : ℕ) (A : List Sel), r ∈ T.base.data.rows ∧
      x ∈ T.base.data.slots r.b r.bp ∧ x.2.1.face e = some (c, A) ∧
      l = (c, A.map (evalSel T.base.data.keyOf r)) ∧ FaceKind c A e := by
  obtain ⟨t, e, hc, hte⟩ := hl
  obtain ⟨r, x, c, A, hr, hx, hface, hl, hk⟩ := checked_data T hf t e hc l hte
  exact ⟨r, x, e, c, A, hr, hx, hface, hl, hk⟩

/-- A checked label is a stock label. -/
theorem cl_stock (k : Fin 4) (l : Label) (hl : CL (tab k) l) : StockLabel k l := by
  obtain ⟨r, x, e, c, A, hr, hx, hface, rfl, -⟩ := cl_data (tab k) (faceCheck_tab k) l hl
  refine ⟨(tab k).base.data.tile x.2.1 r, ?_, e, ?_⟩
  · rw [← tab_data k]
    exact (tab k).base.data.tile_mem_stock r hr x hx
  · rw [Data.tile_apply, hface]
    rfl

/-- A checked label spells. -/
theorem cl_valid (k : Fin 4) (l : Label) (hl : CL (tab k) l) :
    ∃ v, nativeSpell? false l = some v :=
  (stock_valid _ (Tile.Construction.Select.StaticProved.evenData_stockCheck k) l (cl_stock k l hl)).2

end Checked

section H023

/-- **`H3`**: no keyed-return port spells a checked label. -/
theorem H3_proof (k : Fin 4) : ∀ l, CL (tab k) l → ∀ parity key p,
    Tile.Construction.Family.SelectKeyedRoute.spell k parity key p ≠ spell k (false, l) := by
  intro l hl parity key p
  obtain ⟨v, hv⟩ := cl_valid k l hl
  obtain ⟨r, x, e, c, A, hr, hx, hface, hleq, hcase⟩ := cl_data (tab k) (faceCheck_tab k) l hl
  rcases hcase with hint | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩
  · have hc : l.1 ∈ intClasses := by rw [hleq]; exact hint
    exact path_noKeyed k l hc v hv parity key p
  · rw [hleq]
    simp only [List.map_cons, List.map_nil, evalSel]
    exact head_noKeyed k _ parity key p
  · rw [hleq]
    simp only [List.map_cons, List.map_nil, evalSel]
    have ht := target_ge (tab k).base.wf (optCheck_tab k) r hr
    exact launch_noKeyed k r.t (by omega) (by omega) parity key p

end H023

section H1

end H1

section Strings

end Strings

section Fan

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.StructuralGuide (Pt toward)

open Tile.Construction.Passes.Fan.Core (gateTile westTile)

end Fan

section H4

end H4

section Assembly

variable {code : Tile.Simulation.CanonicalTargetCode 2} {hcode : code.Valid}

end Assembly

end Tile.Construction.Orientation.CertSelNativeProved



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Orientation in
open Tile.Construction.Orientation.CertSelNativeProved in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Construction.Select.Select in
open Tile.Construction.Family.SelectSpelling (spell nativeSpell? evenTemplates stationNames keyNames stationStateNames stationPositiveQOrder) in
open Tile.Construction.Select.StoreSpelling in
open Tile.Construction.Native.CommonSelectSourceDecoder (StateName) in
open Tile.Construction.Select.Fibres (StockLabel) in
open Tile.Construction.Select.CertNative (Checked X0 SelExhaustion) in
open Tile.Construction.Labels.SelExhaustion (CL tab oddD σk DigitBF) in
open Tile.Construction.Labels.BFNamespaceCensus (BFNs ForeignBF bfTails Stem Pre) in
open Tile.Construction.Native.SelectClassifier (renderSelect) in
open Tile.Construction.Select.CertSel (CertSel) in
theorem solution :
    ∀ (k : Fin 4),
    ∀ l, CL (tab k) l → ∀ parity key p,
    Tile.Construction.Family.SelectKeyedRoute.spell k parity key p ≠ spell k (false, l) :=
  @Tile.Construction.Orientation.CertSelNativeProved.H3_proof
end
