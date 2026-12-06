-- Prove2me | solution 1 for Tile.Construction.Progress.CaseEntrySfClosed.prefixAgreement_sf
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T22:14:43.867966+00:00
-- url     : https://prove2.me/submissions/21211fa8-3b00-4e4b-9dec-71cc5bbdd892

import Definitions.hex_f5.hex_eb.Def_Tile_Construction_Passes_Cbp_Level
import Definitions.hex_b0.hex_76.Def_Tile_Construction_Native_SelectClassifierInverse
import Theorems.hex_99.hex_00.Thm_Tile_Construction_Progress_CaseEntrySf_sfPlanExists
import Theorems.hex_64.hex_96.Thm_Tile_Construction_Take_PrimeRecognition_prefixEffectFact_even
import Definitions.hex_a5.hex_b5.Def_Tile_Construction_Invariant_CleanRoot_grp
import Theorems.hex_72.hex_1d.Thm_Tile_Construction_Take_Sites_noTakeBeforeDecode_of_encoded
import Theorems.hex_3c.hex_77.Thm_Tile_Construction_Transport_SenderPrime_inv_all
import Definitions.hex_81.hex_28.Def_Tile_Construction_Select_RowGeom
import Theorems.hex_80.hex_50.Thm_Tile_Construction_Passes_Cbp_Keys_liveKeyTables

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Geometry.Segments
section

set_option autoImplicit false

namespace Tile.Geometry.Segments

theorem signedStep_injective (a d : Int) :
    Function.Injective
      (fun i : Nat => a + (if 0 < d then 1 else -1) * ((i + 1 : Nat) : Int)) := by
  intro i j h
  by_cases hd : 0 < d <;> simp [hd] at h
  all_goals omega

/-- Every half-open source segment is injective as a list of cells. This is an
affine-coordinate argument and does not enumerate either endpoints or cells. -/
theorem axisSegment_nodup (a b : Pt) : (axisSegment a b).Nodup := by
  dsimp only [axisSegment]
  by_cases hx : (b.1 - a.1 != 0) = true
  · simp only [hx, ite_true, ite_false]
    refine List.Nodup.map ?_ List.nodup_range
    intro i j h
    exact signedStep_injective a.1 (b.1 - a.1) (congrArg Prod.fst h)
  · simp only [hx, ite_false]
    by_cases hy : (b.2.1 - a.2.1 != 0) = true
    · simp only [hy, ite_true, ite_false]
      refine List.Nodup.map ?_ List.nodup_range
      intro i j h
      exact signedStep_injective a.2.1 (b.2.1 - a.2.1)
        (congrArg (fun q : Pt => q.2.1) h)
    · simp only [hy, ite_true, ite_false]
      refine List.Nodup.map ?_ List.nodup_range
      intro i j h
      exact signedStep_injective a.2.2 (b.2.2 - a.2.2)
        (congrArg (fun q : Pt => q.2.2) h)

/-- Source interpolation stays in the endpoint box, even before imposing the
axis-alignment invariant on the source waypoints. -/
theorem axisSegment_inBox (a b q : Pt) (hq : q ∈ axisSegment a b) : InBox a b q := by
  dsimp only [axisSegment] at hq
  by_cases hx : (b.1 - a.1 != 0) = true
  · simp only [hx, ite_true, ite_false] at hq
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
    have hi := List.mem_range.mp hi
    have h := signedStep_bounds a.1 (b.1 - a.1) i hi
    have hab : a.1 + (b.1 - a.1) = b.1 := by omega
    rw [hab] at h
    change InBox a b _
    exact ⟨h.1, h.2.1, min_le_left _ _, le_max_left _ _,
      min_le_left _ _, le_max_left _ _⟩
  · simp only [hx, ite_false] at hq
    by_cases hy : (b.2.1 - a.2.1 != 0) = true
    · simp only [hy, ite_true, ite_false] at hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
      have hi := List.mem_range.mp hi
      have h := signedStep_bounds a.2.1 (b.2.1 - a.2.1) i hi
      have hab : a.2.1 + (b.2.1 - a.2.1) = b.2.1 := by omega
      rw [hab] at h
      change InBox a b _
      exact ⟨min_le_left _ _, le_max_left _ _, h.1, h.2.1,
        min_le_left _ _, le_max_left _ _⟩
    · simp only [hy, ite_true, ite_false] at hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
      have hi := List.mem_range.mp hi
      have h := signedStep_bounds a.2.2 (b.2.2 - a.2.2) i hi
      have hab : a.2.2 + (b.2.2 - a.2.2) = b.2.2 := by omega
      rw [hab] at h
      change InBox a b _
      exact ⟨min_le_left _ _, le_max_left _ _, min_le_left _ _,
        le_max_left _ _, h.1, h.2.1⟩

/-- A half-open source segment never repeats its starting waypoint. This is
needed at adjacent segment cuts, where closed endpoint boxes can intersect. -/
theorem axisSegment_ne_start (a b q : Pt) (hq : q ∈ axisSegment a b) : q ≠ a := by
  dsimp only [axisSegment] at hq
  by_cases hx : (b.1 - a.1 != 0) = true
  · simp only [hx, ite_true, ite_false] at hq
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
    have hi := List.mem_range.mp hi
    intro heq
    exact (signedStep_bounds a.1 (b.1 - a.1) i hi).2.2 (congrArg Prod.fst heq)
  · simp only [hx, ite_false] at hq
    by_cases hy : (b.2.1 - a.2.1 != 0) = true
    · simp only [hy, ite_true, ite_false] at hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
      have hi := List.mem_range.mp hi
      intro heq
      exact (signedStep_bounds a.2.1 (b.2.1 - a.2.1) i hi).2.2
        (congrArg (fun q : Pt => q.2.1) heq)
    · simp only [hy, ite_true, ite_false] at hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
      have hi := List.mem_range.mp hi
      intro heq
      exact (signedStep_bounds a.2.2 (b.2.2 - a.2.2) i hi).2.2
        (congrArg (fun q : Pt => q.2.2) heq)

theorem notMem_of_covers {L : List Pt} {bs : List (Pt × Pt)} (hc : Covers L bs) {e : Pt}
    (h : PointOff e bs) : e ∉ L := by
  intro he
  obtain ⟨bx, hbx, hin⟩ := hc e he
  exact h bx hbx hin

end Tile.Geometry.Segments



end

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

-- source: Tile.Geometry.SegmentCorners
section

set_option autoImplicit false

namespace Tile.Geometry.SegmentCorners

open Tile.Geometry.Segments (Pt axisSegment polyFrom polyline InReg)

/-- A cell of a half-open segment between two points of a region lies in the region. -/
theorem axisSegment_inReg {x0 x1 y0 y1 z0 z1 : ℤ} {a b q : Pt}
    (ha : InReg x0 x1 y0 y1 z0 z1 a) (hb : InReg x0 x1 y0 y1 z0 z1 b)
    (hq : q ∈ axisSegment a b) : InReg x0 x1 y0 y1 z0 z1 q := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := Segments.axisSegment_inBox a b q hq
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := ha
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  exact ⟨le_trans (le_min a1 b1) h1, le_trans h2 (max_le a2 b2),
    le_trans (le_min a3 b3) h3, le_trans h4 (max_le a4 b4),
    le_trans (le_min a5 b5) h5, le_trans h6 (max_le a6 b6)⟩

theorem polyFrom_inReg {x0 x1 y0 y1 z0 z1 : ℤ} :
    ∀ (a : Pt) (cs : List Pt), InReg x0 x1 y0 y1 z0 z1 a →
      (∀ c ∈ cs, InReg x0 x1 y0 y1 z0 z1 c) → ∀ q ∈ polyFrom a cs, InReg x0 x1 y0 y1 z0 z1 q
  | _, [], _, _, q, hq => by simp [polyFrom] at hq
  | a, c :: rest, ha, hcs, q, hq => by
    have hc := hcs c List.mem_cons_self
    simp only [polyFrom, List.mem_append] at hq
    rcases hq with hq | hq
    · exact axisSegment_inReg ha hc hq
    · exact polyFrom_inReg c rest hc (fun d hd => hcs d (List.mem_cons_of_mem _ hd)) q hq

/-- **A polyline lies in every region that holds its corners.** -/
theorem polyline_inReg {x0 x1 y0 y1 z0 z1 : ℤ} {xs : List Pt}
    (h : ∀ c ∈ xs, InReg x0 x1 y0 y1 z0 z1 c) :
    ∀ q ∈ polyline xs, InReg x0 x1 y0 y1 z0 z1 q := by
  intro q hq
  cases xs with
  | nil => simp [polyline] at hq
  | cons a rest =>
    simp only [polyline, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact h q List.mem_cons_self
    · exact polyFrom_inReg a rest (h a List.mem_cons_self)
        (fun d hd => h d (List.mem_cons_of_mem _ hd)) q hq

end Tile.Geometry.SegmentCorners



end

-- source: Tile.Construction.Prefix.ReaderWord
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ReaderWord

open Tile.Construction.Prefix.Q6serGen

theorem qrun_append (s : QState) (u v : List Bool) :
    qrun s (u ++ v) = ((qrun s u).1 ++ (qrun (qrun s u).2 v).1, (qrun (qrun s u).2 v).2) := by
  induction u generalizing s with
  | nil => rfl
  | cons b u ih =>
      simp only [List.cons_append, qrun, ih, List.cons_append]

/-- In counter `i`, one digit pair `(β, α)` is written `(β, β)`. -/
theorem pair_table : ∀ i, i < 16 → 1 ≤ i → ∀ β α : Bool,
    qrun (qB i) (bitSym β ++ bitSym α) = (bitSym β ++ bitSym β, qB i) := by
  decide +kernel

theorem pair_step (i : Nat) (hi : 1 ≤ i) (hi' : i ≤ 15) (β α : Bool) :
    qrun (qB i) (bitSym β ++ bitSym α) = (bitSym β ++ bitSym β, qB i) :=
  pair_table i (by omega) hi β α

/-- A separator after counter `i < 15` is copied unmarked and opens counter `i + 1`. -/
theorem sep_table : ∀ i, i < 15 → 1 ≤ i → ∀ m : Bool,
    qrun (qB i) (sepSym m) = (sepSym false, qB (i + 1)) := by
  decide +kernel

theorem sep_step (i : Nat) (hi : 1 ≤ i) (hi' : i < 15) (m : Bool) :
    qrun (qB i) (sepSym m) = (sepSym false, qB (i + 1)) :=
  sep_table i hi' hi m

/-- The first separator (read in the `MARK` state) is copied unmarked. -/
theorem mark_step : ∀ m : Bool, qrun qMark (sepSym m) = (sepSym false, qB 1) := by
  decide +kernel

/-- The unmarked separator after counter `15` closes the block. -/
theorem last_step : qrun (qB 15) (sepSym false) = (sepSym false, qBody) := by
  decide +kernel

/-- **One counter is restored**: from the state of counter `i`, any list of
digit pairs is written with every working digit equal to its pristine digit,
and the driver stays in counter `i`. -/
theorem counter_restore (i : Nat) (hi : 1 ≤ i) (hi' : i ≤ 15) :
    ∀ c : List (Bool × Bool), qrun (qB i) (pairsIn c) = (pairsOut c, qB i) := by
  intro c
  induction c with
  | nil => rfl
  | cons p c ih =>
      have hin : pairsIn (p :: c) = (bitSym p.1 ++ bitSym p.2) ++ pairsIn c := by
        simp [pairsIn]
      have hout : pairsOut (p :: c) = (bitSym p.1 ++ bitSym p.1) ++ pairsOut c := by
        simp [pairsOut]
      rw [hin, hout, qrun_append, pair_step i hi hi' p.1 p.2]
      simp only [ih]

/-- Counters `i+1 .. i+k` (each a marked or unmarked separator and a counter),
read from the state of counter `i`, are written restored and unmarked. -/
theorem fields_restore :
    ∀ (fs : List (Bool × List (Bool × Bool))) (i : Nat), 1 ≤ i → i + fs.length ≤ 15 →
      qrun (qB i) (fieldsIn fs) = (fieldsOut fs, qB (i + fs.length)) := by
  intro fs
  induction fs with
  | nil => intro i _ _; rfl
  | cons f fs ih =>
      intro i hi hlen
      simp only [List.length_cons] at hlen
      have hin : fieldsIn (f :: fs) = sepSym f.1 ++ (pairsIn f.2 ++ fieldsIn fs) := by
        simp [fieldsIn]
      have hout : fieldsOut (f :: fs) = sepSym false ++ (pairsOut f.2 ++ fieldsOut fs) := by
        simp [fieldsOut]
      rw [hin, hout, qrun_append, sep_step i hi (by omega) f.1]
      simp only
      rw [qrun_append, counter_restore (i + 1) (by omega) (by omega) f.2]
      simp only
      rw [ih (i + 1) (by omega) (by omega)]
      simp only [List.length_cons]
      refine Prod.ext rfl ?_
      simp only
      congr 1
      omega

/-- **The counter block is restored (`a := b`, marks cleared).**  For every
first counter `c₁` with separator mark `m`, and every fourteen further counters
`fs` (each with its own separator mark), the Q6SER driver entering the block in
the `MARK` state writes the block with every separator unmarked and every
working digit equal to its pristine digit, and leaves it in the `BODY` state.
Widths and digits are arbitrary. -/
theorem counterBlock_restore (m : Bool) (c : List (Bool × Bool))
    (fs : List (Bool × List (Bool × Bool))) (hfs : fs.length = 14) :
    qrun qMark (sepSym m ++ pairsIn c ++ fieldsIn fs ++ sepSym false) =
      (sepSym false ++ pairsOut c ++ fieldsOut fs ++ sepSym false, qBody) := by
  rw [qrun_append, qrun_append, qrun_append, mark_step m]
  simp only
  rw [counter_restore 1 le_rfl (by omega) c]
  simp only
  rw [fields_restore fs 1 le_rfl (by omega), hfs]
  simp only
  rw [last_step]

end Tile.Construction.Prefix.ReaderWord



end

-- source: Tile.Construction.Prefix.SourceStateClass
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.StationTemplateAgreement

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Prefix.Transition

theorem symbolStep_written (words : Finset Word) (options : List Word)
    (p : Prefix words) (b : Bool) (output : Word → Word)
    (cont : Prefix words → State) (finish : Word → State) :
    (symbolStep words options p b output cont finish).1 =
      match (options.filter fun w => p.1 ++ [b] <+: w).head? with
      | none => b
      | some w => (output w).getD p.1.length b := by
  unfold symbolStep
  cases h : (options.filter fun w => p.1 ++ [b] <+: w).head? with
  | none => simp [h]
  | some w => simp [h]; split_ifs <;> rfl

theorem step_body_written (p : Prefix bodyWords) (b : Bool) :
    (step (.body p) b).1 =
      match (bodyOptions.filter fun w => p.1 ++ [b] <+: w).head? with
      | none => b
      | some w => (bodyOutput w).getD p.1.length b := by
  exact symbolStep_written bodyWords bodyOptions p b bodyOutput State.body
    (fun w => if w == separatorWord false then .probe emptyProbe else .body emptyBody)

theorem step_written_eq (s : State) (b : Bool) :
    (step s b).1 = sourceWritten s b := by
  cases s with
  | head => cases b <;> rfl
  | bad => cases b <;> rfl
  | done => cases b <;> rfl
  | d0 p => exact symbolStep_written directionWords directionOptions p b id _ _
  | d1 p => exact symbolStep_written directionWords directionOptions p b id _ _
  | mark p => exact (symbolStep_written separatorWords separatorOptions p b
      (fun _ => separatorWord false) _ _)
  | a i saved p => exact (symbolStep_written bitWords bitOptions p b
      (fun _ => bitWord saved) _ _)
  | b i p => exact (symbolStep_written (counterWords i) (counterOptions i) p b
      (fun w => if isBit w then w else separatorWord false) _ _)
  | body p => exact step_body_written p b
  | probe p => exact (symbolStep_written bitOrZeroSeparator
      bitOrZeroSeparatorOptions p b id _ _)
  | ending p => exact symbolStep_written endWords [endWord] p b id _ _

theorem sourceState_writtenBit (q : QState) (b : Bool) :
    (step (sourceState q) b).1 = (qdelta q b).1 := by
  rw [step_written_eq]
  cases q <;> cases b <;> decide +kernel

end Tile.Construction.Prefix.StationTemplateAgreement



end

-- source: Tile.Construction.Passes.Out.CarriedWord
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Encoding.SideEncoder (Mark)

open Tile.Construction.Encoding.SelectionAutomaton (Act)

section Scan

variable {σ : Type} (f : σ → Sym → Sym × σ)

end Scan

theorem pfx_cb (ss : Option ℕ) : ∀ (i : ℕ) (cb : List (List (Bool × Bool))),
    (cbSyms ss i cb).map pfxSym = cbSyms none i (cb.map (List.map fun x => (x.1, x.1)))
  | _, [] => rfl
  | i, c :: cs => by
      simp [cbSyms, pfx_cb ss (i + 1) cs, pfxSym, Function.comp_def]

theorem pfx_flags (L : Bool) (em t : Option ℕ) : ∀ (i : ℕ) (ms : List Mark),
    (flagSyms L em t i ms).map pfxSym = flagSyms L none none i ms
  | _, [] => rfl
  | i, m :: ms => by simp [flagSyms, pfx_flags L em t (i + 1) ms, pfxSym]

theorem pfx_recs (c : Content) (mk : Marks) : ∀ (k r : ℕ),
    (recsFrom c mk r k).map pfxSym = recsFrom c.restore (pfxMarks mk) r k
  | 0, _ => rfl
  | k + 1, r => by
      simp only [recsFrom, List.map_append, List.map_cons, recSyms, segsOf, segSyms, pfx_flags,
        pfxSym, pfx_recs c mk k (r + 1)]
      rfl

/-- **PFX** (ROUND3 6.3 (a)): the working row is the delivered word with
`a := b` in every counter and every mark except `LIVE` cleared. -/
theorem pfx_pass (c : Content) (mk : Marks) :
    pfxPass (render c mk) = render c.restore (pfxMarks mk) := by
  simp [pfxPass, render, preSyms, postSyms, pfx_cb, pfx_recs, pfxSym, pfxMarks,
    Content.restore, Function.comp_def]

section ScanO

variable {σ : Type} (f : σ → Sym → Option (Sym × σ))

end ScanO

end Tile.Construction.Passes.Out.CarriedWord



end

-- source: Tile.Construction.Select.Base
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Choice

namespace Data

variable (D : Data)

end Data

namespace Data

variable (D : Data)

/-- A row of the table is determined by `(s, b, bp)` when the options are told
apart by the written bit. -/
theorem row_eq_of_opts (hfun : D.OptsFun) (r r' : Row) (hr : r ∈ D.rows) (hr' : r' ∈ D.rows)
    (hs : r'.s = r.s) (hb : r'.b = r.b) (hbp : r'.bp = r.bp) : r' = r := by
  have h1 := ((D.mem_rows r).1 hr).2
  have h2 := ((D.mem_rows r').1 hr').2
  rw [hs, hb] at h2
  have := List.inj_on_of_nodup_map (hfun r.s r.b) h2 h1 (by simpa using hbp)
  simp only [Prod.mk.injEq] at this
  cases r; cases r'
  simp_all

end Data

end Tile.Construction.Select.Select



end

-- source: Tile.Construction.Select.Select
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Choice

namespace Data

variable (D : Data)

variable {D}

/-- The options of every source are told apart by the written bit. -/
theorem WF.optsFun_prop (hW : D.WF) : D.OptsFun := by
  intro s b
  unfold Data.opts
  rw [List.getD_eq_getElem?_getD]
  cases h : D.optTable[2 * s + b.toNat]? with
  | none => simp
  | some l =>
      obtain ⟨hi, hl⟩ := List.getElem?_eq_some_iff.mp h
      have hmem : l ∈ D.optTable := hl ▸ List.getElem_mem hi
      have := List.all_eq_true.mp hW.optsFun l hmem
      simpa using this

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

-- source: Tile.Construction.Select.Word
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select

open Tile.ATAM Tile.Geometry Tile.Construction.Passes.Choice

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Encoding.SideEncoder (Mark)

open Tile.Construction.Encoding.SelectionAutomaton (Act)

/-- **`selectStep` sees a state only through its signature and the current
act**, up to the signature of the result. -/
theorem sig_step (acts : ℕ → Act) (q : SState) (s : Sym) :
    (selectStep acts q s).map (fun r => (r.1, sig r.2)) =
      (selectStep (fun _ => acts q.ord) (canon (sig q)) s).map (fun r => (r.1, sig r.2)) := by
  obtain ⟨b0, live, first, ord, taken⟩ := q
  cases s with
  | flag m e t =>
      cases live
      · cases taken <;> simp [selectStep, sig, canon]
      · cases taken <;> cases m <;> cases h : acts ord <;> simp [selectStep, selMark, sig, canon, h]
  | _ => cases taken <;> simp [selectStep, sig, canon]

namespace Data

variable (D : Data)

end Data

namespace Data

variable {D : Data}

end Data

end Tile.Construction.Select.Select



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

-- source: Tile.Construction.Select.BF1eCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF1e

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF1e data is the `BF` stock with the BF1e machine tables.** -/
theorem data_eq : data = BF.data.withTable BF1e.keyTable BF1e.optTable := id rfl

end Tile.Construction.Select.Select.BF1e



end

-- source: Tile.Construction.Select.BF2eCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF2e

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF2e data is the `BF` stock with the BF2e machine tables.** -/
theorem data_eq : data = BF.data.withTable BF2e.keyTable BF2e.optTable := id rfl

end Tile.Construction.Select.Select.BF2e



end

-- source: Tile.Construction.Select.BF3eCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF3e

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF3e data is the `BF` stock with the BF3e machine tables.** -/
theorem data_eq : data = BF.data.withTable BF3e.keyTable BF3e.optTable := id rfl

end Tile.Construction.Select.Select.BF3e



end

-- source: Tile.Construction.Select.SelectTable
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select

open Tile.ATAM Tile.Geometry Tile.Construction.Passes.Choice

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Encoding.SideEncoder (Mark)

open Tile.Construction.Encoding.SelectionAutomaton (Act)

namespace Data

variable (D : Data)

variable {D}

end Data

theorem flagSyms_sel (L : Bool) : ∀ (i : ℕ) (ms : List Mark),
    ∀ x ∈ flagSyms L none none i ms, x ∈ selAlphabetF
  | _, [] => by simp [flagSyms]
  | i, m :: ms => by
      intro x hx
      simp only [flagSyms, List.mem_cons] at hx
      rcases hx with rfl | hx
      · cases m <;> simp [selAlphabetF, alphabet]
      · exact flagSyms_sel L (i + 1) ms x hx

/-- Every symbol of the carried word SELECT reads (only `LIVE` marked) is in
the SELECT alphabet. -/
theorem rowF_sel (c : Content) (lv : ℕ × Fin 4) : ∀ x ∈ rowF c (selInMarks lv), x ∈
    selAlphabetF := by
  have hseg : ∀ r, ∀ x ∈ segsOf c (some lv) none none r, x ∈ selAlphabetF := by
    intro r x hx
    simp only [segsOf, segSyms, List.mem_append, List.mem_cons] at hx
    rcases hx with (((h | h) | (h | h)) | (h | h)) | (h | h)
    all_goals first
      | (subst h; cases decide (some lv = some (r, _)) <;> simp [selAlphabetF, alphabet])
      | exact flagSyms_sel _ 0 _ x h
  have hcb : ∀ (i : ℕ) (cs : List (List (Bool × Bool))), ∀ x ∈ cbSyms none i cs, x ∈
      selAlphabetF := by
    intro i cs
    induction cs generalizing i with
    | nil => simp [cbSyms]
    | cons c cs ih =>
        intro x hx
        have hd : decide ((none : Option ℕ) = some i) = false := by simp
        simp only [cbSyms, hd, List.mem_cons, List.mem_append, List.mem_map] at hx
        rcases hx with rfl | ⟨y, _, rfl⟩ | hx
        · simp [selAlphabetF, auxAlphabet]
        · cases y.1 <;> cases y.2 <;> simp [selAlphabetF, auxAlphabet]
        · exact ih (i + 1) x hx
  have hrec : ∀ (k r : ℕ), ∀ x ∈ recsFrom c (selInMarks lv) r k, x ∈ selAlphabetF := by
    intro k
    induction k with
    | zero => intro r x hx; simp [recsFrom] at hx
    | succ k ih =>
        intro r x hx
        simp only [recsFrom, recSyms, List.mem_append, List.mem_cons] at hx
        rcases hx with (rfl | hx) | hx
        · simp [selInMarks, selAlphabetF, alphabet]
        · exact hseg r x hx
        · exact ih (r + 1) x hx
  have hD : ∀ y, Sym.D y ∈ selAlphabetF := by intro y; cases y <;> simp [selAlphabetF, alphabet]
  intro x hx
  simp only [rowF, preSyms, selInMarks, List.mem_append, List.mem_cons, List.mem_map,
    List.not_mem_nil, or_false, or_assoc] at hx
  rcases hx with h | h | h | h | h | h | h | h | h
  all_goals first
    | exact hcb 0 _ x h
    | exact hrec _ _ x h
    | (obtain ⟨y, _, rfl⟩ := h; cases y <;> simp [selAlphabetF, auxAlphabet])
    | (subst h; first
        | exact hD _
        | simp [selAlphabetF, alphabet, auxAlphabet])

section SelectFast

open Tile.Checker.IndexTree

open Tile.Construction.Select.TraceTable (Rec recTree TreeOK keyT keyT_eq)

namespace Data

variable (D : Data) (hT : TreeOK D)

include hT

end Data

end SelectFast

namespace BFSelectTable

variable (T : BFSelectTable)

end BFSelectTable

end Tile.Construction.Select.Select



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

theorem evenData_slots : ∀ i : Fin 4, (evenData i).slots = BF.data.slots
  | 0 => rfl
  | 1 => BF1e.slots_eq
  | 2 => BF2e.slots_eq
  | 3 => BF3e.slots_eq

end Tile.Construction.Family.Select



end

-- source: Tile.Construction.Native.SelectClassifier
section

set_option autoImplicit false

namespace Tile.Construction.Native.SelectClassifier

open Tile.ATAM

open Tile.Construction.Select.Select

/-- The even source shape retains the original choice kind at index eight. -/
theorem even_commit_getElem (d : Fin 4) (bp : Bool) :
    ((Tile.Construction.Family.Select.evenData d).slots false bp)[8]? =
      some ((pos 0 (-1) 0, commitKind d false bp, Mode.choice) : Slot) := by
  fin_cases d <;> cases bp <;> rfl

end Tile.Construction.Native.SelectClassifier



end

-- source: Tile.Construction.Passes.Cbp.RawBase
section

set_option autoImplicit false

namespace Tile.Construction.Platform.StaticContracts.InstalledCbp

end Tile.Construction.Platform.StaticContracts.InstalledCbp

namespace Tile.Construction.Select.PrefixEffect

theorem semTakeB_spec (s t : Tile.Construction.Native.CommonSelectSourceDecoder.StateName) :
    semTakeB s t = true ↔ Tile.Construction.Take.Prime.SemTake s t := by
  cases s <;> cases t <;> simp [semTakeB,Tile.Construction.Take.Prime.SemTake]

theorem namedTakeB_spec (s t : Nat) (b bp : Bool)
    (a z : Tile.Construction.Native.CommonSelectSourceDecoder.StateName)
    (hs : Tile.Construction.Family.SelectSpelling.stationStateNames[s]? = some a)
    (ht : Tile.Construction.Family.SelectSpelling.stationStateNames[t]? = some z) :
    namedTakeB s b bp t = true ↔ b = false ∧ bp = true ∧
        Tile.Construction.Take.Prime.SemTake a z := by
  simp only [namedTakeB,hs,ht,Bool.and_eq_true,Bool.not_eq_true',semTakeB_spec]
  tauto

end Tile.Construction.Select.PrefixEffect

namespace Tile.Construction.Passes.Cbp.Keys

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

end Tile.Construction.Passes.Cbp.Keys



end

-- source: Tile.Construction.Prefix.StationHandoffTransition
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.StationHandoffTransition

open Q6serGen Tile.Construction.Prefix.Transition

/-- The typed source adapter commutes with the next-state component of the
numeric generator. The kernel checks each finite control branch once, over the constructor
indices of the generated states (`QState.ofNat`, `QState.ofNat_ctorIdx`); the elaborator never
reduces a branch. -/
theorem sourceState_next (q : QState) (b : Bool) :
    (step (sourceState q) b).2 = sourceState (qdelta q b).2 := by
  have key : ∀ n, n < 447 → ∀ b : Bool,
      (step (sourceState (QState.ofNat n)) b).2 = sourceState (qdelta (QState.ofNat n) b).2 := by
    decide +kernel
  have hlt : q.ctorIdx < 447 := by cases q <;> decide
  have h := key q.ctorIdx hlt b
  rw [QState.ofNat_ctorIdx] at h
  exact h

/-- Full one-step agreement, pairing the existing written-bit theorem with
the next-state bridge required by the inter-station parent bond. -/
theorem sourceState_step (q : QState) (b : Bool) :
    step (sourceState q) b = ((qdelta q b).1, sourceState (qdelta q b).2) := by
  exact Prod.ext (Tile.Construction.Prefix.StationTemplateAgreement.sourceState_writtenBit q b)
    (sourceState_next q b)

end Tile.Construction.Prefix.StationHandoffTransition



end

-- source: Tile.Construction.Passes.Cbp.Level
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.Level

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Cbp.GridNodup

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

end Tile.Construction.Passes.Cbp.Level

namespace Tile.Construction.Passes.Cbp.Level.Boxes

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Cbp.GridNodup

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

open Tile.Checker.SegmentBoxes (Box Cover cornerBoxes polyline)

open Tile.Geometry.Segments (axisSegment axisSegment_nodup axisSegment_inBox axisSegment_ne_start polyFrom)

/-- A one-cell eastward source run consists only of its new endpoint. -/
theorem unit_east_endpoint (x y z : Int) (q : Pt)
    (hq : q ∈ axisSegment (x, y, z) (x + 1, y, z)) :
    q = (x + 1, y, z) := by
  have hbox := axisSegment_inBox (x, y, z) (x + 1, y, z) q hq
  have hne := axisSegment_ne_start (x, y, z) (x + 1, y, z) q hq
  unfold Tile.Geometry.Segments.InBox at hbox
  rcases hbox with ⟨hxlo, hxhi, hylo, hyhi, hzlo, hzhi⟩
  rw [min_eq_left (by omega : x ≤ x + 1)] at hxlo
  rw [max_eq_right (by omega : x ≤ x + 1)] at hxhi
  simp only [min_self, max_self] at hylo hyhi hzlo hzhi
  have hx : q.1 = x + 1 := by
    by_cases hneq : q.1 = x + 1
    · exact hneq
    have hs : q = (x, y, z) := by
      apply Prod.ext
      · omega
      · apply Prod.ext
        · change q.2.1 = y
          omega
        · change q.2.2 = z
          omega
    exact False.elim (hne hs)
  refine Prod.ext hx (Prod.ext ?_ ?_)
  · change q.2.1 = y
    omega
  · change q.2.2 = z
    omega

/-- A one-cell westward source run consists only of its new endpoint. -/
theorem unit_west_endpoint (x y z : Int) (q : Pt)
    (hq : q ∈ axisSegment (x, y, z) (x - 1, y, z)) :
    q = (x - 1, y, z) := by
  have hbox := axisSegment_inBox (x, y, z) (x - 1, y, z) q hq
  have hne := axisSegment_ne_start (x, y, z) (x - 1, y, z) q hq
  unfold Tile.Geometry.Segments.InBox at hbox
  rcases hbox with ⟨hxlo, hxhi, hylo, hyhi, hzlo, hzhi⟩
  rw [min_eq_right (by omega : x - 1 ≤ x)] at hxlo
  rw [max_eq_left (by omega : x - 1 ≤ x)] at hxhi
  simp only [min_self, max_self] at hylo hyhi hzlo hzhi
  have hx : q.1 = x - 1 := by
    by_cases hneq : q.1 = x - 1
    · exact hneq
    have hs : q = (x, y, z) := by
      apply Prod.ext
      · omega
      · apply Prod.ext
        · change q.2.1 = y
          omega
        · change q.2.2 = z
          omega
    exact False.elim (hne hs)
  refine Prod.ext hx (Prod.ext ?_ ?_)
  · change q.2.1 = y
    omega
  · change q.2.2 = z
    omega

/-- A one-cell downward source run consists only of its new endpoint. -/
theorem unit_down_endpoint (x y z : Int) (q : Pt)
    (hq : q ∈ axisSegment (x, y, z) (x, y, z - 1)) :
    q = (x, y, z - 1) := by
  have hbox := axisSegment_inBox (x, y, z) (x, y, z - 1) q hq
  have hne := axisSegment_ne_start (x, y, z) (x, y, z - 1) q hq
  unfold Tile.Geometry.Segments.InBox at hbox
  rcases hbox with ⟨hxlo, hxhi, hylo, hyhi, hzlo, hzhi⟩
  simp only [min_self, max_self] at hxlo hxhi hylo hyhi
  rw [min_eq_right (by omega : z - 1 ≤ z)] at hzlo
  rw [max_eq_left (by omega : z - 1 ≤ z)] at hzhi
  have hz : q.2.2 = z - 1 := by
    by_cases hneq : q.2.2 = z - 1
    · exact hneq
    have hs : q = (x, y, z) := by
      apply Prod.ext
      · omega
      · apply Prod.ext
        · change q.2.1 = y
          omega
        · change q.2.2 = z
          omega
    exact False.elim (hne hs)
  refine Prod.ext ?_ (Prod.ext ?_ hz)
  · change q.1 = x
    omega
  · change q.2.1 = y
    omega

/-- The last two ground levels remain strictly beyond the initial level. -/
theorem reader_ground_levels (b : Bool) :
    ∀ t : Int,
      min (if b then 2 else 0) (if b then 3 else -1) ≤ t →
      t ≤ max (if b then 2 else 0) (if b then 3 else -1) →
      t ≠ 1 := by
  cases b <;> simp <;> omega

/-- Concatenating individually simple, disjoint regions preserves simplicity. -/
theorem nodup_append_fresh {xs ys : List Pt}
    (hx : xs.Nodup) (hy : ys.Nodup)
    (hf : ∀ q ∈ xs, q ∉ ys) :
    (xs ++ ys).Nodup := by
  apply List.Nodup.append hx hy
  apply List.disjoint_left.mpr
  intro q hq hr
  exact hf q hq hr

/-- The original reader corners yield a simple path, using fresh
coordinate lanes instead of pairwise source-edge certificates. -/
theorem reader_corners_nodup (b : Bool) :
    (polyline (readerCorners b)).Nodup := by
  let c : Int := if b then 2 else 0
  let y : Int := if b then 3 else -1
  let entrance : List Pt :=
    (-1, 1, 1) :: axisSegment (-1, 1, 1) (1, 1, 1)
  let descent : List Pt :=
    axisSegment (1, 1, 1) (1, 1, 0)
  let outer_lane : List Pt :=
    axisSegment (1, 1, 0) (2, 1, 0) ++
      axisSegment (2, 1, 0) (2, c, 0)
  let inner_lane : List Pt :=
    axisSegment (2, c, 0) (1, c, 0) ++
      axisSegment (1, c, 0) (1, y, 0)
  let last_lane : List Pt :=
    axisSegment (1, y, 0) (0, y, 0)

  have hshape :
      polyline (readerCorners b) =
        entrance ++ (descent ++
          (outer_lane ++ (inner_lane ++ last_lane))) := by
    dsimp only [entrance, descent, outer_lane, inner_lane, last_lane, c, y]
    simp only [readerCorners, polyline, polyFrom,
      List.cons_append, List.append_assoc, List.append_nil]

  have hlevels : ∀ t : Int, min c y ≤ t → t ≤ max c y → t ≠ 1 := by
    simpa only [c, y] using reader_ground_levels b

  have hentrance : entrance.Nodup := by
    change ((-1, 1, 1) ::
      axisSegment (-1, 1, 1) (1, 1, 1)).Nodup
    apply List.nodup_cons.mpr
    constructor
    · intro h
      exact (axisSegment_ne_start _ _ _ h) rfl
    · exact axisSegment_nodup _ _

  have hdescent : descent.Nodup := axisSegment_nodup _ _

  have houter : outer_lane.Nodup := by
    change (axisSegment (1, 1, 0) (2, 1, 0) ++
      axisSegment (2, 1, 0) (2, c, 0)).Nodup
    apply List.Nodup.append (axisSegment_nodup _ _) (axisSegment_nodup _ _)
    apply List.disjoint_left.mpr
    intro q hleft hright
    have heq := unit_east_endpoint 1 1 0 q hleft
    exact (axisSegment_ne_start _ _ _ hright) heq

  have hinner : inner_lane.Nodup := by
    change (axisSegment (2, c, 0) (1, c, 0) ++
      axisSegment (1, c, 0) (1, y, 0)).Nodup
    apply List.Nodup.append (axisSegment_nodup _ _) (axisSegment_nodup _ _)
    apply List.disjoint_left.mpr
    intro q hleft hright
    have heq := unit_west_endpoint 2 c 0 q hleft
    exact (axisSegment_ne_start _ _ _ hright) heq

  have hlast : last_lane.Nodup := axisSegment_nodup _ _

  have entrance_height : ∀ q ∈ entrance, q.2.2 = 1 := by
    intro q hq
    change q ∈ ((-1, 1, 1) ::
      axisSegment (-1, 1, 1) (1, 1, 1)) at hq
    rcases List.mem_cons.mp hq with hq | hq
    · rw [hq]
    · have hbox := axisSegment_inBox _ _ q hq
      unfold Tile.Geometry.Segments.InBox at hbox
      rcases hbox with ⟨_, _, _, _, hzlo, hzhi⟩
      simp only [min_self, max_self] at hzlo hzhi
      omega

  have descent_point : ∀ q ∈ descent, q = (1, 1, 0) := by
    intro q hq
    exact unit_down_endpoint 1 1 1 q hq

  have outer_region :
      ∀ q ∈ outer_lane, q.1 = 2 ∧ q.2.2 = 0 := by
    intro q hq
    change q ∈ (axisSegment (1, 1, 0) (2, 1, 0) ++
      axisSegment (2, 1, 0) (2, c, 0)) at hq
    rcases List.mem_append.mp hq with hq | hq
    · have heq := unit_east_endpoint 1 1 0 q hq
      rw [heq]
      exact ⟨rfl, rfl⟩
    · have hbox := axisSegment_inBox _ _ q hq
      unfold Tile.Geometry.Segments.InBox at hbox
      rcases hbox with ⟨hxlo, hxhi, _, _, hzlo, hzhi⟩
      simp only [min_self, max_self] at hxlo hxhi hzlo hzhi
      exact ⟨by omega, by omega⟩

  have inner_region :
      ∀ q ∈ inner_lane,
        q.1 = 1 ∧ q.2.2 = 0 ∧ q.2.1 ≠ 1 := by
    intro q hq
    change q ∈ (axisSegment (2, c, 0) (1, c, 0) ++
      axisSegment (1, c, 0) (1, y, 0)) at hq
    rcases List.mem_append.mp hq with hq | hq
    · have heq := unit_west_endpoint 2 c 0 q hq
      rw [heq]
      have hc : c ≠ 1 := by
        dsimp [c]
        cases b <;> omega
      exact ⟨rfl, rfl, hc⟩
    · have hbox := axisSegment_inBox _ _ q hq
      unfold Tile.Geometry.Segments.InBox at hbox
      rcases hbox with ⟨hxlo, hxhi, hylo, hyhi, hzlo, hzhi⟩
      simp only [min_self, max_self] at hxlo hxhi hzlo hzhi
      exact ⟨by omega, by omega, hlevels q.2.1 hylo hyhi⟩

  have last_region :
      ∀ q ∈ last_lane, q.1 = 0 ∧ q.2.2 = 0 := by
    intro q hq
    have heq := unit_west_endpoint 1 y 0 q hq
    rw [heq]
    exact ⟨rfl, rfl⟩

  have hinner_last : (inner_lane ++ last_lane).Nodup := by
    apply nodup_append_fresh hinner hlast
    intro q hq hlastq
    have hx := (inner_region q hq).1
    have hx' := (last_region q hlastq).1
    omega

  have houter_rest :
      (outer_lane ++ (inner_lane ++ last_lane)).Nodup := by
    apply nodup_append_fresh houter hinner_last
    intro q hq htail
    have hx := (outer_region q hq).1
    rcases List.mem_append.mp htail with hi | hf
    · have hx' := (inner_region q hi).1
      omega
    · have hx' := (last_region q hf).1
      omega

  have hdescent_rest :
      (descent ++ (outer_lane ++ (inner_lane ++ last_lane))).Nodup := by
    apply nodup_append_fresh hdescent houter_rest
    intro q hq htail
    have heq := descent_point q hq
    rcases List.mem_append.mp htail with ho | ht
    · have hx := (outer_region q ho).1
      rw [heq] at hx
      omega
    · rcases List.mem_append.mp ht with hi | hf
      · have hy := (inner_region q hi).2.2
        have hqy : q.2.1 = 1 := by simpa [heq]
        exact hy hqy
      · have hx := (last_region q hf).1
        rw [heq] at hx
        omega

  have hfull :
      (entrance ++ (descent ++
        (outer_lane ++ (inner_lane ++ last_lane)))).Nodup := by
    apply nodup_append_fresh hentrance hdescent_rest
    intro q hq htail
    have hz := entrance_height q hq
    rcases List.mem_append.mp htail with hd | ht
    · have heq := descent_point q hd
      simp [heq] at hz
    · rcases List.mem_append.mp ht with ho | ht'
      · have hz' := (outer_region q ho).2
        omega
      · rcases List.mem_append.mp ht' with hi | hf
        · have hz' := (inner_region q hi).2.1
          omega
        · have hz' := (last_region q hf).2
          omega

  rw [hshape]
  exact hfull

/-- A positive x run has the strict half-open lower x boundary. -/
theorem guide_east_bounds (a b y z : Int) (hab : a < b)
    (q : Pt) (hq : q ∈ axisSegment (a, y, z) (b, y, z)) :
    a < q.1 ∧ q.1 ≤ b ∧ q.2.1 = y ∧ q.2.2 = z := by
  have hb := axisSegment_inBox (a, y, z) (b, y, z) q hq
  have hn := axisSegment_ne_start (a, y, z) (b, y, z) q hq
  unfold Tile.Geometry.Segments.InBox at hb
  rcases hb with ⟨hxlo, hxhi, hylo, hyhi, hzlo, hzhi⟩
  rw [min_eq_left (le_of_lt hab)] at hxlo
  rw [max_eq_right (le_of_lt hab)] at hxhi
  simp only [min_self, max_self] at hylo hyhi hzlo hzhi
  have hxne : q.1 ≠ a := by
    intro he
    apply hn
    apply Prod.ext
    · exact he
    · apply Prod.ext
      · change q.2.1 = y
        omega
      · change q.2.2 = z
        omega
  exact ⟨by omega, hxhi, by omega, by omega⟩

/-- A negative x run has the strict half-open upper x boundary. -/
theorem guide_west_bounds (a b y z : Int) (hab : a < b)
    (q : Pt) (hq : q ∈ axisSegment (b, y, z) (a, y, z)) :
    a ≤ q.1 ∧ q.1 < b ∧ q.2.1 = y ∧ q.2.2 = z := by
  have hb := axisSegment_inBox (b, y, z) (a, y, z) q hq
  have hn := axisSegment_ne_start (b, y, z) (a, y, z) q hq
  unfold Tile.Geometry.Segments.InBox at hb
  rcases hb with ⟨hxlo, hxhi, hylo, hyhi, hzlo, hzhi⟩
  rw [min_eq_right (le_of_lt hab)] at hxlo
  rw [max_eq_left (le_of_lt hab)] at hxhi
  simp only [min_self, max_self] at hylo hyhi hzlo hzhi
  have hxne : q.1 ≠ b := by
    intro he
    apply hn
    apply Prod.ext
    · exact he
    · apply Prod.ext
      · change q.2.1 = y
        omega
      · change q.2.2 = z
        omega
  exact ⟨hxlo, by omega, by omega, by omega⟩

/-- A positive y run has the strict half-open lower y boundary. -/
theorem guide_north_bounds (x z a b : Int) (hab : a < b)
    (q : Pt) (hq : q ∈ axisSegment (x, a, z) (x, b, z)) :
    a < q.2.1 ∧ q.2.1 ≤ b ∧ q.1 = x ∧ q.2.2 = z := by
  have hb := axisSegment_inBox (x, a, z) (x, b, z) q hq
  have hn := axisSegment_ne_start (x, a, z) (x, b, z) q hq
  unfold Tile.Geometry.Segments.InBox at hb
  rcases hb with ⟨hxlo, hxhi, hylo, hyhi, hzlo, hzhi⟩
  rw [min_eq_left (le_of_lt hab)] at hylo
  rw [max_eq_right (le_of_lt hab)] at hyhi
  simp only [min_self, max_self] at hxlo hxhi hzlo hzhi
  have hyne : q.2.1 ≠ a := by
    intro he
    apply hn
    apply Prod.ext
    · change q.1 = x
      omega
    · apply Prod.ext
      · exact he
      · change q.2.2 = z
        omega
  exact ⟨by omega, hyhi, by omega, by omega⟩

/-- A negative y run has the strict half-open upper y boundary. -/
theorem guide_south_bounds (x z a b : Int) (hab : a < b)
    (q : Pt) (hq : q ∈ axisSegment (x, b, z) (x, a, z)) :
    a ≤ q.2.1 ∧ q.2.1 < b ∧ q.1 = x ∧ q.2.2 = z := by
  have hb := axisSegment_inBox (x, b, z) (x, a, z) q hq
  have hn := axisSegment_ne_start (x, b, z) (x, a, z) q hq
  unfold Tile.Geometry.Segments.InBox at hb
  rcases hb with ⟨hxlo, hxhi, hylo, hyhi, hzlo, hzhi⟩
  rw [min_eq_right (le_of_lt hab)] at hylo
  rw [max_eq_left (le_of_lt hab)] at hyhi
  simp only [min_self, max_self] at hxlo hxhi hzlo hzhi
  have hyne : q.2.1 ≠ b := by
    intro he
    apply hn
    apply Prod.ext
    · change q.1 = x
      omega
    · apply Prod.ext
      · exact he
      · change q.2.2 = z
        omega
  exact ⟨hylo, by omega, by omega, by omega⟩

/-- A positive z run has the strict half-open lower z boundary. -/
theorem guide_up_bounds (x y a b : Int) (hab : a < b)
    (q : Pt) (hq : q ∈ axisSegment (x, y, a) (x, y, b)) :
    a < q.2.2 ∧ q.2.2 ≤ b ∧ q.1 = x ∧ q.2.1 = y := by
  have hb := axisSegment_inBox (x, y, a) (x, y, b) q hq
  have hn := axisSegment_ne_start (x, y, a) (x, y, b) q hq
  unfold Tile.Geometry.Segments.InBox at hb
  rcases hb with ⟨hxlo, hxhi, hylo, hyhi, hzlo, hzhi⟩
  rw [min_eq_left (le_of_lt hab)] at hzlo
  rw [max_eq_right (le_of_lt hab)] at hzhi
  simp only [min_self, max_self] at hxlo hxhi hylo hyhi
  have hzne : q.2.2 ≠ a := by
    intro he
    apply hn
    apply Prod.ext
    · change q.1 = x
      omega
    · apply Prod.ext
      · change q.2.1 = y
        omega
      · exact he
  exact ⟨by omega, hzhi, by omega, by omega⟩

/-- A negative z run has the strict half-open upper z boundary. -/
theorem guide_down_bounds (x y a b : Int) (hab : a < b)
    (q : Pt) (hq : q ∈ axisSegment (x, y, b) (x, y, a)) :
    a ≤ q.2.2 ∧ q.2.2 < b ∧ q.1 = x ∧ q.2.1 = y := by
  have hb := axisSegment_inBox (x, y, b) (x, y, a) q hq
  have hn := axisSegment_ne_start (x, y, b) (x, y, a) q hq
  unfold Tile.Geometry.Segments.InBox at hb
  rcases hb with ⟨hxlo, hxhi, hylo, hyhi, hzlo, hzhi⟩
  rw [min_eq_right (le_of_lt hab)] at hzlo
  rw [max_eq_left (le_of_lt hab)] at hzhi
  simp only [min_self, max_self] at hxlo hxhi hylo hyhi
  have hzne : q.2.2 ≠ b := by
    intro he
    apply hn
    apply Prod.ext
    · change q.1 = x
      omega
    · apply Prod.ext
      · change q.2.1 = y
        omega
      · exact he
  exact ⟨hzlo, by omega, by omega, by omega⟩

/-- Guide-only HALF-OPEN source path. Its start is not prepended. -/
theorem guide_phase_nodup (start_x : Int) (hstart : start_x < 12) :
    (polyFrom (start_x, 1, 0) guideCorners).Nodup := by
  let ingress : List Pt :=
    axisSegment (start_x, 1, 0) (12, 1, 0) ++
    axisSegment (12, 1, 0) (12, 6, 0)
  let rise : List Pt :=
    axisSegment (12, 6, 0) (12, 6, 7) ++
    axisSegment (12, 6, 7) (31, 6, 7)
  let elbow : List Pt :=
    axisSegment (31, 6, 7) (31, 9, 7) ++
    (axisSegment (31, 9, 7) (31, 9, 6) ++
     axisSegment (31, 9, 6) (31, 7, 6))
  let west : List Pt := axisSegment (31, 7, 6) (26, 7, 6)
  let drop : List Pt := axisSegment (26, 7, 6) (26, 7, 0)
  let backtrack : List Pt := axisSegment (26, 7, 0) (26, 1, 0)
  let exit_rail : List Pt := axisSegment (26, 1, 0) (31, 1, 0)

  have hshape :
      polyFrom (start_x, 1, 0) guideCorners =
        ingress ++ (rise ++
          (elbow ++ (west ++ (drop ++ (backtrack ++ exit_rail))))) := by
    dsimp only [ingress, rise, elbow, west, drop, backtrack, exit_rail]
    simp only [guideCorners, polyFrom, List.cons_append,
      List.append_assoc, List.append_nil]

  -- Corridor facts, derived directly from source half-open run bounds.
  have ingress_region : ∀ q ∈ ingress,
      q.1 ≤ 12 ∧ q.2.1 ≤ 6 ∧ q.2.2 = 0 := by
    intro q hq
    change q ∈ (axisSegment (start_x, 1, 0) (12, 1, 0) ++
      axisSegment (12, 1, 0) (12, 6, 0)) at hq
    rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨_, hx, hy, hz⟩ :=
        guide_east_bounds start_x 12 1 0 hstart q hq
      exact ⟨hx, by omega, hz⟩
    · obtain ⟨_, hy, hx, hz⟩ :=
        guide_north_bounds 12 0 1 6 (by omega) q hq
      exact ⟨by omega, hy, hz⟩

  have rise_region : ∀ q ∈ rise,
      q.2.1 = 6 ∧ 1 ≤ q.2.2 := by
    intro q hq
    change q ∈ (axisSegment (12, 6, 0) (12, 6, 7) ++
      axisSegment (12, 6, 7) (31, 6, 7)) at hq
    rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨hz, _, _, hy⟩ :=
        guide_up_bounds 12 6 0 7 (by omega) q hq
      exact ⟨hy, by omega⟩
    · obtain ⟨_, _, hy, hz⟩ :=
        guide_east_bounds 12 31 6 7 (by omega) q hq
      exact ⟨hy, by omega⟩

  have elbow_region : ∀ q ∈ elbow,
      q.1 = 31 ∧ 7 ≤ q.2.1 ∧ 6 ≤ q.2.2 := by
    intro q hq
    change q ∈ (axisSegment (31, 6, 7) (31, 9, 7) ++
      (axisSegment (31, 9, 7) (31, 9, 6) ++
       axisSegment (31, 9, 6) (31, 7, 6))) at hq
    rcases List.mem_append.mp hq with hq | htail
    · obtain ⟨hy, _, hx, hz⟩ :=
        guide_north_bounds 31 7 6 9 (by omega) q hq
      exact ⟨hx, by omega, by omega⟩
    · rcases List.mem_append.mp htail with hdown | hsouth
      · obtain ⟨hz, _, hx, hy⟩ :=
          guide_down_bounds 31 9 6 7 (by omega) q hdown
        exact ⟨hx, by omega, hz⟩
      · obtain ⟨hy, _, hx, hz⟩ :=
          guide_south_bounds 31 6 7 9 (by omega) q hsouth
        exact ⟨hx, hy, by omega⟩

  have west_region : ∀ q ∈ west,
      q.1 ≤ 30 ∧ q.2.1 = 7 ∧ q.2.2 = 6 := by
    intro q hq
    have h := guide_west_bounds 26 31 7 6 (by omega) q hq
    exact ⟨by omega, h.2.2.1, h.2.2.2⟩

  have drop_region : ∀ q ∈ drop,
      q.1 = 26 ∧ q.2.1 = 7 ∧ q.2.2 ≤ 5 := by
    intro q hq
    obtain ⟨_, hz, hx, hy⟩ :=
      guide_down_bounds 26 7 0 6 (by omega) q hq
    exact ⟨hx, hy, by omega⟩

  have backtrack_region : ∀ q ∈ backtrack,
      q.1 = 26 ∧ q.2.2 = 0 ∧ q.2.1 ≤ 6 := by
    intro q hq
    obtain ⟨_, hy, hx, hz⟩ :=
      guide_south_bounds 26 0 1 7 (by omega) q hq
    exact ⟨hx, hz, by omega⟩

  have exit_region : ∀ q ∈ exit_rail,
      27 ≤ q.1 ∧ q.2.1 = 1 ∧ q.2.2 = 0 := by
    intro q hq
    obtain ⟨hx, _, hy, hz⟩ :=
      guide_east_bounds 26 31 1 0 (by omega) q hq
    exact ⟨by omega, hy, hz⟩

  -- Internal freshness at the source joins of the multi-run corridors.
  have ingress_nodup : ingress.Nodup := by
    change (axisSegment (start_x, 1, 0) (12, 1, 0) ++
      axisSegment (12, 1, 0) (12, 6, 0)).Nodup
    apply List.Nodup.append (axisSegment_nodup _ _) (axisSegment_nodup _ _)
    apply List.disjoint_left.mpr
    intro q hleft hright
    obtain ⟨_, _, hy, _⟩ :=
      guide_east_bounds start_x 12 1 0 hstart q hleft
    obtain ⟨hygt, _, _, _⟩ :=
      guide_north_bounds 12 0 1 6 (by omega) q hright
    omega

  have rise_nodup : rise.Nodup := by
    change (axisSegment (12, 6, 0) (12, 6, 7) ++
      axisSegment (12, 6, 7) (31, 6, 7)).Nodup
    apply List.Nodup.append (axisSegment_nodup _ _) (axisSegment_nodup _ _)
    apply List.disjoint_left.mpr
    intro q hleft hright
    obtain ⟨_, _, hx, _⟩ :=
      guide_up_bounds 12 6 0 7 (by omega) q hleft
    obtain ⟨hxgt, _, _, _⟩ :=
      guide_east_bounds 12 31 6 7 (by omega) q hright
    omega

  have elbow_tail_nodup :
      (axisSegment (31, 9, 7) (31, 9, 6) ++
       axisSegment (31, 9, 6) (31, 7, 6)).Nodup := by
    apply List.Nodup.append (axisSegment_nodup _ _) (axisSegment_nodup _ _)
    apply List.disjoint_left.mpr
    intro q hleft hright
    obtain ⟨_, _, _, hy⟩ :=
      guide_down_bounds 31 9 6 7 (by omega) q hleft
    obtain ⟨_, hylt, _, _⟩ :=
      guide_south_bounds 31 6 7 9 (by omega) q hright
    omega

  have elbow_nodup : elbow.Nodup := by
    change (axisSegment (31, 6, 7) (31, 9, 7) ++
      (axisSegment (31, 9, 7) (31, 9, 6) ++
       axisSegment (31, 9, 6) (31, 7, 6))).Nodup
    apply nodup_append_fresh (axisSegment_nodup _ _) elbow_tail_nodup
    intro q hleft htail
    obtain ⟨_, _, _, hz⟩ :=
      guide_north_bounds 31 7 6 9 (by omega) q hleft
    rcases List.mem_append.mp htail with hdown | hsouth
    · have h := guide_down_bounds 31 9 6 7 (by omega) q hdown
      omega
    · have h := guide_south_bounds 31 6 7 9 (by omega) q hsouth
      omega

  have west_nodup : west.Nodup := axisSegment_nodup _ _
  have drop_nodup : drop.Nodup := axisSegment_nodup _ _
  have backtrack_nodup : backtrack.Nodup := axisSegment_nodup _ _
  have exit_nodup : exit_rail.Nodup := axisSegment_nodup _ _

  -- Concatenation of the coordinate corridors preserves simplicity.
  have backtrack_exit_nodup : (backtrack ++ exit_rail).Nodup := by
    apply nodup_append_fresh backtrack_nodup exit_nodup
    intro q hback hexit
    have hx := (backtrack_region q hback).1
    have hx' := (exit_region q hexit).1
    omega

  have drop_tail_nodup :
      (drop ++ (backtrack ++ exit_rail)).Nodup := by
    apply nodup_append_fresh drop_nodup backtrack_exit_nodup
    intro q hdrop htail
    have h := drop_region q hdrop
    rcases List.mem_append.mp htail with hback | hexit
    · have hy := (backtrack_region q hback).2.2
      omega
    · have hx := (exit_region q hexit).1
      omega

  have west_tail_nodup :
      (west ++ (drop ++ (backtrack ++ exit_rail))).Nodup := by
    apply nodup_append_fresh west_nodup drop_tail_nodup
    intro q hwest htail
    have hz := (west_region q hwest).2.2
    rcases List.mem_append.mp htail with hdrop | htail
    · have hz' := (drop_region q hdrop).2.2
      omega
    · rcases List.mem_append.mp htail with hback | hexit
      · have hz' := (backtrack_region q hback).2.1
        omega
      · have hz' := (exit_region q hexit).2.2
        omega

  have elbow_tail_all_nodup :
      (elbow ++ (west ++ (drop ++ (backtrack ++ exit_rail)))).Nodup := by
    apply nodup_append_fresh elbow_nodup west_tail_nodup
    intro q helbow htail
    have he := elbow_region q helbow
    rcases List.mem_append.mp htail with hwest | htail
    · have hx := (west_region q hwest).1
      omega
    · rcases List.mem_append.mp htail with hdrop | htail
      · have hx := (drop_region q hdrop).1
        omega
      · rcases List.mem_append.mp htail with hback | hexit
        · have hx := (backtrack_region q hback).1
          omega
        · have hz := (exit_region q hexit).2.2
          omega

  have rise_tail_nodup :
      (rise ++ (elbow ++
        (west ++ (drop ++ (backtrack ++ exit_rail))))).Nodup := by
    apply nodup_append_fresh rise_nodup elbow_tail_all_nodup
    intro q hrise htail
    have hr := rise_region q hrise
    rcases List.mem_append.mp htail with helbow | htail
    · have hy := (elbow_region q helbow).2.1
      omega
    · rcases List.mem_append.mp htail with hwest | htail
      · have hy := (west_region q hwest).2.1
        omega
      · rcases List.mem_append.mp htail with hdrop | htail
        · have hy := (drop_region q hdrop).2.1
          omega
        · rcases List.mem_append.mp htail with hback | hexit
          · have hz := (backtrack_region q hback).2.1
            omega
          · have hz := (exit_region q hexit).2.2
            omega

  have full_nodup :
      (ingress ++ (rise ++ (elbow ++
        (west ++ (drop ++ (backtrack ++ exit_rail)))))).Nodup := by
    apply nodup_append_fresh ingress_nodup rise_tail_nodup
    intro q hingress htail
    have hi := ingress_region q hingress
    rcases List.mem_append.mp htail with hrise | htail
    · have hz := (rise_region q hrise).2
      omega
    · rcases List.mem_append.mp htail with helbow | htail
      · have hz := (elbow_region q helbow).2.2
        omega
      · rcases List.mem_append.mp htail with hwest | htail
        · have hz := (west_region q hwest).2.2
          omega
        · rcases List.mem_append.mp htail with hdrop | htail
          · have hx := (drop_region q hdrop).1
            omega
          · rcases List.mem_append.mp htail with hback | hexit
            · have hx := (backtrack_region q hback).1
              omega
            · have hx := (exit_region q hexit).1
              omega

  rw [hshape]
  exact full_nodup

/-- CBP guide at the actual store endpoint, for both source parities. -/
theorem guide_phase_nodup_station (odd : Bool) :
    (polyFrom ((if odd then 5 else 3), 1, 0) guideCorners).Nodup := by
  apply guide_phase_nodup
  cases odd <;> omega

theorem axis_segment_self (x y z : Int) :
    axisSegment (x, y, z) (x, y, z) = [] := by
  simp [axisSegment]

theorem even_store_phase (b bp : Bool) :
    (polyFrom (0, if b then 3 else -1, 0) (storeCorners false b bp)).Nodup ∧
    ∀ q : Pt,
      q ∈ polyFrom (0, if b then 3 else -1, 0) (storeCorners false b bp) →
      q.1 ≤ 3 ∧ 0 ≤ q.2.2 ∧ q.2.2 ≤ 3 ∧
      (q.2.2 = 0 →
        (17 ≤ q.2.1 ∧ 2 ≤ q.1) ∨ (q.2.1 = 1 ∧ 3 ≤ q.1)) ∧
      (q.2.2 = 1 →
        ((q.2.1 = (if b then 3 else -1)) ∧ -1 ≤ q.1 ∧ q.1 ≤ 0) ∨
        17 ≤ q.2.1 ∨ (q.2.1 = 1 ∧ 3 ≤ q.1)) := by
  let y : Int := if b then 3 else -1
  let h : Int := if bp then 17 else 19
  have hyh : y < h := by
    dsimp [y, h]
    cases b <;> cases bp <;> omega
  have hh : 17 ≤ h ∧ h ≤ 19 := by
    dsimp [h]
    cases bp <;> omega

  -- The five ordered source ducts; the optional h-to-19 run is empty for h=19.
  let inlet : List Pt :=
    axisSegment (0, y, 0) (0, y, 2) ++
    axisSegment (0, y, 2) (0, h, 2)
  let high : List Pt :=
    axisSegment (0, h, 2) (2, h, 2) ++
    axisSegment (2, h, 2) (2, h, 0)
  let ground : List Pt :=
    axisSegment (2, h, 0) (3, h, 0) ++
    axisSegment (3, h, 0) (3, 19, 0)
  let rise : List Pt := axisSegment (3, 19, 0) (3, 19, 3)
  let finish : List Pt :=
    axisSegment (3, 19, 3) (3, 1, 3) ++
    axisSegment (3, 1, 3) (3, 1, 0)

  have source_eq :
      polyFrom (0, y, 0) (storeCorners false b bp) =
        inlet ++ high ++ ground ++ rise ++ finish := by
    cases bp <;>
      simp [storeCorners, polyFrom, inlet, high, ground,
        rise, finish, y, h, List.append_assoc, axis_segment_self]

  have ground_north (q : Pt)
      (hq : q ∈ axisSegment (3, h, 0) (3, 19, 0)) :
      h < q.2.1 ∧ q.2.1 ≤ 19 ∧ q.1 = 3 ∧ q.2.2 = 0 := by
    by_cases hlt : h < 19
    · exact guide_north_bounds 3 0 h 19 hlt q hq
    · have heq : h = 19 := by omega
      rw [heq] at hq
      simp [axis_segment_self] at hq

  have inlet_region (q : Pt) (hq : q ∈ inlet) :
      q.1 = 0 ∧
      ((q.2.2 = 1 ∧ q.2.1 = y) ∨
       (q.2.2 = 2 ∧ y ≤ q.2.1 ∧ q.2.1 ≤ h)) := by
    rcases q with ⟨x, t, z⟩
    change (x, t, z) ∈ axisSegment (0, y, 0) (0, y, 2) ++
      axisSegment (0, y, 2) (0, h, 2) at hq
    rcases List.mem_append.mp hq with ha | hb
    · have hbound := guide_up_bounds 0 y 0 2 (by omega) (x, t, z) ha
      change 0 < z ∧ z ≤ 2 ∧ x = 0 ∧ t = y at hbound
      change x = 0 ∧ ((z = 1 ∧ t = y) ∨
        (z = 2 ∧ y ≤ t ∧ t ≤ h))
      omega
    · have hbound := guide_north_bounds 0 2 y h hyh (x, t, z) hb
      change y < t ∧ t ≤ h ∧ x = 0 ∧ z = 2 at hbound
      change x = 0 ∧ ((z = 1 ∧ t = y) ∨
        (z = 2 ∧ y ≤ t ∧ t ≤ h))
      omega

  have high_region (q : Pt) (hq : q ∈ high) :
      (1 ≤ q.1 ∧ q.1 ≤ 2 ∧ q.2.1 = h ∧ q.2.2 = 2) ∨
      (q.1 = 2 ∧ q.2.1 = h ∧ 0 ≤ q.2.2 ∧ q.2.2 ≤ 1) := by
    rcases q with ⟨x, t, z⟩
    change (x, t, z) ∈ axisSegment (0, h, 2) (2, h, 2) ++
      axisSegment (2, h, 2) (2, h, 0) at hq
    rcases List.mem_append.mp hq with ha | hb
    · have hbound := guide_east_bounds 0 2 h 2 (by omega) (x, t, z) ha
      change 0 < x ∧ x ≤ 2 ∧ t = h ∧ z = 2 at hbound
      change (1 ≤ x ∧ x ≤ 2 ∧ t = h ∧ z = 2) ∨
        (x = 2 ∧ t = h ∧ 0 ≤ z ∧ z ≤ 1)
      omega
    · have hbound := guide_down_bounds 2 h 0 2 (by omega) (x, t, z) hb
      change 0 ≤ z ∧ z < 2 ∧ x = 2 ∧ t = h at hbound
      change (1 ≤ x ∧ x ≤ 2 ∧ t = h ∧ z = 2) ∨
        (x = 2 ∧ t = h ∧ 0 ≤ z ∧ z ≤ 1)
      omega

  have ground_region (q : Pt) (hq : q ∈ ground) :
      q.1 = 3 ∧ h ≤ q.2.1 ∧ q.2.1 ≤ 19 ∧ q.2.2 = 0 := by
    rcases q with ⟨x, t, z⟩
    change (x, t, z) ∈ axisSegment (2, h, 0) (3, h, 0) ++
      axisSegment (3, h, 0) (3, 19, 0) at hq
    rcases List.mem_append.mp hq with ha | hb
    · have he := unit_east_endpoint 2 h 0 (x, t, z) ha
      simp only [Prod.mk.injEq] at he
      change x = 3 ∧ h ≤ t ∧ t ≤ 19 ∧ z = 0
      omega
    · have he := ground_north (x, t, z) hb
      change h < t ∧ t ≤ 19 ∧ x = 3 ∧ z = 0 at he
      change x = 3 ∧ h ≤ t ∧ t ≤ 19 ∧ z = 0
      omega

  have rise_region (q : Pt) (hq : q ∈ rise) :
      q.1 = 3 ∧ q.2.1 = 19 ∧ 1 ≤ q.2.2 ∧ q.2.2 ≤ 3 := by
    rcases q with ⟨x, t, z⟩
    have hb := guide_up_bounds 3 19 0 3 (by omega) (x, t, z) hq
    change 0 < z ∧ z ≤ 3 ∧ x = 3 ∧ t = 19 at hb
    change x = 3 ∧ t = 19 ∧ 1 ≤ z ∧ z ≤ 3
    omega

  have finish_region (q : Pt) (hq : q ∈ finish) :
      q.1 = 3 ∧
      ((q.2.2 = 3 ∧ 1 ≤ q.2.1 ∧ q.2.1 < 19) ∨
       (q.2.1 = 1 ∧ 0 ≤ q.2.2 ∧ q.2.2 ≤ 2)) := by
    rcases q with ⟨x, t, z⟩
    change (x, t, z) ∈ axisSegment (3, 19, 3) (3, 1, 3) ++
      axisSegment (3, 1, 3) (3, 1, 0) at hq
    rcases List.mem_append.mp hq with ha | hb
    · have he := guide_south_bounds 3 3 1 19 (by omega) (x, t, z) ha
      change 1 ≤ t ∧ t < 19 ∧ x = 3 ∧ z = 3 at he
      change x = 3 ∧ ((z = 3 ∧ 1 ≤ t ∧ t < 19) ∨
        (t = 1 ∧ 0 ≤ z ∧ z ≤ 2))
      omega
    · have he := guide_down_bounds 3 1 0 3 (by omega) (x, t, z) hb
      change 0 ≤ z ∧ z < 3 ∧ x = 3 ∧ t = 1 at he
      change x = 3 ∧ ((z = 3 ∧ 1 ≤ t ∧ t < 19) ∨
        (t = 1 ∧ 0 ≤ z ∧ z ≤ 2))
      omega

  -- Each phase itself is simple; shared waypoints are excluded at the
  -- starts of later half-open segments.
  have inlet_nodup : inlet.Nodup := by
    change (axisSegment (0, y, 0) (0, y, 2) ++
      axisSegment (0, y, 2) (0, h, 2)).Nodup
    apply nodup_append_fresh (axisSegment_nodup _ _) (axisSegment_nodup _ _)
    intro q ha hb
    rcases q with ⟨x, t, z⟩
    have hleft := guide_up_bounds 0 y 0 2 (by omega) (x, t, z) ha
    have hright := guide_north_bounds 0 2 y h hyh (x, t, z) hb
    change 0 < z ∧ z ≤ 2 ∧ x = 0 ∧ t = y at hleft
    change y < t ∧ t ≤ h ∧ x = 0 ∧ z = 2 at hright
    omega

  have high_nodup : high.Nodup := by
    change (axisSegment (0, h, 2) (2, h, 2) ++
      axisSegment (2, h, 2) (2, h, 0)).Nodup
    apply nodup_append_fresh (axisSegment_nodup _ _) (axisSegment_nodup _ _)
    intro q ha hb
    rcases q with ⟨x, t, z⟩
    have hleft := guide_east_bounds 0 2 h 2 (by omega) (x, t, z) ha
    have hright := guide_down_bounds 2 h 0 2 (by omega) (x, t, z) hb
    change 0 < x ∧ x ≤ 2 ∧ t = h ∧ z = 2 at hleft
    change 0 ≤ z ∧ z < 2 ∧ x = 2 ∧ t = h at hright
    omega

  have ground_nodup : ground.Nodup := by
    change (axisSegment (2, h, 0) (3, h, 0) ++
      axisSegment (3, h, 0) (3, 19, 0)).Nodup
    apply nodup_append_fresh (axisSegment_nodup _ _) (axisSegment_nodup _ _)
    intro q ha hb
    rcases q with ⟨x, t, z⟩
    have he := unit_east_endpoint 2 h 0 (x, t, z) ha
    simp only [Prod.mk.injEq] at he
    have hn := ground_north (x, t, z) hb
    change h < t ∧ t ≤ 19 ∧ x = 3 ∧ z = 0 at hn
    omega

  have rise_nodup : rise.Nodup := axisSegment_nodup _ _

  have finish_nodup : finish.Nodup := by
    change (axisSegment (3, 19, 3) (3, 1, 3) ++
      axisSegment (3, 1, 3) (3, 1, 0)).Nodup
    apply nodup_append_fresh (axisSegment_nodup _ _) (axisSegment_nodup _ _)
    intro q ha hb
    rcases q with ⟨x, t, z⟩
    have hs := guide_south_bounds 3 3 1 19 (by omega) (x, t, z) ha
    have hd := guide_down_bounds 3 1 0 3 (by omega) (x, t, z) hb
    change 1 ≤ t ∧ t < 19 ∧ x = 3 ∧ z = 3 at hs
    change 0 ≤ z ∧ z < 3 ∧ x = 3 ∧ t = 1 at hd
    omega

  -- The coordinate regions remain disjoint under concatenation.
  have inlet_high_nodup : (inlet ++ high).Nodup := by
    apply nodup_append_fresh inlet_nodup high_nodup
    intro q hi hh'
    have ha := inlet_region q hi
    have hb := high_region q hh'
    omega

  have inlet_high_ground_nodup : ((inlet ++ high) ++ ground).Nodup := by
    apply nodup_append_fresh inlet_high_nodup ground_nodup
    intro q hprefix hg
    have hc := ground_region q hg
    rcases List.mem_append.mp hprefix with hi | hh'
    · have ha := inlet_region q hi
      omega
    · have ha := high_region q hh'
      omega

  have inlet_high_ground_rise_nodup :
      (((inlet ++ high) ++ ground) ++ rise).Nodup := by
    apply nodup_append_fresh inlet_high_ground_nodup rise_nodup
    intro q hprefix hr
    have hc := rise_region q hr
    rcases List.mem_append.mp hprefix with hprefix | hg
    · rcases List.mem_append.mp hprefix with hi | hh'
      · have ha := inlet_region q hi
        omega
      · have ha := high_region q hh'
        omega
    · have ha := ground_region q hg
      omega

  have all_nodup :
      ((((inlet ++ high) ++ ground) ++ rise) ++ finish).Nodup := by
    apply nodup_append_fresh inlet_high_ground_rise_nodup finish_nodup
    intro q hprefix hf
    have hc := finish_region q hf
    rcases List.mem_append.mp hprefix with hprefix | hr
    · rcases List.mem_append.mp hprefix with hprefix | hg
      · rcases List.mem_append.mp hprefix with hi | hh'
        · have ha := inlet_region q hi
          omega
        · have ha := high_region q hh'
          omega
      · have ha := ground_region q hg
        omega
    · have ha := rise_region q hr
      omega

  constructor
  · change (polyFrom (0, y, 0) (storeCorners false b bp)).Nodup
    rw [source_eq]
    simpa only [List.append_assoc] using all_nodup
  · intro q hq
    change q ∈ polyFrom (0, y, 0) (storeCorners false b bp) at hq
    rw [source_eq] at hq
    change q.1 ≤ 3 ∧ 0 ≤ q.2.2 ∧ q.2.2 ≤ 3 ∧
      (q.2.2 = 0 →
        (17 ≤ q.2.1 ∧ 2 ≤ q.1) ∨ (q.2.1 = 1 ∧ 3 ≤ q.1)) ∧
      (q.2.2 = 1 →
        ((q.2.1 = y) ∧ -1 ≤ q.1 ∧ q.1 ≤ 0) ∨
        17 ≤ q.2.1 ∨ (q.2.1 = 1 ∧ 3 ≤ q.1))
    have hq_normal : q ∈ (inlet ++ (high ++ (ground ++ (rise ++ finish)))) := by
      simpa only [List.append_assoc] using hq
    rcases List.mem_append.mp hq_normal with hi | hrest
    · have ha := inlet_region q hi
      omega
    · rcases List.mem_append.mp hrest with hh' | hrest
      · have ha := high_region q hh'
        omega
      · rcases List.mem_append.mp hrest with hg | hrest
        · have ha := ground_region q hg
          omega
        · rcases List.mem_append.mp hrest with hr | hf
          · have ha := rise_region q hr
            omega
          · have ha := finish_region q hf
            omega

theorem odd_store_phase (b bp : Bool) :
    (polyFrom (0, if b then 3 else -1, 0) (storeCorners true b bp)).Nodup ∧
    ∀ q : Pt,
      q ∈ polyFrom (0, if b then 3 else -1, 0) (storeCorners true b bp) →
      q.1 ≤ 5 ∧ 0 ≤ q.2.2 ∧ q.2.2 ≤ 3 ∧
      (q.2.2 = 0 →
        (17 ≤ q.2.1 ∧ 2 ≤ q.1) ∨ (q.2.1 = 1 ∧ 3 ≤ q.1)) ∧
      (q.2.2 = 1 →
        ((q.2.1 = (if b then 3 else -1)) ∧ -1 ≤ q.1 ∧ q.1 ≤ 0) ∨
        17 ≤ q.2.1 ∨ (q.2.1 = 1 ∧ 3 ≤ q.1)) := by
  let y : Int := if b then 3 else -1
  let h : Int := if bp then 17 else 19
  have hyh : y < h := by
    dsimp [y, h]
    cases b <;> cases bp <;> omega
  have hh : 17 ≤ h ∧ h < 20 := by
    dsimp [h]
    cases bp <;> omega

  -- The four short/long legs of the inlet duct.
  let mouth : List Pt := axisSegment (0, y, 0) (0, y, 1)
  let west : List Pt := axisSegment (0, y, 1) (-1, y, 1)
  let up : List Pt := axisSegment (-1, y, 1) (-1, y, 2)
  let climb : List Pt := axisSegment (-1, y, 2) (-1, h, 2)
  let inlet : List Pt := mouth ++ west ++ up ++ climb

  -- Upper elbow, rightward bridge, drop and eastward high-ground turn.
  let upper_down : List Pt := axisSegment (-1, h, 2) (-1, h, 1)
  let upper_east : List Pt := axisSegment (-1, h, 1) (2, h, 1)
  let ground_down : List Pt := axisSegment (2, h, 1) (2, h, 0)
  let ground_east : List Pt := axisSegment (2, h, 0) (4, h, 0)
  let upper : List Pt :=
    upper_down ++ upper_east ++ ground_down ++ ground_east

  let rise : List Pt :=
    axisSegment (4, h, 0) (4, h, 3) ++
    axisSegment (4, h, 3) (4, 20, 3)
  let return_run : List Pt :=
    axisSegment (4, 20, 3) (5, 20, 3) ++
    axisSegment (5, 20, 3) (5, 1, 3)
  let finish : List Pt := axisSegment (5, 1, 3) (5, 1, 0)

  have source_eq :
      polyFrom (0, y, 0) (storeCorners true b bp) =
        inlet ++ upper ++ rise ++ return_run ++ finish := by
    simp [storeCorners, polyFrom, inlet, upper, mouth, west, up, climb,
      upper_down, upper_east, ground_down, ground_east,
      rise, return_run, finish, y, h, List.append_assoc]

  have inlet_region (q : Pt) (hq : q ∈ inlet) :
      -1 ≤ q.1 ∧ q.1 ≤ 0 ∧
      ((q.2.1 = y ∧ q.2.2 = 1) ∨
       (q.1 = -1 ∧ q.2.2 = 2 ∧ y ≤ q.2.1 ∧ q.2.1 ≤ h)) := by
    rcases q with ⟨x, t, z⟩
    change (x, t, z) ∈ mouth ++ west ++ up ++ climb at hq
    have hq_normal : (x, t, z) ∈ (mouth ++ (west ++ (up ++ climb))) := by
      simpa only [List.append_assoc] using hq
    rcases List.mem_append.mp hq_normal with hm | hrest
    · have he := guide_up_bounds 0 y 0 1 (by omega) (x, t, z) hm
      change 0 < z ∧ z ≤ 1 ∧ x = 0 ∧ t = y at he
      change -1 ≤ x ∧ x ≤ 0 ∧
        ((t = y ∧ z = 1) ∨ (x = -1 ∧ z = 2 ∧ y ≤ t ∧ t ≤ h))
      omega
    · rcases List.mem_append.mp hrest with hw | hrest
      · have he := unit_west_endpoint 0 y 1 (x, t, z) hw
        simp only [Prod.mk.injEq] at he
        change -1 ≤ x ∧ x ≤ 0 ∧
          ((t = y ∧ z = 1) ∨ (x = -1 ∧ z = 2 ∧ y ≤ t ∧ t ≤ h))
        omega
      · rcases List.mem_append.mp hrest with hu | hc
        · have he := guide_up_bounds (-1) y 1 2 (by omega) (x, t, z) hu
          change 1 < z ∧ z ≤ 2 ∧ x = -1 ∧ t = y at he
          change -1 ≤ x ∧ x ≤ 0 ∧
            ((t = y ∧ z = 1) ∨ (x = -1 ∧ z = 2 ∧ y ≤ t ∧ t ≤ h))
          omega
        · have he := guide_north_bounds (-1) 2 y h hyh (x, t, z) hc
          change y < t ∧ t ≤ h ∧ x = -1 ∧ z = 2 at he
          change -1 ≤ x ∧ x ≤ 0 ∧
            ((t = y ∧ z = 1) ∨ (x = -1 ∧ z = 2 ∧ y ≤ t ∧ t ≤ h))
          omega

  have upper_region (q : Pt) (hq : q ∈ upper) :
      q.2.1 = h ∧
      ((-1 ≤ q.1 ∧ q.1 ≤ 2 ∧ q.2.2 = 1) ∨
       (2 ≤ q.1 ∧ q.1 ≤ 4 ∧ q.2.2 = 0)) := by
    rcases q with ⟨x, t, z⟩
    change (x, t, z) ∈
      upper_down ++ upper_east ++ ground_down ++ ground_east at hq
    have hq_normal : (x, t, z) ∈ (upper_down ++ (upper_east ++ (ground_down ++ ground_east))) := by
      simpa only [List.append_assoc] using hq
    rcases List.mem_append.mp hq_normal with hd | hrest
    · have hb := unit_down_endpoint (-1) h 2 (x, t, z) hd
      simp only [Prod.mk.injEq] at hb
      change t = h ∧
        ((-1 ≤ x ∧ x ≤ 2 ∧ z = 1) ∨
         (2 ≤ x ∧ x ≤ 4 ∧ z = 0))
      omega
    · rcases List.mem_append.mp hrest with he | hrest
      · have hb := guide_east_bounds (-1) 2 h 1 (by omega) (x, t, z) he
        change -1 < x ∧ x ≤ 2 ∧ t = h ∧ z = 1 at hb
        change t = h ∧
          ((-1 ≤ x ∧ x ≤ 2 ∧ z = 1) ∨
           (2 ≤ x ∧ x ≤ 4 ∧ z = 0))
        omega
      · rcases List.mem_append.mp hrest with hg | ht
        · have hb := unit_down_endpoint 2 h 1 (x, t, z) hg
          simp only [Prod.mk.injEq] at hb
          change t = h ∧
            ((-1 ≤ x ∧ x ≤ 2 ∧ z = 1) ∨
             (2 ≤ x ∧ x ≤ 4 ∧ z = 0))
          omega
        · have hb := guide_east_bounds 2 4 h 0 (by omega) (x, t, z) ht
          change 2 < x ∧ x ≤ 4 ∧ t = h ∧ z = 0 at hb
          change t = h ∧
            ((-1 ≤ x ∧ x ≤ 2 ∧ z = 1) ∨
             (2 ≤ x ∧ x ≤ 4 ∧ z = 0))
          omega

  have rise_region (q : Pt) (hq : q ∈ rise) :
      q.1 = 4 ∧
      ((q.2.1 = h ∧ 1 ≤ q.2.2 ∧ q.2.2 ≤ 3) ∨
       (q.2.2 = 3 ∧ h < q.2.1 ∧ q.2.1 ≤ 20)) := by
    rcases q with ⟨x, t, z⟩
    change (x, t, z) ∈ axisSegment (4, h, 0) (4, h, 3) ++
      axisSegment (4, h, 3) (4, 20, 3) at hq
    rcases List.mem_append.mp hq with ha | hb
    · have he := guide_up_bounds 4 h 0 3 (by omega) (x, t, z) ha
      change 0 < z ∧ z ≤ 3 ∧ x = 4 ∧ t = h at he
      change x = 4 ∧ ((t = h ∧ 1 ≤ z ∧ z ≤ 3) ∨
        (z = 3 ∧ h < t ∧ t ≤ 20))
      omega
    · have he := guide_north_bounds 4 3 h 20 (by omega) (x, t, z) hb
      change h < t ∧ t ≤ 20 ∧ x = 4 ∧ z = 3 at he
      change x = 4 ∧ ((t = h ∧ 1 ≤ z ∧ z ≤ 3) ∨
        (z = 3 ∧ h < t ∧ t ≤ 20))
      omega

  have return_region (q : Pt) (hq : q ∈ return_run) :
      q.1 = 5 ∧ q.2.2 = 3 ∧ 1 ≤ q.2.1 ∧ q.2.1 ≤ 20 := by
    rcases q with ⟨x, t, z⟩
    change (x, t, z) ∈ axisSegment (4, 20, 3) (5, 20, 3) ++
      axisSegment (5, 20, 3) (5, 1, 3) at hq
    rcases List.mem_append.mp hq with ha | hb
    · have he := unit_east_endpoint 4 20 3 (x, t, z) ha
      simp only [Prod.mk.injEq] at he
      change x = 5 ∧ z = 3 ∧ 1 ≤ t ∧ t ≤ 20
      omega
    · have he := guide_south_bounds 5 3 1 20 (by omega) (x, t, z) hb
      change 1 ≤ t ∧ t < 20 ∧ x = 5 ∧ z = 3 at he
      change x = 5 ∧ z = 3 ∧ 1 ≤ t ∧ t ≤ 20
      omega

  have finish_region (q : Pt) (hq : q ∈ finish) :
      q.1 = 5 ∧ q.2.1 = 1 ∧ 0 ≤ q.2.2 ∧ q.2.2 ≤ 2 := by
    rcases q with ⟨x, t, z⟩
    have he := guide_down_bounds 5 1 0 3 (by omega) (x, t, z) hq
    change 0 ≤ z ∧ z < 3 ∧ x = 5 ∧ t = 1 at he
    change x = 5 ∧ t = 1 ∧ 0 ≤ z ∧ z ≤ 2
    omega

  -- Inlet is a monotone west elbow followed by a strict north ascent.
  have mouth_west_nodup : (mouth ++ west).Nodup := by
    apply nodup_append_fresh (axisSegment_nodup _ _) (axisSegment_nodup _ _)
    intro q hm hw
    rcases q with ⟨x, t, z⟩
    have ha := guide_up_bounds 0 y 0 1 (by omega) (x, t, z) hm
    have hb := unit_west_endpoint 0 y 1 (x, t, z) hw
    change 0 < z ∧ z ≤ 1 ∧ x = 0 ∧ t = y at ha
    simp only [Prod.mk.injEq] at hb
    omega

  have mouth_west_up_nodup : ((mouth ++ west) ++ up).Nodup := by
    apply nodup_append_fresh mouth_west_nodup (axisSegment_nodup _ _)
    intro q hprefix hu
    rcases q with ⟨x, t, z⟩
    have hc := guide_up_bounds (-1) y 1 2 (by omega) (x, t, z) hu
    change 1 < z ∧ z ≤ 2 ∧ x = -1 ∧ t = y at hc
    rcases List.mem_append.mp hprefix with hm | hw
    · have ha := guide_up_bounds 0 y 0 1 (by omega) (x, t, z) hm
      change 0 < z ∧ z ≤ 1 ∧ x = 0 ∧ t = y at ha
      omega
    · have ha := unit_west_endpoint 0 y 1 (x, t, z) hw
      simp only [Prod.mk.injEq] at ha
      omega

  have inlet_nodup : inlet.Nodup := by
    have hr : (((mouth ++ west) ++ up) ++ climb).Nodup := by
      apply nodup_append_fresh mouth_west_up_nodup (axisSegment_nodup _ _)
      intro q hprefix hc
      rcases q with ⟨x, t, z⟩
      have hn := guide_north_bounds (-1) 2 y h hyh (x, t, z) hc
      change y < t ∧ t ≤ h ∧ x = -1 ∧ z = 2 at hn
      rcases List.mem_append.mp hprefix with hprefix | hu
      · rcases List.mem_append.mp hprefix with hm | hw
        · have ha := guide_up_bounds 0 y 0 1 (by omega) (x, t, z) hm
          change 0 < z ∧ z ≤ 1 ∧ x = 0 ∧ t = y at ha
          omega
        · have ha := unit_west_endpoint 0 y 1 (x, t, z) hw
          simp only [Prod.mk.injEq] at ha
          omega
      · have ha := guide_up_bounds (-1) y 1 2 (by omega) (x, t, z) hu
        change 1 < z ∧ z ≤ 2 ∧ x = -1 ∧ t = y at ha
        omega
    change (mouth ++ west ++ up ++ climb).Nodup
    simpa only [List.append_assoc] using hr

  -- Upper duct changes from z=1 to z=0 before the high-ground east run.
  have upper_down_east_nodup : (upper_down ++ upper_east).Nodup := by
    apply nodup_append_fresh (axisSegment_nodup _ _) (axisSegment_nodup _ _)
    intro q hd he
    rcases q with ⟨x, t, z⟩
    have ha := unit_down_endpoint (-1) h 2 (x, t, z) hd
    have hb := guide_east_bounds (-1) 2 h 1 (by omega) (x, t, z) he
    simp only [Prod.mk.injEq] at ha
    change -1 < x ∧ x ≤ 2 ∧ t = h ∧ z = 1 at hb
    omega

  have upper_down_east_ground_nodup :
      ((upper_down ++ upper_east) ++ ground_down).Nodup := by
    apply nodup_append_fresh upper_down_east_nodup (axisSegment_nodup _ _)
    intro q hprefix hg
    rcases q with ⟨x, t, z⟩
    have hc := unit_down_endpoint 2 h 1 (x, t, z) hg
    simp only [Prod.mk.injEq] at hc
    rcases List.mem_append.mp hprefix with hd | he
    · have ha := unit_down_endpoint (-1) h 2 (x, t, z) hd
      simp only [Prod.mk.injEq] at ha
      omega
    · have ha := guide_east_bounds (-1) 2 h 1 (by omega) (x, t, z) he
      change -1 < x ∧ x ≤ 2 ∧ t = h ∧ z = 1 at ha
      omega

  have upper_nodup : upper.Nodup := by
    have hr :
        (((upper_down ++ upper_east) ++ ground_down) ++ ground_east).Nodup := by
      apply nodup_append_fresh upper_down_east_ground_nodup (axisSegment_nodup _ _)
      intro q hprefix he
      rcases q with ⟨x, t, z⟩
      have hc := guide_east_bounds 2 4 h 0 (by omega) (x, t, z) he
      change 2 < x ∧ x ≤ 4 ∧ t = h ∧ z = 0 at hc
      rcases List.mem_append.mp hprefix with hprefix | hg
      · rcases List.mem_append.mp hprefix with hd | he'
        · have ha := unit_down_endpoint (-1) h 2 (x, t, z) hd
          simp only [Prod.mk.injEq] at ha
          omega
        · have ha := guide_east_bounds (-1) 2 h 1 (by omega) (x, t, z) he'
          change -1 < x ∧ x ≤ 2 ∧ t = h ∧ z = 1 at ha
          omega
      · have ha := unit_down_endpoint 2 h 1 (x, t, z) hg
        simp only [Prod.mk.injEq] at ha
        omega
    change (upper_down ++ upper_east ++ ground_down ++ ground_east).Nodup
    simpa only [List.append_assoc] using hr

  have rise_nodup : rise.Nodup := by
    change (axisSegment (4, h, 0) (4, h, 3) ++
      axisSegment (4, h, 3) (4, 20, 3)).Nodup
    apply nodup_append_fresh (axisSegment_nodup _ _) (axisSegment_nodup _ _)
    intro q hu hn
    rcases q with ⟨x, t, z⟩
    have ha := guide_up_bounds 4 h 0 3 (by omega) (x, t, z) hu
    have hb := guide_north_bounds 4 3 h 20 (by omega) (x, t, z) hn
    change 0 < z ∧ z ≤ 3 ∧ x = 4 ∧ t = h at ha
    change h < t ∧ t ≤ 20 ∧ x = 4 ∧ z = 3 at hb
    omega

  have return_nodup : return_run.Nodup := by
    change (axisSegment (4, 20, 3) (5, 20, 3) ++
      axisSegment (5, 20, 3) (5, 1, 3)).Nodup
    apply nodup_append_fresh (axisSegment_nodup _ _) (axisSegment_nodup _ _)
    intro q he hs
    rcases q with ⟨x, t, z⟩
    have ha := unit_east_endpoint 4 20 3 (x, t, z) he
    have hb := guide_south_bounds 5 3 1 20 (by omega) (x, t, z) hs
    simp only [Prod.mk.injEq] at ha
    change 1 ≤ t ∧ t < 20 ∧ x = 5 ∧ z = 3 at hb
    omega

  have finish_nodup : finish.Nodup := axisSegment_nodup _ _

  -- The five coordinate ducts are mutually disjoint.
  have inlet_upper_nodup : (inlet ++ upper).Nodup := by
    apply nodup_append_fresh inlet_nodup upper_nodup
    intro q hi hu
    have ha := inlet_region q hi
    have hb := upper_region q hu
    omega

  have inlet_upper_rise_nodup : ((inlet ++ upper) ++ rise).Nodup := by
    apply nodup_append_fresh inlet_upper_nodup rise_nodup
    intro q hprefix hr
    have hc := rise_region q hr
    rcases List.mem_append.mp hprefix with hi | hu
    · have ha := inlet_region q hi
      omega
    · have ha := upper_region q hu
      omega

  have inlet_upper_rise_return_nodup :
      (((inlet ++ upper) ++ rise) ++ return_run).Nodup := by
    apply nodup_append_fresh inlet_upper_rise_nodup return_nodup
    intro q hprefix hr
    have hc := return_region q hr
    rcases List.mem_append.mp hprefix with hprefix | hs
    · rcases List.mem_append.mp hprefix with hi | hu
      · have ha := inlet_region q hi
        omega
      · have ha := upper_region q hu
        omega
    · have ha := rise_region q hs
      omega

  have all_nodup :
      ((((inlet ++ upper) ++ rise) ++ return_run) ++ finish).Nodup := by
    apply nodup_append_fresh inlet_upper_rise_return_nodup finish_nodup
    intro q hprefix hf
    have hc := finish_region q hf
    rcases List.mem_append.mp hprefix with hprefix | hr
    · rcases List.mem_append.mp hprefix with hprefix | hs
      · rcases List.mem_append.mp hprefix with hi | hu
        · have ha := inlet_region q hi
          omega
        · have ha := upper_region q hu
          omega
      · have ha := rise_region q hs
        omega
    · have ha := return_region q hr
      omega

  constructor
  · change (polyFrom (0, y, 0) (storeCorners true b bp)).Nodup
    rw [source_eq]
    simpa only [List.append_assoc] using all_nodup
  · intro q hq
    change q ∈ polyFrom (0, y, 0) (storeCorners true b bp) at hq
    rw [source_eq] at hq
    change q.1 ≤ 5 ∧ 0 ≤ q.2.2 ∧ q.2.2 ≤ 3 ∧
      (q.2.2 = 0 →
        (17 ≤ q.2.1 ∧ 2 ≤ q.1) ∨ (q.2.1 = 1 ∧ 3 ≤ q.1)) ∧
      (q.2.2 = 1 →
        ((q.2.1 = y) ∧ -1 ≤ q.1 ∧ q.1 ≤ 0) ∨
        17 ≤ q.2.1 ∨ (q.2.1 = 1 ∧ 3 ≤ q.1))
    have hq_normal : q ∈ (inlet ++ (upper ++ (rise ++ (return_run ++ finish)))) := by
      simpa only [List.append_assoc] using hq
    rcases List.mem_append.mp hq_normal with hi | hrest
    · have ha := inlet_region q hi
      omega
    · rcases List.mem_append.mp hrest with hu | hrest
      · have ha := upper_region q hu
        omega
      · rcases List.mem_append.mp hrest with hr | hrest
        · have ha := rise_region q hr
          omega
        · rcases List.mem_append.mp hrest with hs | hf
          · have ha := return_region q hs
            omega
          · have ha := finish_region q hf
            omega

/-- Simplicity of the store phase for either source parity. -/
theorem store_phase_nodup (odd b bp : Bool) :
    (polyFrom (0, if b then 3 else -1, 0)
      (storeCorners odd b bp)).Nodup := by
  cases odd
  · exact (even_store_phase b bp).1
  · exact (odd_store_phase b bp).1

theorem store_phase_region (odd b bp : Bool) (q : Pt)
    (hq : q ∈ polyFrom (0, if b then 3 else -1, 0)
      (storeCorners odd b bp)) :
    q.1 ≤ (if odd then 5 else 3) ∧ 0 ≤ q.2.2 ∧ q.2.2 ≤ 3 ∧
      (q.2.2 = 0 →
        (17 ≤ q.2.1 ∧ 2 ≤ q.1) ∨ (q.2.1 = 1 ∧ 3 ≤ q.1)) ∧
      (q.2.2 = 1 →
        ((q.2.1 = (if b then 3 else -1)) ∧ -1 ≤ q.1 ∧ q.1 ≤ 0) ∨
        17 ≤ q.2.1 ∨ (q.2.1 = 1 ∧ 3 ≤ q.1)) := by
  cases odd
  · exact (even_store_phase b bp).2 q hq
  · exact (odd_store_phase b bp).2 q hq

/-- The installed station coordinates are the interpolation of their corners.
This equality preserves the installed slots, including the odd elbow. -/
theorem slotPts_polyline (odd b bp : Bool) :
    slotPts 0 odd b bp = polyline (stationCorners odd b bp) := by
  cases odd <;> cases b <;> cases bp <;> rfl

/-- Points in a ground corridor stay below its coordinate ceilings. -/
theorem poly_from_ground_profile :
    ∀ (corners : List Pt) (start : Pt),
      (start.1 ≤ 2 ∧ start.2.1 ≤ 3 ∧ start.2.2 = 0) →
      (∀ c ∈ corners, c.1 ≤ 2 ∧ c.2.1 ≤ 3 ∧ c.2.2 = 0) →
      ∀ (q : Pt), q ∈ polyFrom start corners →
        q.1 ≤ 2 ∧ q.2.1 ≤ 3 ∧ q.2.2 = 0 := by
  intro corners
  induction corners with
  | nil =>
      intro start hs hc q hq
      simp only [polyFrom, List.not_mem_nil] at hq
  | cons next rest ih =>
      intro start hs hc q hq
      have hn : next.1 ≤ 2 ∧ next.2.1 ≤ 3 ∧ next.2.2 = 0 :=
        hc next (by simp)
      have ht : ∀ c ∈ rest, c.1 ≤ 2 ∧ c.2.1 ≤ 3 ∧ c.2.2 = 0 := by
        intro c hm
        exact hc c (by simp [hm])
      change q ∈ axisSegment start next ++ polyFrom next rest at hq
      rcases List.mem_append.mp hq with hseg | htail
      · have hbox := axisSegment_inBox start next q hseg
        have hxmax : max start.1 next.1 ≤ 2 := max_le hs.1 hn.1
        have hymax : max start.2.1 next.2.1 ≤ 3 :=
          max_le hs.2.1 hn.2.1
        have hzmin : min start.2.2 next.2.2 = 0 := by
          simp [hs.2.2, hn.2.2]
        have hzmax : max start.2.2 next.2.2 = 0 := by
          simp [hs.2.2, hn.2.2]
        simp only [Tile.Geometry.Segments.InBox, hzmin, hzmax] at hbox
        omega
      · exact ih next hn ht q htail

/-- The reader's upper rail and ground corridor have distinct heights. -/
theorem reader_phase_profile (b : Bool) (q : Pt)
    (hq : q ∈ polyline (readerCorners b)) :
    (q.2.2 = 1 ∧ q.2.1 = 1 ∧ q.1 ≤ 1) ∨
    (q.2.2 = 0 ∧ q.1 ≤ 2 ∧ q.2.1 ≤ 3) := by
  let y : Int := if b then 3 else -1
  let c : Int := if b then 2 else 0
  let ground : List Pt := (readerCorners b).drop 3
  change q ∈ ((-1, 1, 1) : Pt) ::
    (axisSegment (-1, 1, 1) (1, 1, 1) ++
      (axisSegment (1, 1, 1) (1, 1, 0) ++
        polyFrom (1, 1, 0) ground)) at hq
  rcases List.mem_cons.mp hq with hpoint | htail
  · subst q
    left
    exact ⟨rfl, rfl, by change (-1 : Int) ≤ 1; omega⟩
  · rcases List.mem_append.mp htail with heast | htail
    · have he := guide_east_bounds (-1) 1 1 1 (by omega) q heast
      rcases he with ⟨_, hx, hy, hz⟩
      exact Or.inl ⟨hz, hy, hx⟩
    · rcases List.mem_append.mp htail with hdown | hground
      · have hd := guide_down_bounds 1 1 0 1 (by omega) q hdown
        rcases hd with ⟨hzlo, hzhi, hx, hy⟩
        right
        exact ⟨by omega, by omega, by omega⟩
      · have hcorners :
            ∀ a ∈ ground, a.1 ≤ 2 ∧ a.2.1 ≤ 3 ∧ a.2.2 = 0 := by
          change ∀ a ∈ [((2 : Int), (1 : Int), (0 : Int)), (2, if b then 2 else 0, 0),
              (1, if b then 2 else 0, 0), (1, if b then 3 else -1, 0), (0, if b then 3 else -1, 0)],
            a.1 ≤ 2 ∧ a.2.1 ≤ 3 ∧ a.2.2 = 0
          cases b <;> decide
        have hstart :
            ((1, 1, 0) : Pt).1 ≤ 2 ∧
            ((1, 1, 0) : Pt).2.1 ≤ 3 ∧
            ((1, 1, 0) : Pt).2.2 = 0 := by
          change (1 : Int) ≤ 2 ∧ (1 : Int) ≤ 3 ∧ (0 : Int) = 0
          omega
        have hg := poly_from_ground_profile ground (1, 1, 0)
          hstart hcorners q hground
        exact Or.inr ⟨hg.2.2, hg.1, hg.2.1⟩

/-- A polyline through corners east of a bound stays east of it. -/
theorem poly_from_x_lower :
    ∀ (corners : List Pt) (start : Pt) (floor : Int),
      floor ≤ start.1 →
      (∀ c ∈ corners, floor ≤ c.1) →
      ∀ (q : Pt), q ∈ polyFrom start corners → floor ≤ q.1 := by
  intro corners
  induction corners with
  | nil =>
      intro start floor hs hc q hq
      simp only [polyFrom, List.not_mem_nil] at hq
  | cons next rest ih =>
      intro start floor hs hc q hq
      have hn : floor ≤ next.1 := hc next (by simp)
      have ht : ∀ c ∈ rest, floor ≤ c.1 := by
        intro c hm
        exact hc c (by simp [hm])
      change q ∈ axisSegment start next ++ polyFrom next rest at hq
      rcases List.mem_append.mp hq with hseg | htail
      · have hbox := axisSegment_inBox start next q hseg
        have hmin : floor ≤ min start.1 next.1 := le_min hs hn
        simp only [Tile.Geometry.Segments.InBox] at hbox
        omega
      · exact ih next floor hn ht q htail

/-- Every point of the guide after its entrance is east of its start. -/
theorem guide_phase_strict_x (start_x : Int) (hstart : start_x < 12)
    (q : Pt) (hq : q ∈ polyFrom (start_x, 1, 0) guideCorners) :
    start_x < q.1 := by
  let tail : List Pt := guideCorners.tail
  change q ∈ axisSegment (start_x, 1, 0) (12, 1, 0) ++
    polyFrom (12, 1, 0) tail at hq
  rcases List.mem_append.mp hq with hfirst | htail
  · exact (guide_east_bounds start_x 12 1 0 hstart q hfirst).1
  · have hcorners : ∀ a ∈ tail, 12 ≤ a.1 := by
      change ∀ a ∈ [((12 : Int), (6 : Int), (0 : Int)), (12, 6, 7), (31, 6, 7),
          (31, 9, 7), (31, 9, 6), (31, 7, 6),
          (26, 7, 6), (26, 7, 0), (26, 1, 0),
          (31, 1, 0)], (12 : Int) ≤ a.1
      decide
    have hx : 12 ≤ q.1 :=
      poly_from_x_lower tail (12, 1, 0) 12
        (by change (12 : Int) ≤ 12; omega) hcorners q htail
    omega

/-- Interpolation of the station is the concatenation of its source phases. -/
theorem station_phase_split (odd b bp : Bool) :
    polyline (stationCorners odd b bp) =
      polyline (readerCorners b) ++
        polyFrom (0, if b then 3 else -1, 0) (storeCorners odd b bp) ++
        polyFrom (if odd then 5 else 3, 1, 0) guideCorners := by
  cases odd <;> cases b <;> cases bp <;> rfl

/-- A station has no repeated cell by separation of its half-open runs. -/
theorem nodup_S (odd : Bool) (d : Bits) : ((cbpLevel odd).S d).Nodup := by
  rcases d with ⟨b, bp, k⟩
  let reader : List Pt := polyline (readerCorners b)
  let store : List Pt :=
    polyFrom (0, if b then 3 else -1, 0) (storeCorners odd b bp)
  let guide : List Pt :=
    polyFrom (if odd then 5 else 3, 1, 0) guideCorners
  have hread : reader.Nodup := reader_corners_nodup b
  have hstore : store.Nodup := store_phase_nodup odd b bp
  have hguide : guide.Nodup := guide_phase_nodup_station odd
  have hy_ne : (if b then (3 : Int) else -1) ≠ 1 :=
    reader_ground_levels b (if b then (3 : Int) else -1)
      (min_le_right _ _) (le_max_right _ _)
  have hend : (2 : Int) < (if odd then 5 else 3) := by
    cases odd <;> omega
  have hstart : (if odd then (5 : Int) else 3) < 12 := by
    cases odd <;> omega
  have reader_store_nodup : (reader ++ store).Nodup := by
    apply nodup_append_fresh hread hstore
    intro q hr hs
    have hp := reader_phase_profile b q hr
    have ht := store_phase_region odd b bp q hs
    rcases ht with ⟨_, _, _, hzground, hzupper⟩
    rcases hp with hupper | hground
    · rcases hupper with ⟨hz, hy, hx⟩
      have hcases := hzupper hz
      rcases hcases with hentry | hnorth | heast
      · have hyentry := hentry.1
        omega
      · omega
      · omega
    · rcases hground with ⟨hz, hx, hy⟩
      have hcases := hzground hz
      rcases hcases with hnorth | heast
      · omega
      · omega
  have station_nodup : ((reader ++ store) ++ guide).Nodup := by
    apply nodup_append_fresh reader_store_nodup hguide
    intro q hprefix hg
    have hxguide := guide_phase_strict_x
      (if odd then 5 else 3) hstart q hg
    rcases List.mem_append.mp hprefix with hr | hs
    · have hp := reader_phase_profile b q hr
      rcases hp with hupper | hground
      · have hx := hupper.2.2
        omega
      · have hx := hground.2.1
        omega
    · have hx := (store_phase_region odd b bp q hs).1
      omega
  change (slotPts 0 odd b bp).Nodup
  rw [slotPts_polyline, station_phase_split]
  simpa only [reader, store, guide, List.append_assoc] using station_nodup

end Tile.Construction.Passes.Cbp.Level.Boxes

namespace Tile.Construction.Passes.Cbp.Level

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Cbp.GridNodup

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

end Tile.Construction.Passes.Cbp.Level

namespace Tile.Construction.Passes.Cbp.Level.Boxes

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Cbp.GridNodup

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

end Tile.Construction.Passes.Cbp.Level.Boxes

namespace Tile.Construction.Passes.Cbp.Level

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Cbp.GridNodup

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

end Tile.Construction.Passes.Cbp.Level



end

-- source: Tile.Construction.Select.SlotGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Select.SlotGeometry

open Tile.Geometry Tile.Construction.Select.Select

open Tile.Construction.Passes.Cbp.Level (toPt slotPts)

open Tile.Construction.Passes.Cbp.Level.Boxes (stationCorners readerCorners storeCorners guideCorners slotPts_polyline nodup_S)

open Tile.Construction.Passes.Cbp.Elbow (elbowSlots storeMatch saKind elbowKind sbKind)

open Tile.Geometry.Segments (polyline pieceBoxes InReg covers_polyline PointOff)

/-- **The even station slots are the polyline through the even station corners.** -/
theorem even_points (b bp : Bool) :
    (BF.data.slots b bp).map (fun s => toPt s.1) = polyline (stationCorners false b bp) :=
  slotPts_polyline false b bp

theorem toPt_pos (x y z : ℤ) : toPt (pos x y z) = (x, y, z) := by
  simp [toPt, pos]

theorem toPt_inj {p q : Position 3} (h : toPt p = toPt q) : p = q := by
  simp only [toPt, Prod.mk.injEq] at h
  funext i
  fin_cases i
  · exact h.1
  · exact h.2.1
  · exact h.2.2

theorem mem_points {l : List Slot} {cs : List Segments.Pt}
    (hl : l.map (fun s => toPt s.1) = polyline cs) {x : Slot} (hx : x ∈ l) :
    toPt x.1 ∈ polyline cs := by
  rw [← hl]
  exact List.mem_map_of_mem hx

/-- The even station corners lie in `[-1, 31] × [-1, 19] × [0, 7]`. -/
theorem even_corners (b bp : Bool) :
    ∀ c ∈ stationCorners false b bp, InReg (-1) 31 (-1) 19 0 7 c := by
  cases b <;> cases bp <;> simp [stationCorners, readerCorners, storeCorners, guideCorners, InReg]

/-- **Every even slot lies in `[-1, 31] × [-1, 19] × [0, 7]`.** -/
theorem even_slot_box (b bp : Bool) (x : Slot) (hx : x ∈ BF.data.slots b bp) :
    -1 ≤ x.1 0 ∧ x.1 0 ≤ 31 ∧ -1 ≤ x.1 1 ∧ x.1 1 ≤ 19 ∧ 0 ≤ x.1 2 ∧ x.1 2 ≤ 7 :=
  SegmentCorners.polyline_inReg (even_corners b bp) _ (mem_points (even_points b bp) hx)

/-- Every segment box of an even station either is the launch corner `(-1, 1, 1)` alone or
lies at `x ≥ 0`. -/
theorem even_west_boxes (b bp : Bool) :
    ∀ bx ∈ pieceBoxes (stationCorners false b bp),
      bx = (((-1 : ℤ), (1 : ℤ), (1 : ℤ)), ((-1 : ℤ), (1 : ℤ), (1 : ℤ))) ∨
        0 ≤ min bx.1.1 bx.2.1 := by
  cases b <;> cases bp <;> decide +kernel

theorem even_off_boxes (b bp : Bool) :
    PointOff (31, 1, 1) (pieceBoxes (stationCorners false b bp)) ∧
      PointOff (31, 2, 0) (pieceBoxes (stationCorners false b bp)) := by
  cases b <;> cases bp <;> decide +kernel

/-- **The only even slot at `x = -1` is the launch slot `(-1, 1, 1)`.** -/
theorem even_west (b bp : Bool) (x : Slot) (hx : x ∈ BF.data.slots b bp) :
    x.1 0 ≠ -1 ∨ x.1 = pos (-1) 1 1 := by
  obtain ⟨bx, hbx, hin⟩ := covers_polyline _ _ (mem_points (even_points b bp) hx)
  rcases even_west_boxes b bp bx hbx with rfl | hmin
  · right
    apply toPt_inj
    rw [toPt_pos]
    unfold Segments.InBox at hin
    simp only [min_self, max_self, toPt] at hin
    simp only [toPt, Prod.mk.injEq]
    omega
  · left
    unfold Segments.InBox at hin
    have h1 := hin.1
    simp only [toPt] at h1
    omega

/-- **No even slot is at `(31, 1, 1)` or `(31, 2, 0)`.** -/
theorem even_off (b bp : Bool) (x : Slot) (hx : x ∈ BF.data.slots b bp) :
    x.1 ≠ pos 31 1 1 ∧ x.1 ≠ pos 31 2 0 := by
  have hm := mem_points (even_points b bp) hx
  obtain ⟨h1, h2⟩ := even_off_boxes b bp
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [h, toPt_pos] at hm
    exact Segments.notMem_of_covers (covers_polyline _) h1 hm
  · rw [h, toPt_pos] at hm
    exact Segments.notMem_of_covers (covers_polyline _) h2 hm

/-- **The even slot positions are distinct**
(`Tile.Construction.Passes.Cbp.Level.Boxes.nodup_S`). -/
theorem even_pos_nodup (b bp : Bool) : ((BF.data.slots b bp).map Prod.fst).Nodup := by
  have h : ((BF.data.slots b bp).map (fun s => toPt s.1)).Nodup := nodup_S false (b, bp, 0)
  have h' : (((BF.data.slots b bp).map Prod.fst).map toPt).Nodup := by
    rw [List.map_map]
    exact h
  exact h'.of_map toPt

end Tile.Construction.Select.SlotGeometry



end

-- source: Tile.Construction.Model.ServiceInstallLayout
section

set_option autoImplicit false

namespace Tile.Construction.Model.ServiceInstallLayout

open Tile.ATAM Tile.Geometry Tile.Blocks

open Tile.ATAM.R5Service (Macro Side Edge Cell)

open Tile.Construction.Model.Scale (Pt rot rot1)

open Tile.Construction.Chain.RetentionHome (Lz hz leg Leg.place Leg.landing vec place Site)

open Tile.Construction.Chain.RetentionCommit (dirOf face InCube at_ recv)

theorem destination_incoming (b : Macro) (s : Side) :
    destination (incoming b s) = b ∧ receivingSide (incoming b s) = s := by
  refine ⟨?_, opp_opp s⟩
  simp only [destination, incoming, Position.translate, sideStep_opp]
  abel

open Tile.Construction.Prefix.ReaderChainJoin (DeliveredInput)

end Tile.Construction.Model.ServiceInstallLayout



end

-- source: Tile.Construction.Model.ServiceModel
section

set_option autoImplicit false

namespace Tile.Construction.Model.ServiceModel

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.ATAM.R5Service

open Tile.Construction.Probe.CrossBlock

open Tile.Construction.Model.ServiceInstallLayout

open Tile.Construction.Model.Scale (Pt)

open Tile.Construction.Chain.RetentionHome (place)

variable {SL : Type} [DecidableEq SL] {TT : Type}

theorem centred_at (n : ℕ) (q : Position 3) (w : Pt) :
    centred n q (Tile.Construction.Chain.RetentionCommit.at_ n q w) = w := by
  obtain ⟨w1, w2, w3⟩ := w
  simp [centred, Tile.Construction.Chain.RetentionCommit.at_,
      Tile.Construction.Chain.RetentionHome.vec]

end Tile.Construction.Model.ServiceModel



end

-- source: Tile.Construction.Return.RetResidue
section

set_option autoImplicit false

set_option linter.unusedSectionVars false

namespace Tile.Construction.Return.RetResidue

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Choice (Entry)

open Tile.Construction.Return.RetNativeJ

open Tile.Construction.Return.Generated

open Tile.Construction.Return.WinnerReturnForced

open Tile.Construction.Model.Witness (R5CodeData)

open Tile.ATAM.R5Service (Macro Side Cell)

open Tile.Construction.Race (Race55Source.zp)

open Tile.Construction.Native.QT (rhoPow)

section Spelling

end Spelling

section Lane

open Tile.Construction.Family.FamNativeIntake (AffineFrame laneFrame)

open Tile.Construction.Model.ServiceInstallLayout (incoming opp destination_incoming gX gY rotSide)

open Tile.Construction.Chain.RetentionHome (Lz hz)

open Tile.Construction.Chain.RetentionCommit (at_)

open Tile.Construction.Prefix.ReaderRetFrame (retBase)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code
    hcode)

theorem rotSide_vertical (d : Side) : rotSide d ((0, 0, -14) : Tile.Construction.Model.Scale.Pt) =
    (0, 0, -14) := by
  fin_cases d <;> rfl

/-- The lane's linear part for side `s` is the tile rotation of frame `2`. -/
theorem lane_rotP (s : Side) :
    (rhoPow ((opp s : Fin 4) : ℕ)).rotatePosition = rotP 2 s := by
  funext p
  fin_cases s <;> funext i <;> fin_cases i <;>
    simp [rotP, rhoPow, Tile.Construction.Native.QT.comp, Tile.Construction.Native.QT.rho,
        QuarterTurn.rotatePosition, opp]

end Lane

section Readers

open Tile.Construction.Prefix.ReaderRetFrame (retBase)

variable {L : Type} [DecidableEq L] {U : System 3 L}

end Readers

end Tile.Construction.Return.RetResidue



end

-- source: Tile.Construction.Return.CdCoherence
section

open Tile.Construction.Return.RetNativeJ (rotP rotD retFrame claimPos)

set_option autoImplicit false

namespace Tile.Construction.Return.CdCoherence

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Return.CdNativeJ

open Tile.Construction.Passes.Out.BtermLiftJ (Pt P)

open Tile.Construction.Model.Witness (R5CodeData)

open Tile.Construction.Native.QT (rhoPow)

open Tile.ATAM.R5Service (Macro)

/-- Station origins of the SELECT row: `origin j = (-32 j, 0, 0)`. -/
theorem origin_eq (Dt : Tile.Construction.Select.Select.Data) :
    ∀ j : ℕ, Dt.driver.origin j = ![-(32 * (j : ℤ)), 0, 0]
  | 0 => by
    funext i; fin_cases i <;> rfl
  | j + 1 => by
    show Position.translate (Tile.Construction.Select.Select.pos (-32) 0 0) (Dt.driver.origin j) = _
    rw [origin_eq Dt j]
    funext i
    fin_cases i <;> simp [Position.translate, Tile.Construction.Select.Select.pos] <;> ring

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code
    hcode)

section Spelling

open Tile.Construction.Labels.CDprime

open Tile.Construction.Return.Generated (inventoryTileAt cprimeIn)

end Spelling

end Tile.Construction.Return.CdCoherence



end

-- source: Tile.Construction.Select.BondGraph
section

set_option autoImplicit false

namespace Tile.Construction.Select.BondGraph

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Select.Select (Row Label Kind Slot Sel pos xm xp ym yp zm zp)

open Tile.Construction.Native.SelectClassifier (installedData)

/-- The installed even leaf of every side has the station shapes of side `0`. -/
theorem installed_slots (i : Fin 4) :
    (installedData i false).slots = Tile.Construction.Select.Select.BF.data.slots :=
  Tile.Construction.Family.Select.evenData_slots i

/-- The positions are those of the station polyline, which repeats no cell
(`Tile.Construction.Select.SlotGeometry.even_pos_nodup`). -/
theorem shape_pos_nodup (i : Fin 4) (b bp : Bool) :
    (((installedData i false).slots b bp).map Prod.fst).Nodup := by
  rw [installed_slots i]
  exact Tile.Construction.Select.SlotGeometry.even_pos_nodup b bp

end Tile.Construction.Select.BondGraph



end

-- source: Tile.Construction.Select.ShapeFacts
section

set_option autoImplicit false

namespace Tile.Construction.Select.ShapeFacts

open Tile.ATAM Tile.Geometry

open Tile.Construction.Select.Select (Row Label Kind Slot Sel Data PTile pos xm xp ym yp zm zp)

open Tile.Construction.Select.Fibres (canon)

open Tile.Construction.Select.BondGraph (shapeLen dirs)

theorem mem_shapes (b bp : Bool) : (b, bp) ∈ shapes := by
  cases b <;> cases bp <;> decide

/-- The position ranges of the even shapes, read off the station corners
(`Tile.Construction.Select.SlotGeometry`). -/
theorem posAll_eq (i : Fin 4) : posAll (Tile.Construction.Family.Select.evenData i) = true := by
  unfold posAll
  rw [Tile.Construction.Family.Select.evenData_slots i]
  simp only [List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, and_assoc]
  intro bb _ z hz
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := Tile.Construction.Select.SlotGeometry.even_slot_box bb.1 bb.2 z
      hz
  obtain ⟨h8, h9⟩ := Tile.Construction.Select.SlotGeometry.even_off bb.1 bb.2 z hz
  exact ⟨h1, h2, h3, h4, h5, h6, Tile.Construction.Select.SlotGeometry.even_west bb.1 bb.2 z hz, h8,
      h9⟩

end Tile.Construction.Select.ShapeFacts



end

-- source: Tile.Construction.Select.RowGeom
section

set_option autoImplicit false

namespace Tile.Construction.Select.RowGeom

open Tile.ATAM Tile.Geometry

open Tile.Construction.Select.Select (pos Slot)

open Tile.Construction.Select.Sites (rotQ rotQn Bounded)

open Tile.Construction.Native.QT (rhoPow)

/-- The range facts of `posAll_eq`, as a Prop. -/
theorem slotPos_range (i : Fin 4) (p : Position 3) (hp : SlotPos i p) :
    (-1 ≤ p 0 ∧ p 0 ≤ 31 ∧ -1 ≤ p 1 ∧ p 1 ≤ 19 ∧ 0 ≤ p 2 ∧ p 2 ≤ 7) ∧
      (p 0 ≠ -1 ∨ p = pos (-1) 1 1) ∧ p ≠ pos 31 1 1 ∧ p ≠ pos 31 2 0 := by
  obtain ⟨b, bp, y, hy, rfl⟩ := hp
  have h := Tile.Construction.Select.ShapeFacts.posAll_eq i
  unfold Tile.Construction.Select.ShapeFacts.posAll at h
  rw [List.all_eq_true] at h
  have h1 := h (b, bp) (Tile.Construction.Select.ShapeFacts.mem_shapes b bp)
  rw [List.all_eq_true] at h1
  have h2 := h1 y hy
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h2
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩, a9⟩ := h2
  exact ⟨⟨a1, a2, a3, a4, a5, a6⟩, a7, a8, a9⟩

end Tile.Construction.Select.RowGeom



end

-- source: Tile.Construction.Select.WordTrace
section

set_option autoImplicit false

namespace Tile.Construction.Select.WordTrace

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Select.Select (Row Data encF selAlphabetF SelCode lookupCode Ph phStep phBad ph0 PhRun BFSelectTable rowF render_eq_rowF render_phRun rowF_sel Framed)

open Tile.Construction.Seed.MacroSeedLane (sideIdx)

/-- A prefix of a concatenation is a prefix of the first part, or extends it. -/
theorem prefix_append_cases {l l₁ l₂ : List Bool} (h : l <+: l₁ ++ l₂) :
    (∃ k, k ≤ l₁.length ∧ l = l₁.take k) ∨ ∃ l', l = l₁ ++ l' ∧ l' <+: l₂ := by
  by_cases hle : l.length ≤ l₁.length
  · left
    refine ⟨l.length, hle, ?_⟩
    have h1 : l <+: l₁ := List.prefix_of_prefix_length_le h (List.prefix_append l₁ l₂) hle
    exact List.prefix_iff_eq_take.mp h1
  · right
    have h1 : l₁ <+: l :=
      List.prefix_of_prefix_length_le (List.prefix_append l₁ l₂) h (by omega)
    obtain ⟨l', rfl⟩ := h1
    refine ⟨l', rfl, ?_⟩
    obtain ⟨r, hr⟩ := h
    rw [List.append_assoc] at hr
    exact ⟨r, List.append_cancel_left hr⟩

variable {T : BFSelectTable}

section Native

variable (code : CanonicalTargetCode 2) (hcode : code.Valid) (d : Fin 4)
  (EvenBlock : Position 3 → Prop) (wd : Position 3 → List Bool)

/-- The even table of side `d`. -/
theorem tab_data (i : Fin 4) :
    (Tile.Construction.Labels.SelExhaustion.tab i).base.data =
        Tile.Construction.Family.Select.evenData i := by
  fin_cases i <;> rfl

end Native

end Tile.Construction.Select.WordTrace



end

-- source: Tile.Construction.Select.PrefixEffect
section

set_option autoImplicit false

namespace Tile.Construction.Select.PrefixEffect

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Encoding.SelectionAutomaton (Act)

theorem EffectPath.output {D : Data} {edge : Nat → Bool → Bool → Nat → Bool}
    {s t : Nat} {input out events : List Bool} (h : EffectPath D edge s input out events t) :
    OutputPath D s input out t := by
  induction h with
  | nil s => exact .nil s
  | cons s b bs out events t r hr hs hb hk h ih => exact .cons s b bs out t r hr hs hb hk ih

theorem effectPath_of_outputPath {D : Data} (edge : Nat → Bool → Bool → Nat → Bool)
    {s t : Nat} {input out : List Bool} (h : OutputPath D s input out t) :
    ∃ events, EffectPath D edge s input out events t := by
  induction h with
  | nil s => exact ⟨[],.nil s⟩
  | cons s b bs out t r hr hs hb hk h ih =>
    obtain ⟨events,he⟩ := ih
    exact ⟨edge s b r.bp r.t :: events,.cons s b bs out events t r hr hs hb hk he⟩

theorem EffectPath.append {D : Data} {edge : Nat → Bool → Bool → Nat → Bool}
    {s u t : Nat} {i₁ i₂ o₁ o₂ e₁ e₂ : List Bool}
    (h₁ : EffectPath D edge s i₁ o₁ e₁ u) (h₂ : EffectPath D edge u i₂ o₂ e₂ t) :
    EffectPath D edge s (i₁ ++ i₂) (o₁ ++ o₂) (e₁ ++ e₂) t := by
  induction h₁ with
  | nil => exact h₂
  | cons s b bs out events u r hr hs hb hk h ih =>
    exact .cons s b (bs ++ i₂) (out ++ o₂) (events ++ e₂) t r hr hs hb hk (ih h₂)

theorem EffectPath.lengths {D : Data} {edge : Nat → Bool → Bool → Nat → Bool}
    {s t : Nat} {input out events : List Bool} (h : EffectPath D edge s input out events t) :
    out.length = input.length ∧ events.length = input.length := by
  induction h with
  | nil => exact ⟨rfl,rfl⟩
  | cons _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    exact ⟨congrArg Nat.succ ih.1,congrArg Nat.succ ih.2⟩

end Tile.Construction.Select.PrefixEffect



end

-- source: Tile.Construction.Take.PrimeRecognition
section

set_option autoImplicit false

namespace Tile.Construction.Take.PrimeRecognition

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Select.Select

open Tile.Construction.Native.CommonSelectSourceDecoder

open Tile.Construction.Native.SelectClassifier

open Tile.Construction.Select.PrefixEffect

/-- A true edge annotation exposes the actual two entries of the shared
source-name array together with both bit fields. -/
theorem namedTake_names (s t : Nat) (b bp : Bool) (h : namedTakeB s b bp t = true) :
    ∃ a z : StateName, Tile.Construction.Family.SelectSpelling.stationStateNames[s]? = some a ∧
      Tile.Construction.Family.SelectSpelling.stationStateNames[t]? = some z ∧
      b = false ∧ bp = true ∧ Tile.Construction.Take.Prime.SemTake a z := by
  cases hs : Tile.Construction.Family.SelectSpelling.stationStateNames[s]? with
  | none => simp [namedTakeB,hs] at h
  | some a =>
    cases ht : Tile.Construction.Family.SelectSpelling.stationStateNames[t]? with
    | none => simp [namedTakeB,hs,ht] at h
    | some z => exact ⟨a,z,rfl,rfl,(namedTakeB_spec s t b bp a z hs ht).mp h⟩

/-- The semantic TAKE guard is a live, still untaken y/f flag and the
TAKE action. The installed written bit does not define this guard. -/
theorem semanticTake_spec (g : Bool × Bool × Bool × Bool)
    (s : Tile.Construction.Passes.Out.CarriedWord.Sym)
    (a : Tile.Construction.Encoding.SelectionAutomaton.Act) :
    semanticTake g s a = true ↔ g.2.1 = true ∧ g.2.2.2 = false ∧ a = .take ∧
      ∃ m em t, s = .flag m em t ∧ (m = .y ∨ m = .f) := by
  cases s with
  | flag m em t => cases m <;> cases a <;> simp [semanticTake,isTake,and_assoc]
  | _ => cases a <;> simp [semanticTake,isTake]

/-- Split an actual history by input while preserving both output vectors
and the same actual intermediate table state. -/
theorem effectPath_split {D : Data} {edge : Nat → Bool → Bool → Nat → Bool} :
    ∀ (i₁ i₂ : List Bool) (s t : Nat) (out events : List Bool),
      EffectPath D edge s (i₁ ++ i₂) out events t →
      ∃ u o₁ o₂ e₁ e₂, out = o₁ ++ o₂ ∧ events = e₁ ++ e₂ ∧
        EffectPath D edge s i₁ o₁ e₁ u ∧ EffectPath D edge u i₂ o₂ e₂ t := by
  intro i₁
  induction i₁ with
  | nil =>
    intro i₂ s t out events h
    exact ⟨s,[],out,[],events,rfl,rfl,.nil s,h⟩
  | cons b bs ih =>
    intro i₂ s t out events h
    cases h with
    | cons _ _ _ out events _ r hr hs hb hk hrest =>
      obtain ⟨u,o₁,o₂,e₁,e₂,ho,he,h₁,h₂⟩ := ih i₂ r.t t out events hrest
      exact ⟨u,r.bp :: o₁,o₂,edge s b r.bp r.t :: e₁,e₂,
        congrArg (List.cons r.bp) ho,congrArg (List.cons (edge s b r.bp r.t)) he,
        .cons s b bs o₁ e₁ u r hr hs hb hk h₁,h₂⟩

/-- The representative-state check lifts back to the actual semantic state,
retaining its ordinal and its successor signature. -/
theorem step_of_canon (q : Tile.Construction.Passes.Out.CarriedWord.SState)
    (s : Tile.Construction.Passes.Out.CarriedWord.Sym)
    (a : Tile.Construction.Encoding.SelectionAutomaton.Act)
        (s' : Tile.Construction.Passes.Out.CarriedWord.Sym)
    (q' : Tile.Construction.Passes.Out.CarriedWord.SState)
    (h : Tile.Construction.Passes.Out.CarriedWord.selectStep (fun _ => a) (canon (sig q)) s =
        some (s',q')) :
    ∃ r, Tile.Construction.Passes.Out.CarriedWord.selectStep (fun _ => a) q s = some (s',r) ∧
        sig r = sig q' := by
  have hh := sig_step (fun _ => a) q s
  rw [h] at hh
  simp only [Option.map_some] at hh
  obtain ⟨⟨z,r⟩,hr,he⟩ := Option.map_eq_some_iff.mp hh
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl,hsig⟩ := he
  exact ⟨r,hr,hsig⟩

/-- SELECT changes marks inside a symbol and preserves its physical width.
The counter-pair constructor keeps its actual twelve-bit encoding. -/
theorem step_encoding_length (q : Tile.Construction.Passes.Out.CarriedWord.SState)
    (s s' : Tile.Construction.Passes.Out.CarriedWord.Sym)
    (a : Tile.Construction.Encoding.SelectionAutomaton.Act)
        (q' : Tile.Construction.Passes.Out.CarriedWord.SState)
    (h : Tile.Construction.Passes.Out.CarriedWord.selectStep (fun _ => a) q s = some (s',q')) :
    (encF s').length = (encF s).length := by
  cases s with
  | flag m em tb =>
    by_cases hl : q.live = true
    · simp only [Tile.Construction.Passes.Out.CarriedWord.selectStep,hl,↓reduceIte] at h
      obtain ⟨r,_,he⟩ := Option.map_eq_some_iff.mp h
      have hs := congrArg Prod.fst he
      dsimp only at hs
      rw [← hs]
      rfl
    · have hf : q.live = false := Bool.eq_false_iff.mpr hl
      simp only [Tile.Construction.Passes.Out.CarriedWord.selectStep,hf,Bool.false_eq_true,
          ↓reduceIte,
        Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨rfl,_⟩ := h
      rfl
  | _ =>
    simp only [Tile.Construction.Passes.Out.CarriedWord.selectStep,Option.some.injEq,Prod.mk.injEq]
        at h
    obtain ⟨rfl,_⟩ := h
    rfl

/-- An arbitrary actual body/E prefix determines a legal sequence of
semantic symbol steps and a final cut, retaining both complete histories. -/
theorem body_prefix_effect (D : Data) (ct : SelCode) (start : Nat)
    (hFact : PrefixEffectFact D ct start) :
    ∀ (body : List Tile.Construction.Passes.Out.CarriedWord.Sym) (p : Ph)
        (q : Tile.Construction.Passes.Out.CarriedWord.SState) (c : Nat),
      (∀ s ∈ body, s ∈ selAlphabetF) → PhRun p body →
      body.foldl phStep p = phFin → lookupCode ct (p,sig q) = some c →
      ∀ (input out events : List Bool) (t : Nat),
        input <+: (body ++ [Tile.Construction.Passes.Out.CarriedWord.Sym.E]).flatMap encF →
        EffectPath D namedTakeB c input out events t →
        SemanticPrefix q (body ++ [Tile.Construction.Passes.Out.CarriedWord.Sym.E]) input out
            events := by
  intro body
  induction body with
  | nil =>
    intro p q c _ _ hfin hc input out events t hpre hpath
    have hp : p = phFin := hfin
    subst p
    have hpre' : input <+: encF Tile.Construction.Passes.Out.CarriedWord.Sym.E := by simpa only [List.nil_append,
      List.flatMap_cons,List.flatMap_nil,List.append_nil] using hpre
    have hi := List.prefix_iff_eq_take.mp hpre'
    have hk := hpre'.length_le
    have hpath' :
        EffectPath D namedTakeB c ((encF Tile.Construction.Passes.Out.CarriedWord.Sym.E).take
        input.length)
        out events t := by rw [← hi]; exact hpath
    obtain ⟨ho,he⟩ := hFact.terminal_reverse ((phFin,sig q),c)
      (mem_of_lookupCode hc) rfl input.length hk t out events hpath'
    rw [hi,ho,he]
    exact .terminal q input.length hk
  | cons s body ih =>
    intro p q c halpha hph hfin hc input out events t hpre hpath
    have hs : s ∈ selAlphabetF := halpha s List.mem_cons_self
    have hpre' : input <+: encF s ++
        (body ++ [Tile.Construction.Passes.Out.CarriedWord.Sym.E]).flatMap encF := by
      simpa only [List.cons_append,List.flatMap_cons] using hpre
    rcases Tile.Construction.Select.WordTrace.prefix_append_cases hpre' with
        ⟨k,hk,hi⟩ | ⟨rest,hi,hrest⟩
    · subst input
      obtain ⟨a,s',q',hstep,ho,he,_⟩ := hFact.reverse ((p,sig q),c)
        (mem_of_lookupCode hc) s hs hph.1 k hk t out events hpath
      obtain ⟨qnext,hactual,_⟩ := step_of_canon q s a s' q' hstep
      rw [ho,he]
      exact .cut q s (body ++ [Tile.Construction.Passes.Out.CarriedWord.Sym.E]) a s' qnext k hk
          hactual
    · subst input
      obtain ⟨u,o₁,o₂,e₁,e₂,ho,he,h₁,h₂⟩ :=
        effectPath_split (encF s) rest c t out events hpath
      have h₁' : EffectPath D namedTakeB c ((encF s).take (encF s).length) o₁ e₁ u := by
        simpa only [List.take_length] using h₁
      obtain ⟨a,s',q',hstep,ho₁,he₁,hcode⟩ := hFact.reverse ((p,sig q),c)
        (mem_of_lookupCode hc) s hs hph.1 (encF s).length le_rfl u o₁ e₁ h₁'
      obtain ⟨qnext,hactual,hsig⟩ := step_of_canon q s a s' q' hstep
      have hnext : lookupCode ct (phStep p s,sig qnext) = some u := by
        rw [hsig]
        exact hcode rfl
      have hout : o₁ = encF s' := by
        simpa only [← step_encoding_length q s s' a qnext hactual,List.take_length] using ho₁
      have htail := ih (phStep p s) qnext u
        (fun z hz => halpha z (List.mem_cons_of_mem s hz)) hph.2 hfin hnext
        rest o₂ e₂ t hrest h₂
      rw [ho,he,hout,he₁]
      exact .next q s (body ++ [Tile.Construction.Passes.Out.CarriedWord.Sym.E]) a s' qnext rest o₂
          e₂ hactual htail

/-- Header authenticity and the local body correspondence apply to every
actual H.sel history; no chosen pass schedule or completion is required. -/
theorem hsel_prefix_effect (D : Data) (ct : SelCode) (start : Nat)
    (hFact : PrefixEffectFact D ct start) (body : List Tile.Construction.Passes.Out.CarriedWord.Sym)
    (halpha : ∀ s ∈ body, s ∈ selAlphabetF) (hph : PhRun ph0 body)
    (hfin : body.foldl phStep ph0 = phFin) (input out events : List Bool) (t : Nat)
    (hpre : input <+: true :: (body ++ [Tile.Construction.Passes.Out.CarriedWord.Sym.E]).flatMap
        encF)
    (hpath : EffectPath D namedTakeB start input out events t) :
    HselSemanticPrefix body input out events := by
  cases input with
  | nil => cases hpath; exact .empty
  | cons b input =>
    obtain ⟨suffix,hfull⟩ := hpre
    have hb : b = true := (List.cons.inj hfull).1
    have hinput : input <+: (body ++ [Tile.Construction.Passes.Out.CarriedWord.Sym.E]).flatMap
        encF :=
      ⟨suffix,(List.cons.inj hfull).2⟩
    subst b
    cases hpath with
    | cons _ _ _ out events _ r hr hs hb hk hrest =>
      have hhead : EffectPath D namedTakeB start [true] [r.bp]
          [namedTakeB start true r.bp r.t] r.t :=
        .cons start true [] [] [] r.t r hr hs hb hk (.nil r.t)
      obtain ⟨ho,he,hcode⟩ := hFact.header_reverse r.t [r.bp]
        [namedTakeB start true r.bp r.t] hhead
      have hw : r.bp = true := (List.cons.inj ho).1
      have hev : namedTakeB start true r.bp r.t = false := (List.cons.inj he).1
      have hbody := body_prefix_effect D ct start hFact body ph0 Data.q0 r.t
        halpha hph hfin hcode input out events t hinput hrest
      rw [hev,hw]
      exact .header input out events hbody

theorem encF_length_ne_five (s : Tile.Construction.Passes.Out.CarriedWord.Sym) : (encF s).length ≠
    5 := by
  cases s <;> simp [encF,enc]

/-- This uses the semantic guard, independently of installed source names. -/
theorem expectedEvents_last_true (g : Bool × Bool × Bool × Bool)
    (s : Tile.Construction.Passes.Out.CarriedWord.Sym)
    (a : Tile.Construction.Encoding.SelectionAutomaton.Act) (k : Nat) :
    (expectedEvents g s a k).getLast? = some true ↔ k = 5 ∧ semanticTake g s a = true := by
  by_cases hk : k = 0
  · subst k
    simp [expectedEvents]
  · simp only [expectedEvents,List.getLast?_map,List.getLast?_range,hk,if_false,
      Option.map_some,Option.some.injEq,Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · rintro ⟨h,ht⟩
      exact ⟨by omega,ht⟩
    · rintro ⟨h,ht⟩
      exact ⟨by omega,ht⟩

theorem SemanticTakePrefix.last {q : Tile.Construction.Passes.Out.CarriedWord.SState}
    {word : List Tile.Construction.Passes.Out.CarriedWord.Sym}
    {input out events : List Bool} (h : SemanticTakePrefix q word input out events) :
    events.getLast? = some true := by
  induction h with
  | here q s rest a s' q' hk step ht =>
    exact (expectedEvents_last_true _ _ _ 5).mpr ⟨rfl,ht⟩
  | next q s rest a s' q' input out events step tail ih =>
    simp only [List.getLast?_append,ih,Option.some_or]

/-- A true last event localizes the legal semantic derivation to one fifth
flag-bit cut. A full six/twelve-bit symbol or E cannot be that last cut. -/
theorem semantic_take_of_last {q : Tile.Construction.Passes.Out.CarriedWord.SState}
    {word : List Tile.Construction.Passes.Out.CarriedWord.Sym}
    {input out events : List Bool} (h : SemanticPrefix q word input out events) :
    events.getLast? = some true → SemanticTakePrefix q word input out events := by
  induction h with
  | cut q s rest a s' q' k hk step =>
    intro hl
    obtain ⟨rfl,ht⟩ := (expectedEvents_last_true _ _ _ k).mp hl
    exact .here q s rest a s' q' hk step ht
  | next q s rest a s' q' input out events step tail ih =>
    intro hl
    cases he : events.getLast? with
    | none =>
      have hnil : events = [] := List.getLast?_eq_none_iff.mp he
      subst events
      simp only [List.append_nil] at hl
      exact False.elim (encF_length_ne_five s ((expectedEvents_last_true _ _ _ _).mp hl).1)
    | some b =>
      have hb : b = true := by
          simpa only [List.getLast?_append,he,Option.some_or,Option.some.injEq] using hl
      subst b
      exact .next q s rest a s' q' input out events step (ih he)
  | terminal q k hk =>
    intro hl
    by_cases hz : k = 0 <;> simp only [List.getLast?_replicate,hz,if_true,if_false]
                                at hl <;> cases hl

theorem last_false_cons_iff (events : List Bool) :
    (false :: events).getLast? = some true ↔ events.getLast? = some true := by
  cases he : events.getLast? with
  | none =>
    simp only [List.getLast?_cons,he,Option.getD_none,Option.some.injEq,Bool.false_eq_true,
        iff_false]
    constructor <;> intro h <;> cases h
  | some b => cases b <;> simp only [List.getLast?_cons,he,Option.getD_some,Option.some.injEq]

theorem HselTakePrefix.last {body : List Tile.Construction.Passes.Out.CarriedWord.Sym}
    {input out events : List Bool}
    (h : HselTakePrefix body input out events) : events.getLast? = some true := by
  cases h with
  | header input out events tail => exact (last_false_cons_iff events).mpr tail.last

theorem hsel_take_of_last {body : List Tile.Construction.Passes.Out.CarriedWord.Sym}
    {input out events : List Bool}
    (h : HselSemanticPrefix body input out events) (hl : events.getLast? = some true) :
    HselTakePrefix body input out events := by
  cases h with
  | empty => cases hl
  | header input out events tail =>
    exact .header input out events (semantic_take_of_last tail ((last_false_cons_iff events).mp hl))

/-- Canonical source semantics for any actual prefix, at the source index
of the physical side. The installed tables supply the entire Fact premise. -/
theorem encodes_prefix_effect (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (d : Fin 4) (W : Nat) (v : List Bool) (p : Nat) (s : Fin 4)
    (hEnc : Tile.Construction.Select.Payload.Encodes code hcode W v p s)
    (input out events : List Bool) (t : Nat) (hpre : input <+: v)
    (hpath : EffectPath (Tile.Construction.Family.Select.evenData
        (Tile.Construction.Seed.MacroSeedLane.sideIdx d)) namedTakeB
      3 input out events t) :
    ∃ dig cb probe,
      Framed (Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig cb probe) ∧
      (∀ x ∈ cb, x.length = W) ∧ v = Tile.Construction.Select.Payload.rowWord code hcode dig cb
          probe p s ∧
      HselSemanticPrefix
        (rowF (Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig cb probe)
            (Tile.Construction.Passes.Out.CarriedWord.selInMarks (p,s)))
        input out events := by
  obtain ⟨_,dig,cb,probe,hfr,hw,hv⟩ := hEnc
  let c := Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig cb probe
  have hv' : v = true :: (rowF c (Tile.Construction.Passes.Out.CarriedWord.selInMarks (p,s)) ++
      [Tile.Construction.Passes.Out.CarriedWord.Sym.E]).flatMap encF := by
    rw [hv,Tile.Construction.Select.Payload.rowWord,render_eq_rowF]
    rfl
  obtain ⟨hph,hfin⟩ := render_phRun c hfr (Tile.Construction.Passes.Out.CarriedWord.selInMarks
      (p,s)) rfl
  refine ⟨dig,cb,probe,hfr,hw,hv,?_⟩
  apply hsel_prefix_effect (Tile.Construction.Family.Select.evenData
      (Tile.Construction.Seed.MacroSeedLane.sideIdx d))
    (evenCode (Tile.Construction.Seed.MacroSeedLane.sideIdx d)) 3 (prefixEffectFact_even _)
    (rowF c (Tile.Construction.Passes.Out.CarriedWord.selInMarks (p,s))) (rowF_sel c (p,s)) hph hfin
        input out events t
  · rw [← hv']
    exact hpre
  · exact hpath

theorem CanonicalTakePrefix.last {code : CanonicalTargetCode 2} {hcode : code.Valid}
    {W : Nat} {v : List Bool} {p : Nat} {s : Fin 4} {input out events : List Bool}
    (h : CanonicalTakePrefix code hcode W v p s input out events) : events.getLast? =
        some true := by
  obtain ⟨dig,cb,probe,_,_,_,ht⟩ := h
  exact ht.last

/-- The current actual row is appended to its actual prefix before semantic
extraction. Both bit fields, endpoint and complete histories are preserved. -/
theorem canonical_current_iff_named (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (d : Fin 4) (W : Nat) (v : List Bool) (p : Nat) (s : Fin 4)
    (hEnc : Tile.Construction.Select.Payload.Encodes code hcode W v p s) (st : Nat) (r : Row)
    (hr : r ∈ (Tile.Construction.Family.Select.evenData
        (Tile.Construction.Seed.MacroSeedLane.sideIdx d)).rows)
    (hbit : v[st]? = some r.b)
    (hk : 4 ≤ (Tile.Construction.Family.Select.evenData
        (Tile.Construction.Seed.MacroSeedLane.sideIdx d)).keyOf r.s)
    (out events : List Bool)
    (hpath : EffectPath (Tile.Construction.Family.Select.evenData
        (Tile.Construction.Seed.MacroSeedLane.sideIdx d)) namedTakeB
      3 (v.take st) out events r.s) :
    CanonicalTakePrefix code hcode W v p s (v.take st ++ [r.b]) (out ++ [r.bp])
      (events ++ [namedTakeB r.s r.b r.bp r.t]) ↔ namedTakeB r.s r.b r.bp r.t = true := by
  constructor
  · intro ht
    have hl := ht.last
    simpa only [List.getLast?_append,List.getLast?_singleton,Option.some_or,Option.some.injEq] using
        hl
  · intro hn
    have hrow : EffectPath (Tile.Construction.Family.Select.evenData
        (Tile.Construction.Seed.MacroSeedLane.sideIdx d)) namedTakeB
        r.s [r.b] [r.bp] [namedTakeB r.s r.b r.bp r.t] r.t :=
      .cons r.s r.b [] [] [] r.t r hr rfl rfl hk (.nil r.t)
    have hfull := hpath.append hrow
    have ht : v.take st ++ [r.b] = v.take (st+1) := by
      rw [List.take_add_one,hbit,Option.toList_some]
    have hpre : v.take st ++ [r.b] <+: v := by
      rw [ht]
      exact ⟨v.drop (st+1),List.take_append_drop _ _⟩
    obtain ⟨dig,cb,probe,hfr,hw,hv,hsem⟩ := encodes_prefix_effect code hcode d W v p s hEnc
      _ _ _ r.t hpre hfull
    refine ⟨dig,cb,probe,hfr,hw,hv,hsel_take_of_last hsem ?_⟩
    simp only [List.getLast?_append,List.getLast?_singleton,Option.some_or,hn]

end Tile.Construction.Take.PrimeRecognition



end

-- source: Tile.Construction.Prefix.Source
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Source

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History

open Tile.Construction.Prefix.DecoderWitness

universe u

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

namespace SelectStationRole

end SelectStationRole

namespace SelectReturnRole

end SelectReturnRole

/-- The arbitrary-word structural run agrees with the existing Q6 driver,
using the checked one-step bridge and list induction, without enumerating words. -/
theorem q6Run_sourceState (state : Q6serGen.QState) (word : List Bool) :
    q6Run (Q6serGen.sourceState state) word =
      ((Tile.Construction.Prefix.ReaderWord.qrun state word).1,
          Q6serGen.sourceState (Tile.Construction.Prefix.ReaderWord.qrun state word).2) := by
  induction word generalizing state with
  | nil => rfl
  | cons bit rest ih =>
    simp only [q6Run,Tile.Construction.Prefix.ReaderWord.qrun,
        Tile.Construction.Prefix.StationHandoffTransition.sourceState_step,ih]

namespace ReceiverContext

variable {code : CanonicalTargetCode 2}

end ReceiverContext

namespace AuthSource

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

end AuthSource

namespace SourceTransport

open Tile.Construction.Passes.Out.OutgoingSource

end SourceTransport

end

end Tile.Construction.Prefix.Source



end

-- source: Tile.Construction.Select.ExitTake
section

set_option autoImplicit false

namespace Tile.Construction.Select.ExitTake

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Select.Select

open Tile.Construction.Select.PrefixEffect

open Tile.Construction.Select.PrefixLocal

open Tile.Construction.Take.PrimeRecognition (step_of_canon effectPath_split evenCode prefixEffectFact_even)

theorem evenData_wf (i : Fin 4) : (Tile.Construction.Family.Select.evenData i).WF := by
  rw [← Tile.Construction.Select.WordTrace.tab_data i]
  exact (Tile.Construction.Labels.SelExhaustion.tab i).base.wf

end Tile.Construction.Select.ExitTake



end

-- source: Tile.Construction.Prefix.Encoding
section

set_option autoImplicit false

namespace Tile.Construction.Prefix

open Tile.Simulation

open Tile.Construction.Passes.Out.CarriedWord

open Q6serGen

open Tile.Construction.Prefix.ReaderWord

open Tile.Construction.Prefix.ReaderTriggerWord

open Tile.Construction.Select.SiteIndex (bits bits_nil bits_cons bits_append)

theorem restoreCounter_ne_nil
    {c : List (Bool × Bool)} (h : c ≠ []) : q6RestoreCounter c ≠ [] := by
  cases c with
  | nil => exact (h rfl).elim
  | cons x xs => simp [q6RestoreCounter]

theorem counterFields_length
    (ss : Option Nat) (i : Nat)
    (cs : List (List (Bool × Bool))) :
    (counterFields ss i cs).length = cs.length := by
  induction cs generalizing i with
  | nil => rfl
  | cons c cs ih => simp [counterFields, ih]

theorem pairsIn_restoreCounter
    (c : List (Bool × Bool)) :
    pairsIn (q6RestoreCounter c) = pairsOut c := by
  induction c with
  | nil => rfl
  | cons x xs ih =>
      change
        (bitSym x.1 ++ bitSym x.1) ++ pairsIn (q6RestoreCounter xs) =
          (bitSym x.1 ++ bitSym x.1) ++ pairsOut xs
      rw [ih]

theorem fieldsOut_counterFields
    (ss : Option Nat) :
    ∀ (i : Nat) (cs : List (List (Bool × Bool))),
      fieldsOut (counterFields ss i cs) =
        fieldsIn ((cs.map q6RestoreCounter).map fun c => (false, c))
  | _, [] => rfl
  | i, c :: cs => by
      change
        (sepSym false ++ pairsOut c) ++
            fieldsOut (counterFields ss (i + 1) cs) =
          (sepSym false ++ pairsIn (q6RestoreCounter c)) ++
            fieldsIn ((cs.map q6RestoreCounter).map fun c => (false, c))
      rw [pairsIn_restoreCounter c,
        fieldsOut_counterFields ss (i + 1) cs]

theorem bits_cbSyms_fields
    (ss : Option Nat) :
    ∀ (i : Nat) (cs : List (List (Bool × Bool))),
      bits (cbSyms ss i cs) = fieldsIn (counterFields ss i cs)
  | _, [] => rfl
  | i, c :: cs => by
      rw [cbSyms, bits_cons, bits_append, Tile.Construction.Seed.Input.bits_cnts,
        bits_cbSyms_fields ss (i + 1) cs]
      simp [counterFields, fieldsIn, Tile.Construction.Select.Select.encF, sepSym]

theorem pfx_cb_restore
    (ss : Option Nat) (i : Nat)
    (cb : List (List (Bool × Bool))) :
    (cbSyms ss i cb).map pfxSym = cbSyms none i (q6RestoreCB cb) := by
  change
    (cbSyms ss i cb).map pfxSym =
      cbSyms none i (cb.map (List.map fun x => (x.1, x.1)))
  exact pfx_cb ss i cb

theorem qrun_append_eq
    {s s₁ s₂ : QState} {u v u' v' : List Bool}
    (hu : qrun s u = (u', s₁))
    (hv : qrun s₁ v = (v', s₂)) :
    qrun s (u ++ v) = (u' ++ v', s₂) := by
  rw [qrun_append, hu, hv]

theorem counter_input_bits
    (ss : Option Nat) (c₀ : List (Bool × Bool))
    (cs : List (List (Bool × Bool))) :
    bits (cbSyms ss 0 (c₀ :: cs) ++ [Sym.S false]) =
      sepSym (decide (ss = some 0)) ++ pairsIn c₀ ++
        fieldsIn (counterFields ss 1 cs) ++ sepSym false := by
  rw [bits_append, bits_cbSyms_fields ss 0 (c₀ :: cs)]
  simp [counterFields, fieldsIn, bits_cons, bits_nil,
    Tile.Construction.Select.Select.encF, sepSym, List.append_assoc]

theorem counter_output_bits
    (ss : Option Nat) (c₀ : List (Bool × Bool))
    (cs : List (List (Bool × Bool))) :
    sepSym false ++ pairsOut c₀ ++
        fieldsOut (counterFields ss 1 cs) ++ sepSym false =
      bits ((cbSyms ss 0 (c₀ :: cs) ++ [Sym.S false]).map pfxSym) := by
  rw [fieldsOut_counterFields ss 1 cs]
  rw [List.map_append, pfx_cb_restore ss 0 (c₀ :: cs),
    bits_append, Tile.Construction.Seed.Input.bits_cbSyms_none]
  simp [q6RestoreCB, fieldsIn, pairsIn_restoreCounter,
    bits_cons, bits_nil, Tile.Construction.Select.Select.encF, sepSym, pfxSym,
    List.append_assoc]

theorem counter_bits_output
    (ss : Option Nat) (c₀ : List (Bool × Bool))
    (cs : List (List (Bool × Bool))) (hcs : cs.length = 14) :
    qrun qMark (bits (cbSyms ss 0 (c₀ :: cs) ++ [Sym.S false])) =
      (bits ((cbSyms ss 0 (c₀ :: cs) ++ [Sym.S false]).map pfxSym),
       qBody) := by
  have hfields : (counterFields ss 1 cs).length = 14 := by
    calc
      (counterFields ss 1 cs).length = cs.length :=
        counterFields_length ss 1 cs
      _ = 14 := hcs
  calc
    qrun qMark (bits (cbSyms ss 0 (c₀ :: cs) ++ [Sym.S false])) =
        qrun qMark
          (sepSym (decide (ss = some 0)) ++ pairsIn c₀ ++
            fieldsIn (counterFields ss 1 cs) ++ sepSym false) := by
      rw [counter_input_bits ss c₀ cs]
    _ = (sepSym false ++ pairsOut c₀ ++
          fieldsOut (counterFields ss 1 cs) ++ sepSym false,
         qBody) :=
      counterBlock_restore (decide (ss = some 0)) c₀
        (counterFields ss 1 cs) hfields
    _ = (bits ((cbSyms ss 0 (c₀ :: cs) ++ [Sym.S false]).map pfxSym),
         qBody) := by
      rw [counter_output_bits ss c₀ cs]

theorem header_output : ∀ d₀ d₁ : Bool,
    qrun qInitial (true :: bits [Sym.D d₀, Sym.D d₁]) =
      (true :: bits ([Sym.D d₀, Sym.D d₁].map pfxSym), qMark) := by
  decide +kernel

theorem body_symbol_output
    (x : Sym) (hx : Tile.Construction.Seed.Input.BodyOK x) :
    qrun qBody (Tile.Construction.Select.Select.encF x) =
      (Tile.Construction.Select.Select.encF (pfxSym x), qBody) := by
  cases x with
  | D b =>
      cases b <;> decide +kernel
  | cnt b a =>
      exfalso
      simpa [Tile.Construction.Seed.Input.BodyOK, Tile.Construction.Seed.Input.toBody,
        Tile.Construction.Select.Select.encF, Tile.Construction.Select.Select.enc,
            bodySymbolBits] using hx
  | S mark =>
      exfalso
      simpa [Tile.Construction.Seed.Input.BodyOK, Tile.Construction.Seed.Input.toBody,
        Tile.Construction.Select.Select.encF, Tile.Construction.Select.Select.enc,
            bodySymbolBits] using hx
  | B star dagger =>
      cases star <;> cases dagger <;> decide +kernel
  | SEG live =>
      cases live <;> decide +kernel
  | flag mark em t =>
      cases mark <;> cases em <;> cases t <;> decide +kernel
  | P b =>
      exfalso
      simpa [Tile.Construction.Seed.Input.BodyOK, Tile.Construction.Seed.Input.toBody,
        Tile.Construction.Select.Select.encF, Tile.Construction.Select.Select.enc,
            bodySymbolBits] using hx
  | E =>
      exfalso
      simpa [Tile.Construction.Seed.Input.BodyOK, Tile.Construction.Seed.Input.toBody,
        Tile.Construction.Select.Select.encF, Tile.Construction.Select.Select.enc,
            bodySymbolBits] using hx

theorem body_output
    (l : List Sym) (h : ∀ x ∈ l, Tile.Construction.Seed.Input.BodyOK x) :
    qrun qBody (bits l) = (bits (l.map pfxSym), qBody) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
      calc
        qrun qBody (bits (x :: l)) =
            qrun qBody (Tile.Construction.Select.Select.encF x ++ bits l) := by
          rw [bits_cons]
        _ = (Tile.Construction.Select.Select.encF (pfxSym x) ++ bits (l.map pfxSym),
             qBody) := by
          rw [qrun_append,
            body_symbol_output x (h x List.mem_cons_self),
            ih (fun y hy => h y (List.mem_cons_of_mem x hy))]
        _ = (bits ((x :: l).map pfxSym), qBody) := by
          rw [List.map_cons, bits_cons]

theorem bodySyms_ok (c : Content) (mk : Marks) :
    ∀ x ∈ bodySyms c mk, Tile.Construction.Seed.Input.BodyOK x := by
  intro x hx
  simp only [bodySyms, List.mem_cons] at hx
  rcases hx with rfl | hx
  · simp [Tile.Construction.Seed.Input.BodyOK, Tile.Construction.Seed.Input.toBody,
      Tile.Construction.Select.Select.encF, Tile.Construction.Select.Select.enc, bodySymbolBits]
  · exact Tile.Construction.Seed.Input.recsFrom_body c mk 1 c.n x hx

theorem body_separator_output :
    qrun qBody (sepSym false) =
      (sepSym false, QState.q_P_15_0_p) := by
  decide +kernel

theorem probe_bit_output : ∀ b : Bool,
    qrun QState.q_P_15_0_p (bitSym b) =
      (bitSym b, QState.q_P_15_0_p) := by
  decide +kernel

theorem probe_separator_output :
    qrun QState.q_P_15_0_p (sepSym false) =
      (sepSym false, QState.q_E_15_0_p) := by
  decide +kernel

theorem end_output :
    qrun QState.q_E_15_0_p endSym =
      (endSym, QState.q_DONE_15_0_p) := by
  decide +kernel

theorem probeBits_output (ds : List Bool) :
    qrun QState.q_P_15_0_p (probeBits ds) =
      (probeBits ds, QState.q_P_15_0_p) := by
  induction ds with
  | nil => rfl
  | cons b ds ih =>
      change qrun QState.q_P_15_0_p (bitSym b ++ probeBits ds) =
        (bitSym b ++ probeBits ds, QState.q_P_15_0_p)
      rw [qrun_append, probe_bit_output b, ih]

theorem probeTail_output (ds : List Bool) :
    qrun QState.q_P_15_0_p (probeTail ds) =
      (probeTail ds, QState.q_DONE_15_0_p) := by
  unfold probeTail
  rw [qrun_append, qrun_append, probeBits_output,
    probe_separator_output, end_output]

theorem bits_probe (ds : List Bool) :
    bits (ds.map Sym.P) = probeBits ds := by
  induction ds with
  | nil => rfl
  | cons b ds ih =>
      rw [List.map_cons, bits_cons, ih]
      simp [probeBits, Tile.Construction.Select.Select.encF, bitSym]

theorem post_bits (c : Content) :
    bits (postSyms c) = sepSym false ++ probeTail c.probe := by
  simp [postSyms, bits_cons, bits_append, bits_probe,
    Tile.Construction.Select.Select.encF, Tile.Construction.Select.Select.enc,
    probeTail, sepSym, endSym, List.append_assoc]

theorem post_map (c : Content) :
    (postSyms c).map pfxSym = postSyms c := by
  simp [postSyms, pfxSym]

theorem post_output (c : Content) :
    qrun qBody (bits (postSyms c)) =
      (bits ((postSyms c).map pfxSym), QState.q_DONE_15_0_p) := by
  calc
    qrun qBody (bits (postSyms c)) =
        qrun qBody (sepSym false ++ probeTail c.probe) := by
      rw [post_bits c]
    _ = (sepSym false ++ probeTail c.probe,
         QState.q_DONE_15_0_p) := by
      rw [qrun_append, body_separator_output, probeTail_output]
    _ = (bits ((postSyms c).map pfxSym),
         QState.q_DONE_15_0_p) := by
      rw [post_map c, post_bits c]

theorem render_bits_split
    (c : Content) (mk : Marks)
    (c₀ : List (Bool × Bool)) (cs : List (List (Bool × Bool)))
    (hcb : c.cb = c₀ :: cs) :
    true :: bits (render c mk) =
      (((true :: bits [Sym.D c.dig.1, Sym.D c.dig.2]) ++
          bits (cbSyms mk.sstar 0 (c₀ :: cs) ++ [Sym.S false])) ++
        bits (bodySyms c mk)) ++
      bits (postSyms c) := by
  simp [render, preSyms, bodySyms, hcb, bits_append,
    bits_cons, bits_nil, List.append_assoc]

theorem pfx_bits_split
    (c : Content) (mk : Marks)
    (c₀ : List (Bool × Bool)) (cs : List (List (Bool × Bool)))
    (hcb : c.cb = c₀ :: cs) :
    (((true :: bits ([Sym.D c.dig.1, Sym.D c.dig.2].map pfxSym)) ++
          bits ((cbSyms mk.sstar 0 (c₀ :: cs) ++ [Sym.S false]).map pfxSym)) ++
        bits ((bodySyms c mk).map pfxSym)) ++
      bits ((postSyms c).map pfxSym) =
        true :: bits (render c.restore (pfxMarks mk)) := by
  rw [← pfx_pass c mk]
  simp [pfxPass, render, preSyms, bodySyms, hcb,
    List.map_append, bits_append, bits_cons, bits_nil,
    List.append_assoc]

theorem qrun_render_pfx
    (c : Content) (mk : Marks) (h15 : c.cb.length = 15) :
    qrun qInitial (true :: bits (render c mk)) =
      (true :: bits (render c.restore (pfxMarks mk)),
       QState.q_DONE_15_0_p) := by
  cases hcb : c.cb with
  | nil =>
      simp [hcb] at h15
  | cons c₀ cs =>
      have hcs : cs.length = 14 := by
        rw [hcb] at h15
        simp only [List.length_cons] at h15
        omega
      have hhc :=
        qrun_append_eq
          (header_output c.dig.1 c.dig.2)
          (counter_bits_output mk.sstar c₀ cs hcs)
      have hhcb :=
        qrun_append_eq hhc
          (body_output (bodySyms c mk) (bodySyms_ok c mk))
      have hfull := qrun_append_eq hhcb (post_output c)
      rw [render_bits_split c mk c₀ cs hcb]
      rw [hfull]
      exact congrArg
        (fun w : List Bool => (w, QState.q_DONE_15_0_p))
        (pfx_bits_split c mk c₀ cs hcb)

theorem q6Run_render_pfx
    (c : Content) (mk : Marks) (h15 : c.cb.length = 15) :
    Tile.Construction.Prefix.Source.q6Run Tile.Construction.Prefix.State.State.head
        (true :: bits (render c mk)) =
      (true :: bits (render c.restore (pfxMarks mk)),
       Tile.Construction.Prefix.State.State.done) := by
  calc
    Tile.Construction.Prefix.Source.q6Run Tile.Construction.Prefix.State.State.head
        (true :: bits (render c mk)) =
      Tile.Construction.Prefix.Source.q6Run
        (Q6serGen.sourceState Q6serGen.qInitial)
        (true :: bits (render c mk)) := by
      rfl
    _ = ((Tile.Construction.Prefix.ReaderWord.qrun Q6serGen.qInitial
          (true :: bits (render c mk))).1,
         Q6serGen.sourceState
          (Tile.Construction.Prefix.ReaderWord.qrun Q6serGen.qInitial
            (true :: bits (render c mk))).2) :=
      Tile.Construction.Prefix.Source.q6Run_sourceState Q6serGen.qInitial _
    _ = (true :: bits (render c.restore (pfxMarks mk)),
         Tile.Construction.Prefix.State.State.done) := by
      rw [qrun_render_pfx c mk h15]
      rfl

theorem codeContent_restore
    (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (dig : Bool × Bool) (cb : List (List (Bool × Bool)))
    (probe : List Bool) :
    (Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig cb probe).restore =
      Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig (q6RestoreCB cb)
          probe := by
  rfl

theorem pfxMarks_selInMarks (p : Nat) (seg : Fin 4) :
    pfxMarks (selInMarks (p, seg)) = selInMarks (p, seg) := by
  rfl

theorem q6Run_rowWord
    (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (dig : Bool × Bool) (cb : List (List (Bool × Bool)))
    (probe : List Bool) (p : Nat) (seg : Fin 4)
    (h15 : cb.length = 15) :
    Tile.Construction.Prefix.Source.q6Run Tile.Construction.Prefix.State.State.head
        (Tile.Construction.Select.Payload.rowWord code hcode dig cb probe p seg) =
      (Tile.Construction.Select.Payload.rowWord code hcode dig (q6RestoreCB cb)
         probe p seg,
       Tile.Construction.Prefix.State.State.done) := by
  simpa [Tile.Construction.Select.Payload.rowWord, codeContent_restore,
    pfxMarks_selInMarks] using
    q6Run_render_pfx
      (Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig cb probe)
      (selInMarks (p, seg)) h15

theorem framed_restore
    (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (dig : Bool × Bool) (cb : List (List (Bool × Bool)))
    (probe : List Bool)
    (h : Tile.Construction.Select.Select.Framed
      (Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig cb probe)) :
    Tile.Construction.Select.Select.Framed
      (Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig
        (q6RestoreCB cb) probe) := by
  change cb.length = 15 ∧ (∀ x ∈ cb, x ≠ []) ∧ probe ≠ [] at h
  change (q6RestoreCB cb).length = 15 ∧
    (∀ x ∈ q6RestoreCB cb, x ≠ []) ∧ probe ≠ []
  rcases h with ⟨hlen, hnonempty, hprobe⟩
  refine ⟨?_, ?_, hprobe⟩
  · simpa [q6RestoreCB] using hlen
  · intro x hx
    change x ∈ cb.map q6RestoreCounter at hx
    rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
    exact restoreCounter_ne_nil (hnonempty y hy)

theorem width_restore
    (W : Nat) (cb : List (List (Bool × Bool)))
    (h : ∀ x ∈ cb, x.length = W) :
    ∀ x ∈ q6RestoreCB cb, x.length = W := by
  intro x hx
  change x ∈ cb.map q6RestoreCounter at hx
  rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
  calc
    (q6RestoreCounter y).length = y.length := by
      simp [q6RestoreCounter]
    _ = W := h y hy

/-- Q6 restores every working counter digit, clears the non-LIVE marks, and
therefore preserves the SELECT encoding represented by its restored counter
witness. -/
theorem q6Run_head_encodes
    (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (W : Nat) (v : List Bool) (p : Nat) (seg : Fin 4)
    (h : Tile.Construction.Select.Payload.Encodes code hcode W v p seg) :
    Tile.Construction.Select.Payload.Encodes code hcode W
      (Tile.Construction.Prefix.Source.q6Run Tile.Construction.Prefix.State.State.head v).1 p
          seg := by
  rcases h with
    ⟨hp, dig, cb, probe, hframed, hwidth, rfl⟩
  have h15 : cb.length = 15 := hframed.1
  refine ⟨hp, dig, q6RestoreCB cb, probe, ?_, ?_, ?_⟩
  · exact framed_restore code hcode dig cb probe hframed
  · exact width_restore W cb hwidth
  · simpa using
      congrArg Prod.fst
        (q6Run_rowWord code hcode dig cb probe p seg h15)

end Tile.Construction.Prefix



end

-- source: Tile.Construction.Invariant.SourceAncestry
section

set_option autoImplicit false

namespace Tile.Construction.Invariant.SourceAncestry

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Invariant.ParentPresent

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history}

/-- An ancestor is not later. -/
theorem anc_rank_le {a b : history.NonseedOccurrence} (h : Anc raw a b) :
    history.rank a ≤ history.rank b := by
  induction h with
  | refl => exact le_refl _
  | tail _ hbc ih => exact le_trans ih (Nat.le_of_lt (parentOf_rank_lt hbc))

/-- Every local SELECT station edge keeps the input word, side, parity and frame, and either
advances one slot in the same column or enters the first slot of the next column. -/
theorem stationEdge_facts {before after : SelectStationRole}
    (edge : SelectStationEdge before after) :
    before.word = after.word ∧ before.side = after.side ∧ before.odd = after.odd ∧
      before.frame = after.frame ∧
      ((after.slot.val = before.slot.val + 1 ∧ after.column.val = before.column.val) ∨
        (after.slot.val = 0 ∧ after.column.val = before.column.val + 1 ∧
          before.slot.val + 1 = ((Tile.Construction.Passes.Out.OutgoingSource.cbpData before.side
              before.odd).slots
            before.trace.row.b before.trace.row.bp).length)) :=
  match edge with
  | .serial _ _ word side odd frame column _ _ _ next =>
      ⟨word, side, odd, frame, Or.inl ⟨next, column.symm⟩⟩
  | .pending _ _ refinement next =>
      ⟨refinement.1, refinement.2.1, refinement.2.2.1, refinement.2.2.2.1,
        Or.inl ⟨next, refinement.2.2.2.2.1.symm⟩⟩
  | .nextColumn _ _ word side odd frame last first column _ _ =>
      ⟨word, side, odd, frame, Or.inr ⟨first, column, last⟩⟩

end

end Tile.Construction.Invariant.SourceAncestry



end

-- source: Tile.Construction.Invariant.StationTake
section

set_option autoImplicit false

namespace Tile.Construction.Invariant.StationTake

open Tile.Geometry Tile.Simulation

open Tile.Construction.Encoding.SideEncoder (bindingSet)

open Tile.Construction.Prefix.Source

open Tile.Construction.Tower.History

open Tile.Construction.Select.Select (Row)

/-- **A TAKE source state is not keyed.**  Its source name is a `SemTake` source, while
every installed state with key id `< 4` carries one of the four live key names. -/
theorem take_source_keyed (side : Fin 4) (odd : Bool) (s : Nat) (b bp : Bool) (t : Nat)
    (hn : Tile.Construction.Select.PrefixEffect.namedTakeB s b bp t = true) :
    4 ≤ (Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).keyOf s := by
  obtain ⟨a, z, hs, -, -, -, hsem⟩ := Tile.Construction.Take.PrimeRecognition.namedTake_names s t b
      bp hn
  have hlt : s < 2904 := by
    have := (Array.getElem?_eq_some_iff.mp hs).1
    rwa [Tile.Construction.Family.SelectSpelling.stationStateNames_size] at this
  obtain ⟨hnD, -, -, -, hkey, hname, -⟩ := Tile.Construction.Passes.Cbp.Keys.liveKeyTables side odd
  have hsD : s < (Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).n := by
      rw [hnD]; exact hlt
  by_contra hcon
  have hk : ∃ key : Tile.Construction.Platform.StaticContracts.InstalledCbp.LiveKey,
      (Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).keyOf s = key.id := by
    have h4 : (Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).keyOf s < 4 := by omega
    rcases (by omega : (Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).keyOf s = 0 ∨
        (Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).keyOf s = 1 ∨
        (Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).keyOf s = 2 ∨
        (Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).keyOf s =
            3) with h | h | h | h
    · exact ⟨.align, h⟩
    · exact ⟨.fup, h⟩
    · exact ⟨.pace, h⟩
    · exact ⟨.bterm, h⟩
  obtain ⟨key, hkid⟩ := hk
  have hidx : s = key.index := ((hkey s hsD key).mp hkid)
  have hnm : Tile.Construction.Family.SelectSpelling.stationStateNames[s]? = some key.name := by
    rw [hidx]; exact (hname key).1
  rw [hs] at hnm
  have ha : a = key.name := Option.some.inj hnm
  subst ha
  cases key <;> simp [Tile.Construction.Take.Prime.SemTake,
                  Tile.Construction.Platform.StaticContracts.InstalledCbp.LiveKey.name] at hsem

variable (code : CanonicalTargetCode 2) (hcode : code.Valid)

end Tile.Construction.Invariant.StationTake



end

-- source: Tile.Construction.Select.Trace
section

set_option autoImplicit false

namespace Tile.Construction.Select.Trace

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Invariant.ParentPresent Tile.Construction.Invariant.SourceAncestry

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

/-- The written-prefix facts of one SELECT station edge. -/
theorem stationEdge_trace {before after : SelectStationRole}
    (edge : SelectStationEdge before after) :
    (after.slot.val = before.slot.val + 1 ∧
        before.trace.writtenPrefix = after.trace.writtenPrefix ∧
        (before.trace.row = after.trace.row ∨ before.choiceReached = false)) ∨
      (after.slot.val = 0 ∧
        after.trace.writtenPrefix = before.trace.writtenPrefix ++ [before.trace.row.bp]) :=
  match edge with
  | .serial _ _ _ _ _ _ _ row _ written next => Or.inl ⟨next, written, Or.inl row⟩
  | .pending _ _ refinement next =>
      Or.inl ⟨next, refinement.2.2.2.2.2.2.1, Or.inr refinement.2.2.2.2.2.2.2.1⟩
  | .nextColumn _ _ _ _ _ _ _ first _ _ written => Or.inr ⟨first, written⟩

/-- The read bit of a station is its word bit at its column. -/
theorem read_at {r : SelectStationRole} {w : List Bool} {c : Nat}
    (hw : r.word.bits = w) (hc : r.column.val = c) : w[c]? = some r.trace.row.b := by
  have key : ∀ (l : List Bool) (i : Fin l.length) (b : Bool), l[i.val]'i.isLt = b → l = w →
      i.val = c → w[c]? = some b := by
    intro l i b h hl hi
    subst hl; subst hi
    rw [List.getElem?_eq_getElem i.isLt, h]
  exact key r.word.bits r.column r.trace.row.b r.trace.read_eq.symm hw hc

/-- Two stations of one word at one column read the same bit. -/
theorem read_eq_of {r r' : SelectStationRole} (hw : r.word = r'.word)
    (hc : r.column.val = r'.column.val) : r.trace.row.b = r'.trace.row.b := by
  have h1 := read_at (r := r) (congrArg Tile.Construction.Passes.Out.OutgoingSource.WordVersion.bits
      hw) hc
  have h2 := read_at (r := r') rfl rfl
  rw [h2] at h1
  exact (Option.some.inj h1).symm

/-- An even read-zero station at slot `≥ 8` has reached its choice slot. -/
theorem choiceReached_of_eight (r : SelectStationRole) (hodd : r.odd = false)
    (hb : r.trace.row.b = false) (h8 : 8 ≤ r.slot.val) : r.choiceReached = true := by
  have key : ∀ (o b : Bool), o = false → b = false →
      (((Tile.Construction.Passes.Out.OutgoingSource.cbpData r.side o).slots b r.trace.row.bp).take
        (r.slot.val+1)).any (fun slot => decide (slot.2.2 =
            Tile.Construction.Select.Select.Mode.choice)) = true := by
    intro o b ho hb'
    subst ho; subst hb'
    have hget := Tile.Construction.Native.SelectClassifier.even_commit_getElem r.side r.trace.row.bp
    have h8' : (((Tile.Construction.Family.Select.evenData r.side).slots false r.trace.row.bp).take
        (r.slot.val+1))[8]? =
        some ((Tile.Construction.Select.Select.pos 0 (-1) 0,
          Tile.Construction.Native.SelectClassifier.commitKind r.side false r.trace.row.bp,
          Tile.Construction.Select.Select.Mode.choice) : Tile.Construction.Select.Select.Slot) := by
      rw [List.getElem?_take_of_lt (by omega)]
      exact hget
    apply List.any_eq_true.mpr
    exact ⟨_, List.mem_of_getElem? h8', by simp⟩
  unfold SelectStationRole.choiceReached
  exact key r.odd r.trace.row.b hodd hb

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history}

/-- **Every earlier slot of the same column is an ancestor station with the same
written prefix**, and from slot 8 of an even read-zero row on, with the same row. -/
theorem slot_ancestor_trace (ancestry : AuthenticatedAncestry raw) :
    ∀ (child : history.NonseedOccurrence) (role : SelectStationRole)
      (choice : Option Tile.Construction.Passes.Out.OutgoingSource.EntryRef),
      (ancestry.registration child).source = .selectStation role choice →
      ∀ i ≤ role.slot.val,
      ∃ (anc : history.NonseedOccurrence) (role' : SelectStationRole)
        (choice' : Option Tile.Construction.Passes.Out.OutgoingSource.EntryRef),
        Anc raw anc child ∧ (ancestry.registration anc).source = .selectStation role' choice' ∧
        role'.column.val = role.column.val ∧ role'.slot.val = i ∧
        role'.word = role.word ∧ role'.side = role.side ∧ role'.odd = role.odd ∧
        role'.frame = role.frame ∧
        role'.trace.writtenPrefix = role.trace.writtenPrefix ∧
        (role.odd = false → role.trace.row.b = false → 8 ≤ i →
          role'.trace.row = role.trace.row) := by
  intro child
  induction hn : history.rank child using Nat.strong_induction_on generalizing child with
  | _ n ih =>
  intro role choice hsrc i hi
  by_cases heq : i = role.slot.val
  · exact ⟨child, role, choice, .refl, hsrc, rfl, heq.symm, rfl, rfl, rfl, rfl, rfl,
      fun _ _ _ => rfl⟩
  rcases ancestry.source_edge child with hinit | ⟨parent, href, hedge⟩
  · rw [hsrc] at hinit
    simp only [AuthSource.Initial] at hinit
  · have hpc : ParentOf raw parent child := href
    have hlt := parentOf_rank_lt hpc
    rw [hsrc] at hedge
    generalize hps : (ancestry.registration parent).source = ps at hedge
    cases hedge with
    | receiverSelect context index _ _ word side parity frame column first =>
        omega
    | selectStation before _ oldChoice _ edge =>
        rw [← hn] at ih
        obtain ⟨hw, hs, ho, hf, hstep⟩ := stationEdge_facts edge
        rcases stationEdge_trace edge with ⟨hslot, hwp, hrow⟩ | ⟨hslot, -⟩
        · have hcol : role.column.val = before.column.val := by
            rcases hstep with ⟨-, h⟩ | ⟨h, -⟩
            · exact h
            · omega
          obtain ⟨anc, r', c', hanc, hreg, hcol', hslot', hw', hs', ho', hf', hwp', hrow'⟩ :=
            ih _ hlt parent rfl before oldChoice hps i (by omega)
          refine ⟨anc, r', c', hanc.tail hpc, hreg, hcol'.trans hcol.symm, hslot',
            hw'.trans hw, hs'.trans hs, ho'.trans ho, hf'.trans hf, hwp'.trans hwp, ?_⟩
          intro hodd hb h8
          have hodd' : before.odd = false := ho.trans hodd
          have hb' : before.trace.row.b = false :=
            (read_eq_of hw hcol.symm).trans hb
          have hbr : before.trace.row = role.trace.row := by
            rcases hrow with h | h
            · exact h
            · have := choiceReached_of_eight before hodd' hb' (by omega)
              rw [h] at this
              cases this
          exact (hrow' hodd' hb' h8).trans hbr
        · omega

/-- **Every earlier column `c` has an ancestor station at its last slot whose
written bit is entry `c` of the descendant's written prefix.** -/
theorem column_ancestor_trace (ancestry : AuthenticatedAncestry raw) :
    ∀ (child : history.NonseedOccurrence) (role : SelectStationRole)
      (choice : Option Tile.Construction.Passes.Out.OutgoingSource.EntryRef),
      (ancestry.registration child).source = .selectStation role choice →
      ∀ c < role.column.val,
      ∃ (anc : history.NonseedOccurrence) (role' : SelectStationRole)
        (choice' : Option Tile.Construction.Passes.Out.OutgoingSource.EntryRef),
        Anc raw anc child ∧ (ancestry.registration anc).source = .selectStation role' choice' ∧
        role'.column.val = c ∧
        role'.slot.val + 1 = ((Tile.Construction.Passes.Out.OutgoingSource.cbpData role'.side
            role'.odd).slots
          role'.trace.row.b role'.trace.row.bp).length ∧
        role'.word = role.word ∧ role'.side = role.side ∧ role'.odd = role.odd ∧
        role'.frame = role.frame ∧
        role'.trace.writtenPrefix ++ [role'.trace.row.bp] <+: role.trace.writtenPrefix := by
  intro child
  induction hn : history.rank child using Nat.strong_induction_on generalizing child with
  | _ n ih =>
  intro role choice hsrc c hc
  obtain ⟨a0, r0, c0, hanc0, hreg0, hcol0, hslot0, hw0, hs0, ho0, hf0, hwp0, -⟩ :=
    slot_ancestor_trace ancestry child role choice hsrc 0 (Nat.zero_le _)
  have hle0 := anc_rank_le hanc0
  rcases ancestry.source_edge a0 with hinit | ⟨parent, href, hedge⟩
  · rw [hreg0] at hinit
    simp only [AuthSource.Initial] at hinit
  · have hpc : ParentOf raw parent a0 := href
    have hlt := parentOf_rank_lt hpc
    rw [hreg0] at hedge
    generalize hps : (ancestry.registration parent).source = ps at hedge
    cases hedge with
    | receiverSelect context index _ _ word side parity frame column first =>
        omega
    | selectStation before _ oldChoice _ edge =>
        obtain ⟨hw, hs, ho, hf, hstep⟩ := stationEdge_facts edge
        rcases stationEdge_trace edge with ⟨hslot, -, -⟩ | ⟨-, hwp⟩
        · omega
        · rcases hstep with ⟨hslot', -⟩ | ⟨-, hcol, hlast⟩
          · omega
          · have hpre : before.trace.writtenPrefix ++ [before.trace.row.bp] <+:
                role.trace.writtenPrefix := by
              rw [← hwp0, hwp]
            by_cases hcb : c = before.column.val
            · exact ⟨parent, before, oldChoice, (hanc0.head hpc), hps, hcb.symm, hlast,
                hw.trans hw0, hs.trans hs0, ho.trans ho0, hf.trans hf0, hpre⟩
            · rw [← hn] at ih
              obtain ⟨anc, r', c', hanc, hreg, hcol', hlast', hw', hs', ho', hf', hpre'⟩ :=
                ih _ (by omega) parent rfl before oldChoice hps c (by omega)
              exact ⟨anc, r', c', hanc.trans (hanc0.head hpc), hreg, hcol', hlast',
                hw'.trans (hw.trans hw0), hs'.trans (hs.trans hs0), ho'.trans (ho.trans ho0),
                hf'.trans (hf.trans hf0),
                hpre'.trans ((List.prefix_append _ _).trans hpre)⟩

/-- The written prefix of a station has its column's length. -/
theorem writtenPrefix_length (r : SelectStationRole) :
    r.trace.writtenPrefix.length = r.column.val := by
  rw [r.trace.path.length, List.length_take, Nat.min_eq_left (Nat.le_of_lt r.column.isLt)]

end

end Tile.Construction.Select.Trace



end

-- source: Tile.Construction.Take.Address
section

set_option autoImplicit false

namespace Tile.Construction.Take.Address

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Encoding.SideEncoder (bindingSet)

open Tile.Construction.Native.QT (rhoPow)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

/-- The station origin of column `col` of a CBP row is `(32 col, 0, 0)`. -/
theorem cbpStationOrigin_eq (side : Fin 4) (odd : Bool) (len col : Nat) (h : col < len) :
    Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin side odd len col =
        ![32 * (col : ℤ), 0, 0] := by
  unfold Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin
  dsimp only
  rw [Tile.Construction.Return.CdCoherence.origin_eq,
      Tile.Construction.Return.CdCoherence.origin_eq]
  funext i
  fin_cases i <;> simp [Position.translate] <;> omega

variable {code : CanonicalTargetCode 2} (hcode : code.Valid) (hseed : code.seed.length = 1)

end Tile.Construction.Take.Address



end

-- source: Tile.Construction.Intake.ReceiverCube
section

set_option autoImplicit false

namespace Tile.Construction.Intake.ReceiverCube

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

section Ret

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Return.RetNativeJ

open Tile.Construction.Return.Generated

open Tile.Construction.Return.WinnerReturnForced

open Tile.Construction.Model.ServiceInstallLayout (incoming opp destination_incoming gX gY rotSide)

open Tile.Construction.Chain.RetentionHome (Lz hz)

open Tile.Construction.Chain.RetentionCommit (at_)

open Tile.Construction.Prefix.ReaderRetFrame (retBase)

/-- `Tile.Construction.Return.RetResidue.retLane_claim` with the explicit race centre. -/
theorem retLane_claim_at (n : ℕ) {C M m : ℕ} (hC : (C : ℤ) + 2 = Lz n) (hm : (m : ℤ) = hz n)
    (b : Position 2) (s : Fin 4) :
    (Tile.Construction.Return.RetResidue.retLane n b s (retBase C M)).ρ (claimPos (M + 1) m) =
      at_ n (Tile.Construction.Encoding.GridLayout.slice.embed b) (0, 0, -14) := by
  show Tile.Construction.Intake.Lane.laneCell n (incoming b s) _ = _
  unfold Tile.Construction.Intake.Lane.laneCell Tile.Construction.Intake.Lane.lanePt
  rw [(destination_incoming b s).1]
  congr 1
  rw [← Tile.Construction.Return.RetResidue.rotSide_vertical (incoming b s).2]
  congr 1
  simp only [claimPos, retBase, Position.translate, cellPos, addCell, aAnchor, claimCell,
    claimEntry, Entry.cell, gX, gY, Pi.add_apply, Tile.Construction.Return.Generated.pos,
    Tile.Checker.TreeStock.pos, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only; push_cast; linarith
  · simp only; linarith
  · simp only; norm_num

/-- `Tile.Construction.Return.RetResidue.retLane_eq_retFrame` with the explicit race centre. -/
theorem retLane_eq_retFrame_at (n : ℕ) {C M m : ℕ} (hC : (C : ℤ) + 2 = Lz n)
    (hm : (m : ℤ) = hz n) (b : Position 2) (s : Fin 4) (p : Position 3) :
    (Tile.Construction.Return.RetResidue.retLane n b s (retBase C M)).ρ p =
      (retFrame (at_ n (Tile.Construction.Encoding.GridLayout.slice.embed b) (0, 0, -14)) 2 s
          (M + 1) m).ρ p := by
  have hp : p = Position.translate (p - claimPos (M + 1) m) (claimPos (M + 1) m) := by
    simp [Position.translate]
  conv_lhs => rw [hp, (Tile.Construction.Return.RetResidue.retLane n b s (retBase C M)).lin,
      retLane_claim_at n hC hm b s]
  show Position.translate ((Tile.Construction.Family.FamNativeIntake.laneFrame n (incoming b s)).L
      (p - claimPos (M + 1) m)) _ =
    Position.translate _ (rotP 2 s p - rotP 2 s (claimPos (M + 1) m))
  have hL : (Tile.Construction.Family.FamNativeIntake.laneFrame n (incoming b s)).L = rotP 2 s :=
      Tile.Construction.Return.RetResidue.lane_rotP s
  rw [hL]
  have hadd := rotP_add 2 s (p - claimPos (M + 1) m) (claimPos (M + 1) m)
  rw [sub_add_cancel] at hadd
  rw [hadd]
  simp only [Position.translate]
  abel

theorem hC_r5 (n : ℕ) : ((Tile.Construction.Model.PayloadScale.r5C n : ℕ) : ℤ) + 2 = Lz n := by
  have := Tile.Construction.Model.PayloadScale.r5C_add_two n
  unfold Lz
  omega

end Ret

section Q6

open Tile.Construction.Prefix.Q6serGen (QState qdelta qInitial qgeom qgeoOf sourceState)

end Q6

end

end Tile.Construction.Intake.ReceiverCube



end

-- source: Tile.Construction.Intake.Bands
section

set_option autoImplicit false

namespace Tile.Construction.Intake.Bands

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Progress.CaseHeadNoClaim Tile.Construction.Intake.ReceiverCube

open Tile.Construction.Model.ServiceInstallLayout (opp rotSide gX gY)

open Tile.Construction.Chain.RetentionCommit (at_)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem at_inj (n : ℕ) (D : Position 3) {w w' : Tile.Construction.Model.Scale.Pt}
    (h : at_ n D w = at_ n D w') :
    w = w' := by
  rw [← Tile.Construction.Model.ServiceModel.centred_at n D w, h,
      Tile.Construction.Model.ServiceModel.centred_at]

/-- A lane point of the context is the centred point of the turned lane offset. -/
theorem place_eq_at (context : ReceiverContext code) (q : Position 3) :
    context.place q = at_ code.tiles.length (Tile.Construction.Encoding.GridLayout.slice.embed
        context.receiver)
      (rotSide (opp context.side) (gX code.tiles.length + q 0 + 1,
        gY code.tiles.length + q 1 - 1, q 2)) := by
  unfold ReceiverContext.place Tile.Construction.Intake.Lane.laneCell
      Tile.Construction.Intake.Lane.lanePt
  rw [(Tile.Construction.Model.ServiceInstallLayout.destination_incoming _ _).1]
  rfl

end

end Tile.Construction.Intake.Bands



end

-- source: Tile.Construction.Intake.OwnIntakeRet
section

set_option autoImplicit false

namespace Tile.Construction.Intake.OwnIntakeRet

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Progress.CaseClaimNoEntry Tile.Construction.Intake.ReceiverCube

open Tile.Construction.Intake.Bands (place_eq_at at_inj)

open Tile.Construction.Model.ServiceInstallLayout (opp rotSide gX gY)

open Tile.Construction.Chain.RetentionCommit (at_)

open Tile.Construction.Chain.RetentionHome (Lz hz)

open Tile.Construction.Prefix.ReaderRetFrame (retBase)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem rotSide_inj (k : Fin 4) {u v : Tile.Construction.Model.Scale.Pt}
    (h : rotSide k u = rotSide k v) : u = v := by
  obtain ⟨u1, u2, u3⟩ := u
  obtain ⟨v1, v2, v3⟩ := v
  fin_cases k <;> simp [rotSide] at h ⊢ <;> omega

/-- The context's lane placement is injective. -/
theorem place_inj (context : ReceiverContext code) {q q' : Position 3}
    (h : context.place q = context.place q') : q = q' := by
  rw [place_eq_at, place_eq_at] at h
  have h' := rotSide_inj _ (at_inj _ _ h)
  simp only [Prod.mk.injEq] at h'
  funext i
  fin_cases i
  · show q 0 = q' 0; omega
  · show q 1 = q' 1; omega
  · show q 2 = q' 2; omega

section Ret

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Return.RetNativeJ

open Tile.Construction.Return.Generated

open Tile.Construction.Return.WinnerReturnForced

end Ret

section Q6

open Tile.Construction.Prefix.Q6serGen (QState qdelta qInitial qgeom qgeoOf sourceState)

open Tile.Construction.Return.Generated

open Tile.Construction.Return.WinnerReturnForced

end Q6

end

end Tile.Construction.Intake.OwnIntakeRet



end

-- source: Tile.Construction.Select.Clearance
section

set_option autoImplicit false

namespace Tile.Construction.Select.Clearance

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Progress.CaseEntry Tile.Construction.Progress.CaseHeadNoClaim

open Tile.Construction.Intake.ReceiverCube

open Tile.Construction.Intake.Bands Tile.Construction.Seed.Interior

open Tile.Construction.Chain.RetentionHome (Lz hz)

open Tile.Construction.Prefix.ReaderRetFrame (retBase)

open Tile.Construction.Model.ServiceInstallLayout (opp rotSide)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- SELECT's local origin is lane point `(0,17,0)`. -/
theorem selectFrame_lane (context : ReceiverContext code) (u : Position 3) :
    (context.selectFrame hcode hseed).place u =
      context.place (Position.translate ![0,17,0] u) := by
  have htie : ((2 : Fin 4).val + context.side.val) % 4 = (2 + context.side).val := by
    rw [Fin.val_add]
  have hrot : QuarterTurn.rotatePosition (Tile.Construction.Native.QT.rhoPow (2 + context.side).val)
      u =
      Tile.Construction.Return.RetNativeJ.rotP 2 context.side u :=
    (Tile.Construction.Return.CdCoherence.rotP_tie 2 context.side (2 + context.side) htie u).symm
  have heq : (context.selectFrame hcode hseed).place u =
      context.cdPlace hcode hseed u := by
    unfold ReceiverContext.selectFrame Tile.Construction.Passes.Out.OutgoingSource.NativeFrame.place
      ReceiverContext.cdPlace
    simp only
    rw [hrot]
    unfold ReceiverContext.retFrame Tile.Construction.Return.RetNativeJ.retFrame
    simp only [Position.translate, add_zero, Tile.Construction.Return.RetNativeJ.rotP_add]
    abel
  rw [heq]
  unfold ReceiverContext.cdPlace ReceiverContext.retFrame
  simp only [ReceiverContext.retWidth, ReceiverContext.M, ReceiverContext.height,
    ReceiverContext.cdWidth, ReceiverContext.C, receiverC_eq, receiverM_eq, receiverHeight_eq]
  rw [context_centre_at, ← retLane_eq_retFrame_at code.tiles.length (hC_r5 code.tiles.length) rfl]
  have hk : ((Tile.Construction.Model.PayloadScale.r5C code.tiles.length -
      Tile.Construction.Model.PayloadScale.r5M code.tiles.length : ℕ) : ℤ) +
      Tile.Construction.Model.PayloadScale.r5M code.tiles.length =
          Tile.Construction.Model.PayloadScale.r5C code.tiles.length := by
    exact_mod_cast Nat.sub_add_cancel (Tile.Construction.Model.PayloadScale.r5M_le_r5C
        code.tiles.length)
  show context.place _ = _
  congr 1
  funext i
  fin_cases i <;>
    simp [Position.translate_apply, retBase, Tile.Construction.Return.CdNativeJ.cdOff,
        Tile.Checker.TreeStock.pos] <;>
    omega

/-- Every anchored station is its own incoming lane point, at height 16--37. -/
theorem station_lane (context : ReceiverContext code) (role : SelectStationRole)
    (hr : ScriptRole hcode hseed context role) :
    role.position = context.place (Position.translate ![0,17,0] role.localPosition) := by
  unfold SelectStationRole.position
  rw [hr.2.2.2, selectFrame_lane]

end

end Tile.Construction.Select.Clearance



end

-- source: Tile.Construction.Take.Sites
section

set_option autoImplicit false

namespace Tile.Construction.Take.Sites

open Tile.Geometry Tile.Simulation

open Tile.Construction.Encoding.SideEncoder (Mark)

open Tile.Construction.Encoding.SelectionAutomaton (Act)

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Select.Select (encF enc sig rowF render_eq_rowF Framed)

open Tile.Construction.Select.PrefixEffect (semanticTake)

open Tile.Construction.Take.PrimeRecognition (SemanticTakePrefix HselTakePrefix CanonicalTakePrefix)

open Tile.Construction.Select.SiteIndex (bits bits_cons bits_append bits_nil len_flagSyms)

open Tile.Construction.Prefix.Source

theorem selMark_taken {tk : Option ℕ} {i : ℕ} {m : Mark} {a : Act} {r : Option ℕ × Bool}
    (h : selMark tk i m a = some r) : (tk.isSome = true → r.1.isSome = true) ∧
      (r.2 = true → r.1.isSome = true) := by
  cases tk <;> cases m <;> cases a <;> simp [selMark] at h <;> subst h <;> simp

theorem step_taken_some {q : SState} {s : Sym} {a : Act} {s' : Sym} {q' : SState}
    (h : selectStep (fun _ => a) q s = some (s', q')) (hq : q.taken.isSome = true) :
    q'.taken.isSome = true := by
  cases s with
  | B st dg =>
      simp only [selectStep, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2]; exact hq
  | SEG l =>
      simp only [selectStep, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2]; exact hq
  | flag m e t =>
      by_cases hl : q.live = true
      · simp only [selectStep, hl, ↓reduceIte] at h
        obtain ⟨r, hr, he⟩ := Option.map_eq_some_iff.mp h
        simp only [Prod.mk.injEq] at he
        rw [← he.2]
        exact (selMark_taken hr).1 hq
      · simp only [selectStep, hl, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
          Prod.mk.injEq] at h
        rw [← h.2]; exact hq
  | _ =>
      simp only [selectStep, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2]; exact hq

/-- The state before a semantic TAKE prefix is untaken. -/
theorem stp_untaken : ∀ {q : SState} {w : List Sym} {i o e : List Bool},
    SemanticTakePrefix q w i o e → q.taken.isSome = false := by
  intro q w i o e h
  induction h with
  | here q s rest a s' q' hk step take =>
      obtain ⟨-, hu, -⟩ := (Tile.Construction.Take.PrimeRecognition.semanticTake_spec _ _ _).mp take
      simpa [sig] using hu
  | next q s rest a s' q' input out events step tail ih =>
      cases hq : q.taken.isSome
      · rfl
      · have := step_taken_some step hq
        rw [ih] at this
        cases this

variable (code : CanonicalTargetCode 2) (hcode : code.Valid)

end Tile.Construction.Take.Sites



end

-- source: Tile.Construction.Select.PrefixGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Select.PrefixGeometry

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Progress.CaseEntry Tile.Construction.Intake.OwnIntakeRet

open Tile.Construction.Select.Clearance

open Tile.Construction.Select.Select

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem slotPos (r : SelectStationRole) (hodd : r.odd = false) :
    Tile.Construction.Select.RowGeom.SlotPos r.side r.station.localPosition := by
  refine ⟨r.trace.row.b,r.trace.row.bp,r.station.sourceSlot,?_,rfl⟩
  have h : r.station.sourceSlot ∈
      (Tile.Construction.Passes.Out.OutgoingSource.cbpData r.side r.odd).slots r.trace.row.b
          r.trace.row.bp :=
    List.getElem_mem _
  simpa only [Tile.Construction.Passes.Out.OutgoingSource.cbpData,hodd,Bool.false_eq_true,
      ↓reduceIte] using h

theorem station_origin (r : SelectStationRole) :
    r.localPosition = ![32 * (r.column.val : ℤ),0,0] + r.station.localPosition := by
  unfold SelectStationRole.localPosition
  rw [Tile.Construction.Take.Address.cbpStationOrigin_eq _ _ _ _ r.column.isLt]
  rfl

/-- Equal anchored station positions fix both the column and the local source slot. -/
theorem anchored_position_eq (c : ReceiverContext code) (a b : SelectStationRole)
    (ha : ScriptRole hcode hseed c a) (hb : ScriptRole hcode hseed c b)
    (h : a.position = b.position) :
    a.column.val = b.column.val ∧ a.station.localPosition = b.station.localPosition := by
  rw [station_lane c a ha,station_lane c b hb] at h
  have hq := place_inj c h
  have hloc : a.localPosition = b.localPosition := by
    funext i
    have hi := congrFun hq i
    simp only [Position.translate_apply] at hi
    omega
  rw [station_origin a,station_origin b] at hloc
  have h0 := congrFun hloc 0
  have h1 := congrFun hloc 1
  have h2 := congrFun hloc 2
  simp only [Pi.add_apply,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.tail_cons,Matrix.head_cons,zero_add] at h0 h1 h2
  obtain ⟨⟨ax0,ax1,-⟩,aw,a31,-⟩ := Tile.Construction.Select.RowGeom.slotPos_range _ _
      (slotPos a ha.2.2.1)
  obtain ⟨⟨bx0,bx1,-⟩,bw,b31,-⟩ := Tile.Construction.Select.RowGeom.slotPos_range _ _
      (slotPos b hb.2.2.1)
  have hc : a.column.val = b.column.val := by
    by_contra hn
    rcases Nat.lt_or_gt_of_ne hn with hlt | hlt
    · have hb0 : b.station.localPosition 0 = -1 := by omega
      have ha0 : a.station.localPosition 0 = 31 := by omega
      rcases bw with bw | bw
      · exact bw hb0
      · apply a31
        funext i
        fin_cases i
        · simpa [Tile.Construction.Select.Select.pos] using ha0
        · have := congrFun bw 1
          simp [Tile.Construction.Select.Select.pos] at this ⊢
          omega
        · have := congrFun bw 2
          simp [Tile.Construction.Select.Select.pos] at this ⊢
          omega
    · have ha0 : a.station.localPosition 0 = -1 := by omega
      have hb0 : b.station.localPosition 0 = 31 := by omega
      rcases aw with aw | aw
      · exact aw ha0
      · apply b31
        funext i
        fin_cases i
        · simpa [Tile.Construction.Select.Select.pos] using hb0
        · have := congrFun aw 1
          simp [Tile.Construction.Select.Select.pos] at this ⊢
          omega
        · have := congrFun aw 2
          simp [Tile.Construction.Select.Select.pos] at this ⊢
          omega
  refine ⟨hc,?_⟩
  funext i
  fin_cases i <;> simp at * <;> omega

theorem pref8_eq (d : Fin 4) (bp : Bool) :
    ((Tile.Construction.Family.Select.evenData d).slots false bp).take 8 = pref8 d := by
  unfold pref8
  rw [Tile.Construction.Family.Select.evenData_slots d]
  cases bp <;> decide +kernel

theorem pref8_closed (d : Fin 4) :
    (pref8 d).all (fun z => Data.closedB z.2.1 [Sel.s]) = true := by
  unfold pref8
  rw [Tile.Construction.Family.Select.evenData_slots d]
  decide +kernel

theorem pref8_get (d : Fin 4) (bp bp' : Bool) (i : Nat) (hi : i < 8) :
    ((Tile.Construction.Family.Select.evenData d).slots false bp)[i]? =
      ((Tile.Construction.Family.Select.evenData d).slots false bp')[i]? := by
  have h := congrArg (fun l : List Slot => l[i]?)
    ((pref8_eq d bp).trans (pref8_eq d bp').symm)
  simpa only [List.getElem?_take_of_lt hi] using h

/-- First-eight symbolic full tiles depend only on the row's source state. -/
theorem preSA_symbolic (d : Fin 4) (r r' : Row)
    (hs : r.s = r'.s) (i : Nat) (hi : i < 8) (x x' : Slot)
    (hx : ((Tile.Construction.Family.Select.evenData d).slots false r.bp)[i]? = some x)
    (hx' : ((Tile.Construction.Family.Select.evenData d).slots false r'.bp)[i]? = some x') :
    x = x' ∧ (Tile.Construction.Family.Select.evenData d).tile x.2.1 r =
      (Tile.Construction.Family.Select.evenData d).tile x'.2.1 r' := by
  have he : x = x' := Option.some.inj
    (hx.symm.trans ((pref8_get d r.bp r'.bp i hi).trans hx'))
  subst x'
  have hpref : (pref8 d)[i]? = some x := by
    have h := congrArg (fun l : List Slot => l[i]?) (pref8_eq d r.bp)
    rw [List.getElem?_take_of_lt hi] at h
    exact h.symm.trans hx
  have hc := List.all_eq_true.mp (pref8_closed d) x (List.mem_of_getElem? hpref)
  refine ⟨rfl,?_⟩
  apply (Tile.Construction.Family.Select.evenData d).closedB_sound x.2.1 [Sel.s] hc r' r
  change [r.s] = [r'.s]
  rw [hs]

theorem trace_read_getD (r : SelectStationRole) :
    r.trace.row.b = r.word.bits.getD r.column.val false := by
  rw [List.getD_eq_getElem _ _ r.column.isLt]
  exact r.trace.read_eq

/-- At a shared anchored position before SA, even read-zero full physical tiles agree.
Written bits and target states remain unrestricted. -/
theorem preSA_tile_eq (c : ReceiverContext code) (a b : SelectStationRole)
    (ha : ScriptRole hcode hseed c a) (hb : ScriptRole hcode hseed c b)
    (hpos : a.position = b.position) (hsource : a.trace.row.s = b.trace.row.s)
    (hread : a.trace.row.b = false) (hslot : a.slot.val < 8) : a.tile = b.tile := by
  obtain ⟨hcol,hloc⟩ := anchored_position_eq c a b ha hb hpos
  have hside : a.side = b.side := ha.2.1.trans hb.2.1.symm
  have hread' : b.trace.row.b = false := by
    have hreads : a.trace.row.b = b.trace.row.b := by
      rw [trace_read_getD a,trace_read_getD b]
      have haw := congrArg (fun w : Tile.Construction.Passes.Out.OutgoingSource.WordVersion =>
          w.bits.getD a.column.val false) ha.1
      have hbw := congrArg (fun w : Tile.Construction.Passes.Out.OutgoingSource.WordVersion =>
          w.bits.getD b.column.val false) hb.1
      exact haw.trans ((congrArg (fun k => c.selectWord.bits.getD k false) hcol).trans hbw.symm)
    exact hreads.symm.trans hread
  have hDa : Tile.Construction.Passes.Out.OutgoingSource.cbpData a.side a.odd =
      Tile.Construction.Family.Select.evenData a.side := by
    rw [ha.2.2.1]; rfl
  have hDb : Tile.Construction.Passes.Out.OutgoingSource.cbpData b.side b.odd =
      Tile.Construction.Family.Select.evenData a.side := by
    rw [hb.2.2.1,← hside]; rfl
  have hga : ((Tile.Construction.Family.Select.evenData a.side).slots false
      a.trace.row.bp)[a.slot.val]? =
      some a.station.sourceSlot := by
    have h : ((Tile.Construction.Passes.Out.OutgoingSource.cbpData a.side a.odd).slots
        a.trace.row.b a.trace.row.bp)[a.slot.val]? = some a.station.sourceSlot :=
      List.getElem?_eq_getElem a.slot.isLt
    simpa only [hDa,hread] using h
  have hgb : ((Tile.Construction.Family.Select.evenData a.side).slots false
      b.trace.row.bp)[b.slot.val]? =
      some b.station.sourceSlot := by
    have h : ((Tile.Construction.Passes.Out.OutgoingSource.cbpData b.side b.odd).slots
        b.trace.row.b b.trace.row.bp)[b.slot.val]? = some b.station.sourceSlot :=
      List.getElem?_eq_getElem b.slot.isLt
    simpa only [hDb,hread'] using h
  have hmatch : ((Tile.Construction.Family.Select.evenData a.side).slots false
      b.trace.row.bp)[a.slot.val]? =
      some a.station.sourceSlot := (pref8_get a.side a.trace.row.bp b.trace.row.bp _
          hslot).symm.trans hga
  have hn : (((Tile.Construction.Family.Select.evenData a.side).slots false b.trace.row.bp).map
      Prod.fst).Nodup :=
    Tile.Construction.Select.BondGraph.shape_pos_nodup a.side false b.trace.row.bp
  have hi : a.slot.val < (((Tile.Construction.Family.Select.evenData a.side).slots false
      b.trace.row.bp).map Prod.fst).length := by
    simpa only [List.length_map] using (List.getElem?_eq_some_iff.mp hmatch).1
  have hidx : a.slot.val = b.slot.val := by
    apply (List.getElem?_inj hi hn).mp
    rw [List.getElem?_map,hmatch,List.getElem?_map,hgb]
    exact congrArg some hloc
  rw [← hidx] at hgb
  have hraw := (preSA_symbolic a.side a.trace.row b.trace.row hsource
    a.slot.val hslot a.station.sourceSlot b.station.sourceSlot hga hgb).2
  have hraw' : a.station.rawTile = b.station.rawTile := by
    unfold Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.rawTile
    change (Tile.Construction.Passes.Out.OutgoingSource.cbpData a.side a.odd).tile
        a.station.sourceSlot.2.1 a.trace.row =
      (Tile.Construction.Passes.Out.OutgoingSource.cbpData b.side b.odd).tile
          b.station.sourceSlot.2.1 b.trace.row
    rw [hDa,hDb]
    exact hraw
  unfold SelectStationRole.tile Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.fullTile
    Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.sourceTile
  change Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
      a.side)
      (GlueLift.liftTile (fun l => Tile.Construction.Family.SelectSpelling.spell a.side (a.odd,l))
          a.station.rawTile) =
    Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex b.side)
      (GlueLift.liftTile (fun l => Tile.Construction.Family.SelectSpelling.spell b.side (b.odd,l))
          b.station.rawTile)
  rw [ha.2.2.1,hb.2.2.1,hside,hraw']

/-- A shared anchored position in the same complete row has the same full tile. -/
theorem sameRow_tile_eq (c : ReceiverContext code) (a b : SelectStationRole)
    (ha : ScriptRole hcode hseed c a) (hb : ScriptRole hcode hseed c b)
    (hpos : a.position = b.position) (hrow : a.trace.row = b.trace.row) :
    a.tile = b.tile := by
  obtain ⟨hcol,hloc⟩ := anchored_position_eq c a b ha hb hpos
  have hside : a.side = b.side := ha.2.1.trans hb.2.1.symm
  have hDa : Tile.Construction.Passes.Out.OutgoingSource.cbpData a.side a.odd =
      Tile.Construction.Family.Select.evenData a.side := by
    rw [ha.2.2.1]; rfl
  have hDb : Tile.Construction.Passes.Out.OutgoingSource.cbpData b.side b.odd =
      Tile.Construction.Family.Select.evenData a.side := by
    rw [hb.2.2.1,← hside]; rfl
  have hga : ((Tile.Construction.Family.Select.evenData a.side).slots a.trace.row.b
      a.trace.row.bp)[a.slot.val]? =
      some a.station.sourceSlot := by
    have h : ((Tile.Construction.Passes.Out.OutgoingSource.cbpData a.side a.odd).slots
        a.trace.row.b a.trace.row.bp)[a.slot.val]? = some a.station.sourceSlot :=
      List.getElem?_eq_getElem a.slot.isLt
    simpa only [hDa] using h
  have hgb : ((Tile.Construction.Family.Select.evenData a.side).slots a.trace.row.b
      a.trace.row.bp)[b.slot.val]? =
      some b.station.sourceSlot := by
    have h : ((Tile.Construction.Passes.Out.OutgoingSource.cbpData b.side b.odd).slots
        b.trace.row.b b.trace.row.bp)[b.slot.val]? = some b.station.sourceSlot :=
      List.getElem?_eq_getElem b.slot.isLt
    simpa only [hDb,← hrow] using h
  have hn : (((Tile.Construction.Family.Select.evenData a.side).slots a.trace.row.b
      a.trace.row.bp).map Prod.fst).Nodup :=
    Tile.Construction.Select.BondGraph.shape_pos_nodup a.side a.trace.row.b a.trace.row.bp
  have hi : a.slot.val < (((Tile.Construction.Family.Select.evenData a.side).slots
      a.trace.row.b a.trace.row.bp).map Prod.fst).length := by
    simpa only [List.length_map] using (List.getElem?_eq_some_iff.mp hga).1
  have hidx : a.slot.val = b.slot.val := by
    apply (List.getElem?_inj hi hn).mp
    rw [List.getElem?_map,hga,List.getElem?_map,hgb]
    exact congrArg some hloc
  have hslot : a.station.sourceSlot = b.station.sourceSlot := by
    apply Option.some.inj
    exact hga.symm.trans (by rw [hidx]; exact hgb)
  have hraw : a.station.rawTile = b.station.rawTile := by
    unfold Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.rawTile
    change (Tile.Construction.Passes.Out.OutgoingSource.cbpData a.side a.odd).tile
        a.station.sourceSlot.2.1 a.trace.row =
      (Tile.Construction.Passes.Out.OutgoingSource.cbpData b.side b.odd).tile
          b.station.sourceSlot.2.1 b.trace.row
    rw [hDa,hDb,hrow,hslot]
  unfold SelectStationRole.tile Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.fullTile
    Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.sourceTile
  change Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
      a.side)
      (GlueLift.liftTile (fun l => Tile.Construction.Family.SelectSpelling.spell a.side (a.odd,l))
          a.station.rawTile) =
    Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex b.side)
      (GlueLift.liftTile (fun l => Tile.Construction.Family.SelectSpelling.spell b.side (b.odd,l))
          b.station.rawTile)
  rw [ha.2.2.1,hb.2.2.1,hside,hraw]

end

end Tile.Construction.Select.PrefixGeometry



end

-- source: Tile.Construction.Return.Take
section

set_option autoImplicit false

namespace Tile.Construction.Return.Take

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Invariant.ParentPresent Tile.Construction.Invariant.SourceAncestry

open Tile.Construction.Select.PrefixEffect (EffectPath OutputPath namedTakeB)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

theorem outputPath_unique {D : Tile.Construction.Select.Select.Data} (hW : D.WF) :
    ∀ {s : Nat} {input out : List Bool} {t : Nat}, OutputPath D s input out t →
      ∀ {out' : List Bool} {t' : Nat}, OutputPath D s input out' t' → out = out' → t = t' := by
  intro s input out t h
  induction h with
  | nil s => intro out' t' h' _; cases h'; rfl
  | cons s b bs out t r hr hs hb hk h ih =>
    intro out' t' h' hout
    cases h' with
    | cons _ _ _ out₂ _ r' hr' hs' hb' hk' h₂ =>
      have hbp : r'.bp = r.bp := ((List.cons.inj hout).1).symm
      have heq := Tile.Construction.Select.Select.Data.row_eq_of_opts _ hW.optsFun_prop r r' hr hr'
        (hs'.trans hs.symm) (hb'.trans hb.symm) hbp
      subst heq
      exact ih h₂ (List.cons.inj hout).2

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history}

theorem cbpData_even {side : Fin 4} {odd : Bool} (h : odd = false) :
    Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd =
        Tile.Construction.Family.Select.evenData side := by
  rw [h]; rfl

/-- The choice slot 8 of an even read-zero row. -/
theorem slot_eight (side : Fin 4) (odd b bp : Bool) (ho : odd = false) (hb : b = false) :
    ((Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).slots b bp)[8]? =
      some ((Tile.Construction.Select.Select.pos 0 (-1) 0,
        Tile.Construction.Native.SelectClassifier.commitKind side false bp,
        Tile.Construction.Select.Select.Mode.choice) : Tile.Construction.Select.Select.Slot) := by
  subst ho; subst hb
  exact Tile.Construction.Native.SelectClassifier.even_commit_getElem side bp

end

end Tile.Construction.Return.Take



end

-- source: Tile.Construction.Select.NoTakeOutput
section

set_option autoImplicit false

namespace Tile.Construction.Select.NoTakeOutput

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Passes.Out.CarriedWord Tile.Construction.Select.Select

open Tile.Construction.Select.PrefixEffect Tile.Construction.Take.PrimeRecognition

open Tile.Construction.Encoding.SelectionAutomaton (Act)

/-- With functional options, fixed input and output determine the annotated events
and the final control as well as the entire row sequence. -/
theorem effectPath_unique {D : Data} (hW : D.WF) (event : Nat → Bool → Bool → Nat → Bool) :
    ∀ {s : Nat} {input out events : List Bool} {t : Nat},
      EffectPath D event s input out events t →
      ∀ {out' events' : List Bool} {t' : Nat},
        EffectPath D event s input out' events' t' → out = out' → events = events' ∧ t = t' := by
  intro s input out events t h
  induction h with
  | nil s => intro out' events' t' h' hout; cases h'; exact ⟨rfl,rfl⟩
  | cons s b bs out events t r hr hs hb hk h ih =>
    intro out' events' t' h' hout
    cases h' with
    | cons _ _ _ out₂ events₂ _ r' hr' hs' hb' hk' h₂ =>
      have hbp : r'.bp = r.bp := ((List.cons.inj hout).1).symm
      have heq := Data.row_eq_of_opts _ hW.optsFun_prop r r' hr hr'
        (hs'.trans hs.symm) (hb'.trans hb.symm) hbp
      subst r'
      obtain ⟨hev,ht⟩ := ih h₂ (List.cons.inj hout).2
      exact ⟨congrArg (List.cons (event s b r.bp r.t)) hev,ht⟩

/-- Legal steps without a semantic TAKE have the same output and successor state. -/
theorem step_plain_unique
    (q : SState) (s : Sym) (a a' : Act) (u u' : Sym) (r r' : SState)
    (h : selectStep (fun _ => a) q s = some (u,r))
    (h' : selectStep (fun _ => a') q s = some (u',r'))
    (ha : semanticTake (sig q) s a = false)
    (ha' : semanticTake (sig q) s a' = false) : u = u' ∧ r = r' := by
  cases s
  case flag m em tb =>
    rcases q with ⟨b0,live,first,ord,taken⟩
    cases live <;> cases taken <;> cases m <;> cases a <;> cases a' <;>
      simp_all [selectStep, selMark, semanticTake, sig, isTake]
  all_goals simp_all [selectStep]

/-- The first four encoded output bits are independent of the chosen legal action. -/
theorem step_four_unique
    (q : SState) (s : Sym) (a a' : Act) (u u' : Sym) (r r' : SState)
    (h : selectStep (fun _ => a) q s = some (u,r))
    (h' : selectStep (fun _ => a') q s = some (u',r')) :
    (encF u).take 4 = (encF u').take 4 := by
  cases s
  case flag m em tb =>
    rcases q with ⟨b0,live,first,ord,taken⟩
    cases live <;> cases taken <;> cases m <;> cases a <;> cases a' <;>
      simp_all [selectStep, selMark, encF, enc] <;>
      rcases h with ⟨rfl,rfl⟩ <;> rcases h' with ⟨rfl,rfl⟩ <;> simp [encF,enc]
  all_goals simp_all [selectStep]

/-- Observing the fifth event as false excludes the semantic TAKE. -/
theorem zero_event_means_plain
    (q : SState) (s : Sym) (a : Act) (k : Nat) (hk : 5 ≤ k)
    (hz : ∀ e ∈ expectedEvents (sig q) s a k, e = false) :
    semanticTake (sig q) s a = false := by
  apply hz
  unfold expectedEvents
  apply List.mem_map.mpr
  refine ⟨4, List.mem_range.mpr (by omega), ?_⟩
  simp

/-- Any two equally long event-free cuts of one symbol emit identical output. -/
theorem step_zero_output_unique
    (q : SState) (s : Sym) (a a' : Act) (u u' : Sym) (r r' : SState) (k : Nat)
    (h : selectStep (fun _ => a) q s = some (u,r))
    (h' : selectStep (fun _ => a') q s = some (u',r'))
    (hz : ∀ e ∈ expectedEvents (sig q) s a k, e = false)
    (hz' : ∀ e ∈ expectedEvents (sig q) s a' k, e = false) :
    (encF u).take k = (encF u').take k := by
  by_cases hk : k ≤ 4
  · have h4 := step_four_unique q s a a' u u' r r' h h'
    calc
      (encF u).take k = ((encF u).take 4).take k := by
        simp only [List.take_take, Nat.min_eq_left hk]
      _ = ((encF u').take 4).take k := congrArg (fun x : List Bool => x.take k) h4
      _ = (encF u').take k := by simp only [List.take_take, Nat.min_eq_left hk]
  · obtain ⟨heq,-⟩ := step_plain_unique q s a a' u u' r r' h h'
      (zero_event_means_plain q s a k (by omega) hz)
      (zero_event_means_plain q s a' k (by omega) hz')
    rw [heq]

/-- Every symbol has at least five encoded bits. -/
theorem encF_five (s : Sym) : 5 ≤ (encF s).length := by
  cases s <;> simp [encF, enc]

/-- Semantic prefixes preserve the observed input length in both retained histories. -/
theorem semanticPrefix_lengths {q : SState} {word : List Sym}
    {input out events : List Bool} (h : SemanticPrefix q word input out events) :
    out.length = input.length ∧ events.length = input.length := by
  induction h with
  | cut q s rest a s' q' k hk step =>
    have he := step_encoding_length q s s' a q' step
    simp only [List.length_take, List.length_map, List.length_range,
      expectedEvents, he, Nat.min_eq_left hk, and_self]
  | next q s rest a s' q' input out events step tail ih =>
    have he := step_encoding_length q s s' a q' step
    simp only [List.length_append, expectedEvents, List.length_map, List.length_range,
      he, ih.1, ih.2, and_self]
  | terminal q k hk =>
    simp only [List.length_take, List.length_replicate, Nat.min_eq_left hk, and_self]

/-- Event-free semantic prefixes of one word with equal observed lengths have equal output.
Using lengths avoids imposing any uniqueness requirement on partial-step semantic states. -/
theorem semanticPrefix_zero_output_unique_length
    {q : SState} {word : List Sym} {input₁ input₂ out₁ out₂ ev₁ ev₂ : List Bool}
    (h₁ : SemanticPrefix q word input₁ out₁ ev₁)
    (h₂ : SemanticPrefix q word input₂ out₂ ev₂)
    (hlen : input₁.length = input₂.length)
    (z₁ : ∀ e ∈ ev₁, e = false) (z₂ : ∀ e ∈ ev₂, e = false) :
    out₁ = out₂ := by
  induction h₁ generalizing input₂ out₂ ev₂ with
  | cut q s rest a u r k hk step =>
    cases h₂ with
    | cut _ _ _ a' u' r' k' hk' step' =>
      have he : k = k' := by
        simpa only [List.length_take, Nat.min_eq_left hk, Nat.min_eq_left hk'] using hlen
      subst k'
      exact step_zero_output_unique q s a a' u u' r r' k step step' z₁ z₂
    | next _ _ _ a' u' r' input out events step' tail =>
      have hkfull : k = (encF s).length := by
        simp only [List.length_take, Nat.min_eq_left hk, List.length_append] at hlen
        omega
      have hi0 : input.length = 0 := by
        simp only [List.length_take, Nat.min_eq_left hk, List.length_append] at hlen
        omega
      have ho0 : out = [] := List.length_eq_zero_iff.mp
        ((semanticPrefix_lengths tail).1.trans hi0)
      have zhead : ∀ e ∈ expectedEvents (sig q) s a' k, e = false := by
        intro e he
        rw [hkfull] at he
        exact z₂ e (List.mem_append_left _ he)
      have he := step_zero_output_unique q s a a' u u' r r' k step step' z₁ zhead
      have hu' := step_encoding_length q s u' a' r' step'
      have hright : (encF u').take k = encF u' := by
        rw [hkfull, ← hu', List.take_length]
      rw [hright] at he
      simpa only [ho0, List.append_nil] using he
    | terminal _ k' hk' =>
      have he : k = k' := by
        simpa only [List.length_take, Nat.min_eq_left hk, Nat.min_eq_left hk'] using hlen
      have hu : u = Sym.E := by
        have hh := step
        simp only [selectStep, Option.some.injEq, Prod.mk.injEq] at hh
        exact hh.1.symm
      subst u
      rw [he]
  | next q s rest a u r input out events step tail ih =>
    have zhead : ∀ e ∈ expectedEvents (sig q) s a (encF s).length, e = false :=
      fun e he => z₁ e (List.mem_append_left _ he)
    have ztail : ∀ e ∈ events, e = false := fun e he => z₁ e (List.mem_append_right _ he)
    cases h₂ with
    | cut _ _ _ a' u' r' k hk step' =>
      have hkfull : k = (encF s).length := by
        simp only [List.length_take, Nat.min_eq_left hk, List.length_append] at hlen
        omega
      have hi0 : input.length = 0 := by
        simp only [List.length_take, Nat.min_eq_left hk, List.length_append] at hlen
        omega
      have ho0 : out = [] := List.length_eq_zero_iff.mp
        ((semanticPrefix_lengths tail).1.trans hi0)
      have he := step_zero_output_unique q s a a' u u' r r' k step step'
        (by simpa only [hkfull] using zhead) z₂
      have hu := step_encoding_length q s u a r step
      have hleft : (encF u).take k = encF u := by
        rw [hkfull, ← hu, List.take_length]
      rw [hleft] at he
      simpa only [ho0, List.append_nil] using he
    | next _ _ _ a' u' r' input' out' events' step' tail' =>
      have zhead' : ∀ e ∈ expectedEvents (sig q) s a' (encF s).length, e = false :=
        fun e he => z₂ e (List.mem_append_left _ he)
      obtain ⟨hu,hr⟩ := step_plain_unique q s a a' u u' r r' step step'
        (zero_event_means_plain q s a _ (encF_five s) zhead)
        (zero_event_means_plain q s a' _ (encF_five s) zhead')
      subst u'
      subst r'
      have htlen : input.length = input'.length := by
        simpa only [List.length_append, Nat.add_left_cancel_iff] using hlen
      rw [ih tail' htlen ztail (fun e he => z₂ e (List.mem_append_right _ he))]
    | terminal _ k hk =>
      cases tail
  | terminal q k hk =>
    cases h₂ with
    | cut _ _ _ a' u' r' k' hk' step' =>
      have he : k = k' := by
        simpa only [List.length_take, Nat.min_eq_left hk, Nat.min_eq_left hk'] using hlen
      have hu : u' = Sym.E := by
        have hh := step'
        simp only [selectStep, Option.some.injEq, Prod.mk.injEq] at hh
        exact hh.1.symm
      subst u'
      rw [he]
    | next _ _ _ _ _ _ _ _ _ _ tail' => cases tail'
    | terminal _ k' hk' =>
      have he : k = k' := by
        simpa only [List.length_take, Nat.min_eq_left hk, Nat.min_eq_left hk'] using hlen
      rw [he]

/-- Same-input event-free semantic prefixes have identical complete output. -/
theorem semanticPrefix_zero_output_unique
    {q : SState} {word : List Sym} {input out₁ out₂ ev₁ ev₂ : List Bool}
    (h₁ : SemanticPrefix q word input out₁ ev₁)
    (h₂ : SemanticPrefix q word input out₂ ev₂)
    (z₁ : ∀ e ∈ ev₁, e = false) (z₂ : ∀ e ∈ ev₂, e = false) : out₁ = out₂ :=
  semanticPrefix_zero_output_unique_length h₁ h₂ rfl z₁ z₂

/-- A step whose successor is still untaken cannot have emitted a semantic TAKE. -/
theorem step_plain_of_next_untaken
    (q : SState) (s : Sym) (a : Act) (u : Sym) (r : SState)
    (h : selectStep (fun _ => a) q s = some (u,r))
    (hr : r.taken.isSome = false) : semanticTake (sig q) s a = false := by
  cases s
  case flag m em tb =>
    rcases q with ⟨b0,live,first,ord,taken⟩
    cases live <;> cases taken <;> cases m <;> cases a <;>
      simp_all [selectStep, selMark, semanticTake, sig, isTake] <;>
      rcases h with ⟨rfl,rfl⟩ <;> simp_all
  all_goals simp only [semanticTake, Bool.and_false]

/-- The event list of a semantic TAKE consists of a plain prefix and its one final event. -/
theorem semanticTakePrefix_plain {q : SState} {word : List Sym}
    {input out events : List Bool} (h : SemanticTakePrefix q word input out events) :
    ∃ plain, events = plain ++ [true] ∧ ∀ e ∈ plain, e = false := by
  induction h with
  | here q s rest a u r hk step ht =>
    refine ⟨[false,false,false,false], ?_, ?_⟩
    · simp only [expectedEvents, ht]
      rfl
    · intro e he
      simpa only [List.mem_cons, List.not_mem_nil, or_false, or_self] using he
  | next q s rest a u r input out events step tail ih =>
    obtain ⟨plain,he,hplain⟩ := ih
    have hfalse := step_plain_of_next_untaken q s a u r step
        (Tile.Construction.Take.Sites.stp_untaken tail)
    refine ⟨expectedEvents (sig q) s a (encF s).length ++ plain, ?_, ?_⟩
    · rw [he, List.append_assoc]
    · intro e he
      rcases List.mem_append.mp he with he | he
      · obtain ⟨i,hi,hie⟩ := List.mem_map.mp he
        simpa only [hfalse, Bool.and_false] using hie.symm
      · exact hplain e he

/-- Canonical installed TAKE recognition retains the unique final event and every plain prefix
event, including when several semantic presentations of the same word exist. -/
theorem canonicalTakePrefix_plain
    {code : CanonicalTargetCode 2} {hcode : code.Valid} {W : Nat} {v : List Bool}
    {p : Nat} {s : Fin 4} {input out events : List Bool}
    (h : CanonicalTakePrefix code hcode W v p s input out events) :
    ∃ plain, events = plain ++ [true] ∧ ∀ e ∈ plain, e = false := by
  obtain ⟨dig,cb,probe,hfr,hw,hv,ht⟩ := h
  cases ht with
  | header input out events tail =>
    obtain ⟨plain,he,hplain⟩ := semanticTakePrefix_plain tail
    refine ⟨false :: plain, ?_, ?_⟩
    · rw [he]; rfl
    · intro e he
      rcases List.mem_cons.mp he with rfl | he
      · rfl
      · exact hplain e he

/-- The complete option path before an encoded semantic TAKE has only plain events. -/
theorem take_trace_events_false
    {code : CanonicalTargetCode 2} {hcode : code.Valid}
    (take : Tile.Construction.Prefix.Source.SelectStationRole) (hodd : take.odd = false)
    (htake : take.IsTake) (d : Fin 4) (hside : take.side =
        Tile.Construction.Seed.MacroSeedLane.sideIdx d)
    (W p : Nat) (s : Fin 4)
    (hEnc : Tile.Construction.Select.Payload.Encodes code hcode W take.word.bits p s) :
    ∃ events, EffectPath (Tile.Construction.Passes.Out.OutgoingSource.cbpData take.side take.odd)
        namedTakeB
      3 (take.word.bits.take take.column.val) take.trace.writtenPrefix events take.trace.state ∧
      ∀ e ∈ events, e = false := by
  obtain ⟨events,hev⟩ := effectPath_of_outputPath namedTakeB take.trace.path
  have hD : Tile.Construction.Passes.Out.OutgoingSource.cbpData take.side take.odd =
      Tile.Construction.Family.Select.evenData (Tile.Construction.Seed.MacroSeedLane.sideIdx
          d) := by rw [hodd,hside]; rfl
  have hrow : take.trace.row ∈ (Tile.Construction.Family.Select.evenData
      (Tile.Construction.Seed.MacroSeedLane.sideIdx d)).rows := by
    rw [← hD]; exact take.trace.row_mem
  have hbit : take.word.bits[take.column.val]? = some take.trace.row.b := by
    rw [List.getElem?_eq_getElem take.column.isLt, take.trace.read_eq]
  have hk := Tile.Construction.Invariant.StationTake.take_source_keyed take.side take.odd
      take.trace.row.s
    take.trace.row.b take.trace.row.bp take.trace.row.t htake.2
  rw [hD] at hk
  have hp : EffectPath (Tile.Construction.Family.Select.evenData
      (Tile.Construction.Seed.MacroSeedLane.sideIdx d)) namedTakeB
      3 (take.word.bits.take take.column.val) take.trace.writtenPrefix events take.trace.row.s := by
    rw [take.trace.source_eq, ← hD]; exact hev
  have ht := (canonical_current_iff_named code hcode d W take.word.bits p s hEnc
    take.column.val take.trace.row hrow hbit hk take.trace.writtenPrefix events hp).mpr htake.2
  obtain ⟨plain,hplain,hzero⟩ := canonicalTakePrefix_plain ht
  have he : events = plain := (List.append_inj' hplain rfl).1
  refine ⟨events,hev,?_⟩
  simpa only [he] using hzero

/-- The SELECT header preserves uniqueness of event-free body output. -/
theorem hsel_zero_output_unique
    {body : List Sym} {input out₁ out₂ ev₁ ev₂ : List Bool}
    (h₁ : HselSemanticPrefix body input out₁ ev₁)
    (h₂ : HselSemanticPrefix body input out₂ ev₂)
    (z₁ : ∀ e ∈ ev₁, e = false) (z₂ : ∀ e ∈ ev₂, e = false) : out₁ = out₂ := by
  cases h₁ with
  | empty => cases h₂; rfl
  | header input₁ out₁' ev₁' tail₁ =>
    cases h₂ with
    | header input₂ out₂' ev₂' tail₂ =>
      congr 1
      exact semanticPrefix_zero_output_unique tail₁ tail₂
        (fun e he => z₁ e (List.mem_cons_of_mem false he))
        (fun e he => z₂ e (List.mem_cons_of_mem false he))

/-- Every pair of installed event-free prefixes of the same encoded SELECT word
has identical emitted output and final numeric control. -/
theorem even_eventfree_output_unique
    {code : CanonicalTargetCode 2} (hcode : code.Valid)
    (side : Fin 4) (W : Nat) (v : List Bool) (p : Nat) (s : Fin 4)
    (hEnc : Tile.Construction.Select.Payload.Encodes code hcode W v p s)
    {input out₁ out₂ ev₁ ev₂ : List Bool} {t₁ t₂ : Nat}
    (hpre : input <+: v)
    (h₁ : EffectPath (Tile.Construction.Family.Select.evenData side) namedTakeB 3 input out₁ ev₁ t₁)
    (h₂ : EffectPath (Tile.Construction.Family.Select.evenData side) namedTakeB 3 input out₂ ev₂ t₂)
    (z₁ : ∀ e ∈ ev₁, e = false) (z₂ : ∀ e ∈ ev₂, e = false) :
    out₁ = out₂ ∧ t₁ = t₂ := by
  obtain ⟨_, dig, cb, probe, hfr, hw, hv⟩ := hEnc
  let cc := Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig cb probe
  let body := rowF cc (selInMarks (p,s))
  have hv' : v = true :: (body ++ [Sym.E]).flatMap encF := by
    rw [hv, Tile.Construction.Select.Payload.rowWord, render_eq_rowF]
    rfl
  have hword : input <+: true :: (body ++ [Sym.E]).flatMap encF := by
    rw [← hv']; exact hpre
  obtain ⟨hph,hfin⟩ := render_phRun cc hfr (selInMarks (p,s)) rfl
  have halpha := rowF_sel cc (p,s)
  have hfact := prefixEffectFact_even side
  have hs₁ := hsel_prefix_effect (Tile.Construction.Family.Select.evenData side) (evenCode side) 3
      hfact
    body halpha hph hfin input out₁ ev₁ t₁ hword h₁
  have hs₂ := hsel_prefix_effect (Tile.Construction.Family.Select.evenData side) (evenCode side) 3
      hfact
    body halpha hph hfin input out₂ ev₂ t₂ hword h₂
  have hout := hsel_zero_output_unique hs₁ hs₂ z₁ z₂
  exact ⟨hout, Tile.Construction.Return.Take.outputPath_unique
    (Tile.Construction.Select.ExitTake.evenData_wf side) h₁.output h₂.output hout⟩

end Tile.Construction.Select.NoTakeOutput



end

-- source: Tile.Construction.Transport.SenderPrime
section

set_option autoImplicit false

namespace Tile.Construction.Transport.SenderPrime

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Passes.Out.CarriedWord (Content Marks render stage selInMarks outMarks outSide digVal pfxMarks sTarget)

open Tile.Construction.Select.SiteIndex (bits)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Invariant.ParentPresent Tile.Construction.Invariant.SourceAncestry

open Tile.Construction.Prefix.DecoderWitness Tile.Construction.Transport.WitnessTransport Tile.Construction.Invariant.ReceiverInput

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (Certificate Valid)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history}

/-- **`CdInputEncoded`** (consumer 2). -/
theorem cdInputEncoded (F : ChainFacts code hcode hseed) :
    Tile.Construction.Take.Decode.CdInputEncoded code hcode hseed := by
  intro st placements run raw ancestry _materials src context index hsrc
  have hinv := inv_all F ancestry src
  rw [hsrc] at hinv
  obtain ⟨-, -, -, -, p, s, -, hEnc, -⟩ := hinv
  exact ⟨p, s, hEnc⟩

end

end Tile.Construction.Transport.SenderPrime



end

-- source: Tile.Construction.Select.PrefixPlain
section

set_option autoImplicit false

namespace Tile.Construction.Select.PrefixPlain

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0

open Tile.Construction.Select.PrefixEffect (EffectPath OutputPath namedTakeB)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2}
  {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- All *completed earlier* columns of a registered, anchored native-even
SELECT station have the plain annotation.  The current row is untouched. -/
theorem station_prefix_events_false_of_noTake
    (noTake : Tile.Construction.Progress.CaseEntry.NoTakeBeforeDecode code hcode hseed)
    {st : (simulator code hcode hseed).State}
    {placements : List (simulator code hcode hseed).Placement}
    {run : (simulator code hcode hseed).PlacementRun
      (simulator code hcode hseed).seedState placements st}
    {raw : RawSkeleton (SourceHistory.finite placements run)}
    (ancestry : AuthenticatedAncestry raw)
    (materials : SourceMaterial.AuthenticatedMaterials ancestry)
    (ctx : ReceiverContext code)
    (hund : (representation code hcode hseed).represented
      Tile.Construction.Encoding.GridLayout.slice st.1 ctx.receiver = none)
    (child : (SourceHistory.finite placements run).NonseedOccurrence)
    (role : SelectStationRole)
    (choice : Option Tile.Construction.Passes.Out.OutgoingSource.EntryRef)
    (hsrc : (ancestry.registration child).source =
      .selectStation role choice)
    (anch : Tile.Construction.Progress.CaseEntry.ScriptRole hcode hseed ctx role) :
    ∃ events,
      EffectPath (Tile.Construction.Passes.Out.OutgoingSource.cbpData role.side role.odd)
        namedTakeB 3 (role.word.bits.take role.column.val)
        role.trace.writtenPrefix events role.trace.state ∧
      ∀ e ∈ events, e = false := by
  classical
  obtain ⟨hword, -, hodd, -⟩ := anch
  set D := Tile.Construction.Passes.Out.OutgoingSource.cbpData role.side role.odd
  have hD : D = Tile.Construction.Family.Select.evenData role.side :=
    Tile.Construction.Return.Take.cbpData_even hodd
  have hW : D.WF := by
    rw [hD]
    exact Tile.Construction.Select.ExitTake.evenData_wf role.side
  set v := role.word.bits
  set L := role.column.val
  obtain ⟨events, hev⟩ :=
    Tile.Construction.Select.PrefixEffect.effectPath_of_outputPath namedTakeB role.trace.path

  -- A true event at *any earlier* column produces a registered SA TAKE.
  have bad_event : ∀ c : Nat, events[c]? = some true → False := by
    intro c hc
    have hclen : c < L := by
      have h1 := (List.getElem?_eq_some_iff.mp hc).1
      have h2 := hev.lengths.2
      rw [List.length_take, Nat.min_eq_left
        (Nat.le_of_lt role.column.isLt)] at h2
      omega
    have hcv : c < v.length := lt_trans hclen role.column.isLt
    have hsplit :
        v.take L = v.take c ++ (v.drop c).take (L - c) := by
      calc
        v.take L = v.take (c + (L-c)) := by
          rw [Nat.add_sub_cancel' (Nat.le_of_lt hclen)]
        _ = v.take c ++ (v.drop c).take (L-c) :=
          List.take_add
    obtain ⟨m, hm⟩ : ∃ m, L-c = m+1 :=
      ⟨L-c-1, by omega⟩
    have hrest :
        (v.drop c).take (L-c) =
          v[c] :: (v.drop (c+1)).take m := by
      rw [List.drop_eq_getElem_cons hcv, hm, List.take_succ_cons]
    have hev' := hev
    rw [hsplit, hrest] at hev'
    obtain ⟨u1, o₁, o₂, e₁, e₂, hout, hevs, h₁, h₂⟩ :=
      Tile.Construction.Take.PrimeRecognition.effectPath_split _ _ _ _ _ _ hev'
    have hl₁ := h₁.lengths
    rw [List.length_take, Nat.min_eq_left
      (Nat.le_of_lt hcv)] at hl₁
    cases h₂ with
    | cons _ _ _ out2 ev2 _ r1 hr1 hs1 hb1 hk1 _ =>
      have hnamed :
          namedTakeB u1 v[c] r1.bp r1.t = true := by
        rw [hevs, List.getElem?_append_right (by omega),
          show c - e₁.length = 0 by omega] at hc
        exact Option.some.inj hc

      -- Unlike return_take, the supplied station IS the descendant:
      -- no return_station and no completed exit are used.
      obtain ⟨anc, r', ch', hanc', hreg', hcol', hlast',
          hw', hs', ho', hf', hpre⟩ :=
        Tile.Construction.Select.Trace.column_ancestor_trace ancestry
          child role choice hsrc c hclen
      have hw : r'.word = role.word := hw'
      have hsd : r'.side = role.side := hs'
      have hod : r'.odd = role.odd := ho'
      have hwplen : r'.trace.writtenPrefix.length = c := by
        rw [Tile.Construction.Select.Trace.writtenPrefix_length, hcol']
      have hdesc : role.trace.writtenPrefix =
          o₁ ++ r1.bp :: out2 := hout
      rw [hdesc] at hpre
      obtain ⟨tl, htl⟩ := hpre
      rw [List.append_assoc, List.singleton_append] at htl
      have hinj := List.append_inj htl (by
        rw [hwplen]
        omega)
      have hwpo : r'.trace.writtenPrefix = o₁ := hinj.1
      have hbp : r'.trace.row.bp = r1.bp :=
        (List.cons.inj hinj.2).1

      -- Both actual prefixes start at 3, read the same input,
      -- write exactly o₁, and hence end in one identical state.
      have hp' : OutputPath D 3 (v.take c)
          r'.trace.writtenPrefix r'.trace.state := by
        have h0 := r'.trace.path
        have hI :
            r'.word.bits.take r'.column.val = v.take c := by
          rw [hcol', hw]
        have hDD :
            Tile.Construction.Passes.Out.OutgoingSource.cbpData r'.side r'.odd = D := by
          rw [hsd, hod]
        rw [hI, hDD] at h0
        exact h0
      have hu1 : u1 = r'.trace.state :=
        Tile.Construction.Return.Take.outputPath_unique
          hW h₁.output hp' hwpo.symm
      have hr'mem : r'.trace.row ∈ D.rows := by
        have h0 := r'.trace.row_mem
        have hDD :
            Tile.Construction.Passes.Out.OutgoingSource.cbpData r'.side r'.odd = D := by
          rw [hsd, hod]
        rw [hDD] at h0
        exact h0
      have hbit : v[c]? = some r'.trace.row.b :=
        Tile.Construction.Select.Trace.read_at (r := r')
          (congrArg Tile.Construction.Passes.Out.OutgoingSource.WordVersion.bits hw) hcol'
      have hbit' : r1.b = r'.trace.row.b := by
        rw [hb1]
        rw [List.getElem?_eq_getElem hcv] at hbit
        exact Option.some.inj hbit
      have hrow : r1 = r'.trace.row :=
        Tile.Construction.Select.Select.Data.row_eq_of_opts _
          hW.optsFun_prop r'.trace.row r1 hr'mem hr1
          (by rw [hs1, hu1, r'.trace.source_eq])
          hbit' hbp.symm
      have htake : namedTakeB r'.trace.row.s
          r'.trace.row.b r'.trace.row.bp r'.trace.row.t = true := by
        have hh : namedTakeB r1.s r1.b r1.bp r1.t = true := by
          rw [hs1, hb1]
          exact hnamed
        rw [← hrow]
        exact hh
      obtain ⟨-, -, -, -, hb0, -, -⟩ :=
        Tile.Construction.Take.PrimeRecognition.namedTake_names _ _ _ _ htake
      have hodd' : r'.odd = false := hod.trans hodd
      have h8len :
          8 < ((Tile.Construction.Passes.Out.OutgoingSource.cbpData
              r'.side r'.odd).slots
              r'.trace.row.b r'.trace.row.bp).length :=
        (List.getElem?_eq_some_iff.mp
          (Tile.Construction.Return.Take.slot_eight _ _ _ _ hodd' hb0)).1
      obtain ⟨a8, r'', c'', hanc8, hreg8, hcol8, hslot8,
          hw8, hs8, ho8, hf8, hwp8, hrow8⟩ :=
        Tile.Construction.Select.Trace.slot_ancestor_trace ancestry
          anc r' ch' hreg' 8 (by omega)
      have hrow'' : r''.trace.row = r'.trace.row :=
        hrow8 hodd' hb0 le_rfl
      have ho'' : r''.odd = false := ho8.trans hodd'
      have hb'' : r''.trace.row.b = false := by
        rw [hrow'']
        exact hb0
      have hmode :
          (((Tile.Construction.Passes.Out.OutgoingSource.cbpData r''.side r''.odd).slots
            r''.trace.row.b r''.trace.row.bp).get
            r''.slot).2.2 = Tile.Construction.Select.Select.Mode.choice := by
        have h := Tile.Construction.Return.Take.slot_eight r''.side
          r''.odd r''.trace.row.b r''.trace.row.bp ho'' hb''
        rw [← hslot8] at h
        rw [List.get_eq_getElem,
          (List.getElem_eq_iff r''.slot.isLt).mpr h]
      have htake8 : r''.IsTake := by
        exact ⟨hmode, by rw [hrow'']; exact htake⟩
      have hdec :=
        noTake st placements run raw ancestry materials
          a8 r'' c'' hreg8 htake8
      have hsend : r''.word.sender = ctx.receiver := by
        rw [hw8, hw, hword]
        rfl
      rw [hsend] at hdec
      exact hdec hund

  refine ⟨events, ?_, ?_⟩
  · change EffectPath D namedTakeB 3 (v.take L)
      role.trace.writtenPrefix events role.trace.state
    exact hev
  · intro e he
    cases e with
    | false => rfl
    | true =>
      obtain ⟨i, hi, hval⟩ := List.getElem_of_mem he
      have ht : events[i]? = some true := by
        rw [List.getElem?_eq_getElem hi]
        exact congrArg some hval
      exact (bad_event i ht).elim

/-- All earlier completed columns of an actual undecoded SELECT station have false events,
with the existing encoded-input producer discharging the TAKE-decodedness contract. -/
theorem station_prefix_events_false
    {st : (simulator code hcode hseed).State}
    {placements : List (simulator code hcode hseed).Placement}
    {run : (simulator code hcode hseed).PlacementRun
      (simulator code hcode hseed).seedState placements st}
    {raw : RawSkeleton (SourceHistory.finite placements run)}
    (ancestry : AuthenticatedAncestry raw)
    (materials : SourceMaterial.AuthenticatedMaterials ancestry)
    (ctx : ReceiverContext code)
    (hund : (representation code hcode hseed).represented
      Tile.Construction.Encoding.GridLayout.slice st.1 ctx.receiver = none)
    (child : (SourceHistory.finite placements run).NonseedOccurrence)
    (role : SelectStationRole)
    (choice : Option Tile.Construction.Passes.Out.OutgoingSource.EntryRef)
    (hsrc : (ancestry.registration child).source =
      .selectStation role choice)
    (anch : Tile.Construction.Progress.CaseEntry.ScriptRole hcode hseed ctx role) :
    ∃ events,
      EffectPath (Tile.Construction.Passes.Out.OutgoingSource.cbpData role.side role.odd)
        namedTakeB 3 (role.word.bits.take role.column.val)
        role.trace.writtenPrefix events role.trace.state ∧
      ∀ e ∈ events, e = false := by
  exact station_prefix_events_false_of_noTake
    (Tile.Construction.Take.Sites.noTakeBeforeDecode_of_encoded code hcode
      (Tile.Construction.Transport.SenderPrime.cdInputEncoded
          (Tile.Construction.Invariant.CleanRoot.chainFacts code hcode hseed)))
    ancestry materials ctx hund child role choice hsrc anch

/-- A currently named-TAKE row can occur in an undecoded receiver only before
its choice station. Its future choice is not treated as an actual birth. -/
theorem station_named_preSA
    {st : (simulator code hcode hseed).State}
    {placements : List (simulator code hcode hseed).Placement}
    {run : (simulator code hcode hseed).PlacementRun
      (simulator code hcode hseed).seedState placements st}
    {raw : RawSkeleton (SourceHistory.finite placements run)}
    (ancestry : AuthenticatedAncestry raw)
    (materials : SourceMaterial.AuthenticatedMaterials ancestry)
    (ctx : ReceiverContext code)
    (hund : (representation code hcode hseed).represented
      Tile.Construction.Encoding.GridLayout.slice st.1 ctx.receiver = none)
    (child : (SourceHistory.finite placements run).NonseedOccurrence)
    (role : SelectStationRole)
    (choice : Option Tile.Construction.Passes.Out.OutgoingSource.EntryRef)
    (hsrc : (ancestry.registration child).source =
      .selectStation role choice)
    (anch : Tile.Construction.Progress.CaseEntry.ScriptRole hcode hseed ctx role)
    (hnamed : namedTakeB role.trace.row.s role.trace.row.b
      role.trace.row.bp role.trace.row.t = true) : role.slot.val < 8 := by
  classical
  have hodd : role.odd = false := anch.2.2.1
  obtain ⟨-, -, -, -, hb0, -, -⟩ := Tile.Construction.Take.PrimeRecognition.namedTake_names _ _ _ _
      hnamed
  by_contra hlt
  have h8 : 8 ≤ role.slot.val := Nat.le_of_not_gt hlt
  obtain ⟨a8,r8,ch8,hanc,hreg8,hcol8,hslot8,hw8,hs8,ho8,hf8,hpre8,hrow8⟩ :=
    Tile.Construction.Select.Trace.slot_ancestor_trace ancestry child role choice hsrc 8 h8
  have hrow : r8.trace.row = role.trace.row := hrow8 hodd hb0 le_rfl
  have hodd8 : r8.odd = false := ho8.trans hodd
  have hb8 : r8.trace.row.b = false := by rw [hrow]; exact hb0
  have hmode : (((Tile.Construction.Passes.Out.OutgoingSource.cbpData r8.side r8.odd).slots
      r8.trace.row.b r8.trace.row.bp).get r8.slot).2.2 =
          Tile.Construction.Select.Select.Mode.choice := by
    have h := Tile.Construction.Return.Take.slot_eight r8.side r8.odd r8.trace.row.b r8.trace.row.bp
        hodd8 hb8
    rw [← hslot8] at h
    rw [List.get_eq_getElem, (List.getElem_eq_iff r8.slot.isLt).mpr h]
  have htake : r8.IsTake := ⟨hmode, by rw [hrow]; exact hnamed⟩
  have hdec := Tile.Construction.Take.Sites.noTakeBeforeDecode_of_encoded code hcode
    (Tile.Construction.Transport.SenderPrime.cdInputEncoded
        (Tile.Construction.Invariant.CleanRoot.chainFacts code hcode hseed))
    st placements run raw ancestry materials a8 r8 ch8 hreg8 htake
  have hsend : r8.word.sender = ctx.receiver := by rw [hw8,anch.1]; rfl
  rw [hsend] at hdec
  exact hdec hund

end

end Tile.Construction.Select.PrefixPlain



end

-- source: Tile.Construction.Progress.CaseEntrySf
section

set_option autoImplicit false

namespace Tile.Construction.Progress.CaseEntrySf

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Encoding.SideEncoder

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Progress.CaseEntry

open Tile.Construction.Progress.CaseHeadNoClaim

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

theorem prefixColumn_bp (role : SelectStationRole) (j : Nat) (hj : j < role.column.val) :
    role.trace.writtenPrefix[j]? = some (prefixColumn role j hj).row.bp :=
  (Classical.choose_spec (prefixColumn_exists role j hj)).2.1

/-- The complete output history is retained, so each column belongs to the same option path. -/
theorem prefixColumn_writtenPrefix (role : SelectStationRole) (j : Nat)
    (hj : j < role.column.val) :
    (prefixColumn role j hj).writtenPrefix = role.trace.writtenPrefix.take j :=
  (Classical.choose_spec (prefixColumn_exists role j hj)).1

/-- Every retained prefix column has a live installed table key. -/
theorem prefixColumn_key_live (role : SelectStationRole) (j : Nat)
    (hj : j < role.column.val) :
    4 ≤ (Tile.Construction.Passes.Out.OutgoingSource.cbpData role.side role.odd).keyOf
      (prefixColumn role j hj).state :=
  (Classical.choose_spec (prefixColumn_exists role j hj)).2.2

theorem rolesThroughTake_scriptRole {c : ReceiverContext code}
    (P : SfPlan (hcode := hcode) (hseed := hseed) c) :
    ∀ r ∈ rolesThroughTake P.take, ScriptRole hcode hseed c r := by
  intro r hr
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨j,hj⟩ := List.mem_flatMap.mp hr
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj.2
    simpa only [ScriptRole, prefixStation] using P.take_role
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
    simpa only [ScriptRole, currentStation] using P.take_role

end

end Tile.Construction.Progress.CaseEntrySf



end

-- source: Tile.Construction.Progress.CaseEntrySfClosed
section

set_option autoImplicit false

namespace Tile.Construction.Progress.CaseEntrySfClosed

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Progress.CaseEntry Tile.Construction.Progress.CaseEntrySf

open Tile.Construction.Select.PrefixEffect Tile.Construction.Select.NoTakeOutput

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- A prefix output path with the retained emitted bits inherits a plain annotation. -/
theorem plain_of_output_prefix {D : Tile.Construction.Select.Select.Data} (hW : D.WF)
    {input out events : List Bool} {t : Nat}
    (whole : EffectPath D namedTakeB 3 input out events t)
    (plain : ∀ e ∈ events, e = false) (j : Nat) (hj : j ≤ input.length)
    {u : Nat} (part : OutputPath D 3 (input.take j) (out.take j) u) :
    ∃ ev, EffectPath D namedTakeB 3 (input.take j) (out.take j) ev u ∧
      ∀ e ∈ ev, e = false := by
  have hsplit := whole
  rw [← List.take_append_drop j input] at hsplit
  obtain ⟨s,o₁,o₂,e₁,e₂,ho,he,h₁,h₂⟩ :=
    Tile.Construction.Take.PrimeRecognition.effectPath_split _ _ _ _ _ _ hsplit
  have hlen : o₁.length = j := by
    rw [h₁.lengths.1, List.length_take, Nat.min_eq_left hj]
  have hout : o₁ = out.take j := by rw [ho, ← hlen, List.take_left]
  have hstate := Tile.Construction.Return.Take.outputPath_unique hW h₁.output part hout
  refine ⟨e₁, ?_, ?_⟩
  · rw [← hout, ← hstate]
    exact h₁
  · intro e hem
    apply plain e
    rw [he]
    exact List.mem_append_left _ hem

/-- Any annotation of that same prefix output path is plain. -/
theorem annotation_plain_of_output_prefix {D : Tile.Construction.Select.Select.Data} (hW : D.WF)
    {input out events : List Bool} {t : Nat}
    (whole : EffectPath D namedTakeB 3 input out events t)
    (plain : ∀ e ∈ events, e = false) (j : Nat) (hj : j ≤ input.length)
    {u : Nat} {ev : List Bool}
    (part : EffectPath D namedTakeB 3 (input.take j) (out.take j) ev u) :
    ∀ e ∈ ev, e = false := by
  obtain ⟨ev',hp,hz⟩ := plain_of_output_prefix hW whole plain j hj part.output
  have he := (effectPath_unique hW namedTakeB part hp rfl).1
  simpa only [he] using hz

/-- An earlier chosen column keeps the TAKE path's complete emitted prefix. -/
theorem prefixColumn_events_false (take : SelectStationRole) (hodd : take.odd = false)
    {events : List Bool}
    (whole : EffectPath (Tile.Construction.Passes.Out.OutgoingSource.cbpData take.side take.odd)
        namedTakeB 3
      (take.word.bits.take take.column.val) take.trace.writtenPrefix events take.trace.state)
    (plain : ∀ e ∈ events, e = false) (j : Nat) (hj : j < take.column.val) :
    ∃ ev, EffectPath (Tile.Construction.Passes.Out.OutgoingSource.cbpData take.side take.odd)
        namedTakeB 3
      (take.word.bits.take j) (prefixColumn take j hj).writtenPrefix ev
      (prefixColumn take j hj).state ∧ ∀ e ∈ ev, e = false := by
  have hW : (Tile.Construction.Passes.Out.OutgoingSource.cbpData take.side take.odd).WF := by
    rw [hodd]; exact Tile.Construction.Select.ExitTake.evenData_wf take.side
  have hjlen : j ≤ (take.word.bits.take take.column.val).length := by
    rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt take.column.isLt)]
    exact Nat.le_of_lt hj
  have part : OutputPath (Tile.Construction.Passes.Out.OutgoingSource.cbpData take.side take.odd) 3
      ((take.word.bits.take take.column.val).take j) (take.trace.writtenPrefix.take j)
      (prefixColumn take j hj).state := by
    simpa only [List.take_take, Nat.min_eq_left (Nat.le_of_lt hj),
      prefixColumn_writtenPrefix] using (prefixColumn take j hj).path
  obtain ⟨ev,hp,hz⟩ := plain_of_output_prefix hW whole plain j hjlen part
  refine ⟨ev,?_,hz⟩
  simpa only [List.take_take, Nat.min_eq_left (Nat.le_of_lt hj),
    prefixColumn_writtenPrefix] using hp

/-- Every prescribed role uses an event-free complete-column path. -/
theorem planned_role_events_false {c : ReceiverContext code}
    (P : SfPlan (hcode := hcode) (hseed := hseed) c)
    (r : SelectStationRole) (hr : r ∈ rolesThroughTake P.take) :
    ∃ ev, EffectPath (Tile.Construction.Passes.Out.OutgoingSource.cbpData r.side r.odd) namedTakeB 3
      (r.word.bits.take r.column.val) r.trace.writtenPrefix ev r.trace.state ∧
      ∀ e ∈ ev, e = false := by
  have hEnc : Tile.Construction.Select.Payload.Encodes code hcode
      (Tile.Construction.Model.Scale.widths code.tiles.length).1
      P.take.word.bits P.p P.s := by
    rw [P.take_role.1]
    exact Tile.Construction.Prefix.q6Run_head_encodes code hcode _ c.original.bits P.p P.s P.hEnc
  obtain ⟨events,whole,plain⟩ := take_trace_events_false P.take P.take_role.2.2.1
    P.take_isTake (2+c.side) (by rw [P.take_role.2.1]; rfl)
    (Tile.Construction.Model.Scale.widths code.tiles.length).1 P.p P.s hEnc
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨j,hj⟩ := List.mem_flatMap.mp hr
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj.2
    simpa only [prefixStation] using
      prefixColumn_events_false P.take P.take_role.2.2.1 whole plain j.val j.isLt
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
    exact ⟨events,whole,plain⟩

/-- Both anchored roles read the same bit when their columns agree. -/
theorem anchored_read_eq (c : ReceiverContext code) (a b : SelectStationRole)
    (ha : ScriptRole hcode hseed c a) (hb : ScriptRole hcode hseed c b)
    (hcol : a.column.val = b.column.val) : a.trace.row.b = b.trace.row.b := by
  have hwords : a.word.bits = b.word.bits :=
    congrArg Tile.Construction.Passes.Out.OutgoingSource.WordVersion.bits (ha.1.trans hb.1.symm)
  have hget : a.word.bits[a.column.val]? = b.word.bits[b.column.val]? :=
    (congrArg (fun w : List Bool => w[a.column.val]?) hwords).trans
      (congrArg (fun i : Nat => b.word.bits[i]?) hcol)
  rw [List.getElem?_eq_getElem a.column.isLt, List.getElem?_eq_getElem b.column.isLt] at hget
  exact a.trace.read_eq.trans ((Option.some.inj hget).trans b.trace.read_eq.symm)

/-- Event-free anchored complete prefixes have the same output and reached control. -/
theorem anchored_plain_controls (c : ReceiverContext code) {p : Nat} {s : Fin 4}
    (hEnc : Tile.Construction.Select.Payload.Encodes code hcode
        (Tile.Construction.Model.Scale.widths code.tiles.length).1
      c.selectWord.bits p s)
    (a b : SelectStationRole) (ha : ScriptRole hcode hseed c a)
    (hb : ScriptRole hcode hseed c b) (hcol : a.column.val = b.column.val)
    {ea eb : List Bool}
    (pa : EffectPath (Tile.Construction.Passes.Out.OutgoingSource.cbpData a.side a.odd) namedTakeB 3
      (a.word.bits.take a.column.val) a.trace.writtenPrefix ea a.trace.state)
    (pb : EffectPath (Tile.Construction.Passes.Out.OutgoingSource.cbpData b.side b.odd) namedTakeB 3
      (b.word.bits.take b.column.val) b.trace.writtenPrefix eb b.trace.state)
    (za : ∀ e ∈ ea, e = false) (zb : ∀ e ∈ eb, e = false) :
    a.trace.writtenPrefix = b.trace.writtenPrefix ∧ a.trace.state = b.trace.state := by
  have pa' : EffectPath (Tile.Construction.Family.Select.evenData c.selectSide) namedTakeB 3
      (c.selectWord.bits.take a.column.val) a.trace.writtenPrefix ea a.trace.state := by
    simpa only [ha.1,ha.2.1,ha.2.2.1,Tile.Construction.Passes.Out.OutgoingSource.cbpData,
        Bool.false_eq_true, if_false] using pa
  have pb' : EffectPath (Tile.Construction.Family.Select.evenData c.selectSide) namedTakeB 3
      (c.selectWord.bits.take a.column.val) b.trace.writtenPrefix eb b.trace.state := by
    simpa only [hb.1,hb.2.1,hb.2.2.1,Tile.Construction.Passes.Out.OutgoingSource.cbpData,
        Bool.false_eq_true, if_false,hcol] using pb
  exact even_eventfree_output_unique hcode c.selectSide
      (Tile.Construction.Model.Scale.widths code.tiles.length).1
    c.selectWord.bits p s hEnc ⟨c.selectWord.bits.drop a.column.val,List.take_append_drop _ _⟩ pa'
        pb' za zb

/-- At an observed plain current option, output uniqueness identifies the whole numeric row. -/
theorem anchored_plain_rows_eq (c : ReceiverContext code) {p : Nat} {s : Fin 4}
    (hEnc : Tile.Construction.Select.Payload.Encodes code hcode
        (Tile.Construction.Model.Scale.widths code.tiles.length).1
      c.selectWord.bits p s)
    (a b : SelectStationRole) (ha : ScriptRole hcode hseed c a)
    (hb : ScriptRole hcode hseed c b) (hcol : a.column.val = b.column.val)
    {ea eb : List Bool}
    (pa : EffectPath (Tile.Construction.Passes.Out.OutgoingSource.cbpData a.side a.odd) namedTakeB 3
      (a.word.bits.take a.column.val) a.trace.writtenPrefix ea a.trace.state)
    (pb : EffectPath (Tile.Construction.Passes.Out.OutgoingSource.cbpData b.side b.odd) namedTakeB 3
      (b.word.bits.take b.column.val) b.trace.writtenPrefix eb b.trace.state)
    (za : ∀ e ∈ ea, e = false) (zb : ∀ e ∈ eb, e = false)
    (hkey : 4 ≤ (Tile.Construction.Passes.Out.OutgoingSource.cbpData b.side b.odd).keyOf
        b.trace.state)
    (hna : namedTakeB a.trace.row.s a.trace.row.b a.trace.row.bp a.trace.row.t = false)
    (hnb : namedTakeB b.trace.row.s b.trace.row.b b.trace.row.bp b.trace.row.t = false) :
    a.trace.row = b.trace.row := by
  obtain ⟨hout,hstate⟩ := anchored_plain_controls c hEnc a b ha hb hcol pa pb za zb
  let D := Tile.Construction.Family.Select.evenData c.selectSide
  have hw : D.WF := Tile.Construction.Select.ExitTake.evenData_wf _
  have hamem : a.trace.row ∈ D.rows := by
    simpa only [ha.2.1,ha.2.2.1,Tile.Construction.Passes.Out.OutgoingSource.cbpData,
        Bool.false_eq_true, if_false,D] using a.trace.row_mem
  have hbmem : b.trace.row ∈ D.rows := by
    simpa only [hb.2.1,hb.2.2.1,Tile.Construction.Passes.Out.OutgoingSource.cbpData,
        Bool.false_eq_true, if_false,D] using b.trace.row_mem
  have hkeyb : 4 ≤ D.keyOf b.trace.state := by
    simpa only [hb.2.1,hb.2.2.1,Tile.Construction.Passes.Out.OutgoingSource.cbpData,
        Bool.false_eq_true, if_false,D] using hkey
  have hkeya : 4 ≤ D.keyOf a.trace.state := by rw [hstate]; exact hkeyb
  have pa' : EffectPath D namedTakeB 3 (c.selectWord.bits.take a.column.val)
      a.trace.writtenPrefix ea a.trace.state := by
    simpa only [ha.1,ha.2.1,ha.2.2.1,Tile.Construction.Passes.Out.OutgoingSource.cbpData,
        Bool.false_eq_true, if_false,D] using pa
  have pb' : EffectPath D namedTakeB 3 (c.selectWord.bits.take a.column.val)
      b.trace.writtenPrefix eb b.trace.state := by
    simpa only [hb.1,hb.2.1,hb.2.2.1,Tile.Construction.Passes.Out.OutgoingSource.cbpData,
        Bool.false_eq_true, if_false,D,hcol] using pb
  have onea : EffectPath D namedTakeB a.trace.state [a.trace.row.b] [a.trace.row.bp]
      [namedTakeB a.trace.state a.trace.row.b a.trace.row.bp a.trace.row.t] a.trace.row.t :=
    .cons _ _ [] [] [] _ a.trace.row hamem a.trace.source_eq rfl hkeya (.nil _)
  have oneb : EffectPath D namedTakeB b.trace.state [b.trace.row.b] [b.trace.row.bp]
      [namedTakeB b.trace.state b.trace.row.b b.trace.row.bp b.trace.row.t] b.trace.row.t :=
    .cons _ _ [] [] [] _ b.trace.row hbmem b.trace.source_eq rfl hkeyb (.nil _)
  have araw : a.word.bits[a.column.val]? = some a.trace.row.b := by
    rw [List.getElem?_eq_getElem a.column.isLt,a.trace.read_eq]
  have braw : b.word.bits[b.column.val]? = some b.trace.row.b := by
    rw [List.getElem?_eq_getElem b.column.isLt,b.trace.read_eq]
  have abit : c.selectWord.bits[a.column.val]? = some a.trace.row.b :=
    (congrArg (fun w : Tile.Construction.Passes.Out.OutgoingSource.WordVersion =>
        w.bits[a.column.val]?) ha.1).symm.trans araw
  have bbit : c.selectWord.bits[a.column.val]? = some b.trace.row.b :=
    (congrArg (fun i : Nat => c.selectWord.bits[i]?) hcol).trans
      ((congrArg (fun w : Tile.Construction.Passes.Out.OutgoingSource.WordVersion =>
          w.bits[b.column.val]?) hb.1).symm.trans braw)
  have hia : c.selectWord.bits.take a.column.val ++ [a.trace.row.b] =
      c.selectWord.bits.take (a.column.val+1) := by
    rw [List.take_add_one,abit]; rfl
  have hib : c.selectWord.bits.take a.column.val ++ [b.trace.row.b] =
      c.selectWord.bits.take (a.column.val+1) := by
    rw [List.take_add_one,bbit]; rfl
  have paa := pa'.append onea
  have pbb := pb'.append oneb
  rw [hia,← a.trace.source_eq,hna] at paa
  rw [hib,← b.trace.source_eq,hnb] at pbb
  have zaa : ∀ e ∈ ea ++ [false], e = false := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact za e he
    · simpa only [List.mem_singleton] using he
  have zbb : ∀ e ∈ eb ++ [false], e = false := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact zb e he
    · simpa only [List.mem_singleton] using he
  have he := (even_eventfree_output_unique hcode c.selectSide
    (Tile.Construction.Model.Scale.widths code.tiles.length).1 c.selectWord.bits p s hEnc
    ⟨c.selectWord.bits.drop (a.column.val+1),List.take_append_drop _ _⟩ paa pbb zaa zbb).1
  have hbp : a.trace.row.bp = b.trace.row.bp :=
    (List.cons.inj (List.append_inj' he rfl).2).1
  exact Tile.Construction.Select.Select.Data.row_eq_of_opts D hw.optsFun_prop b.trace.row
      a.trace.row
    hbmem hamem (a.trace.source_eq.trans (hstate.trans b.trace.source_eq.symm))
    (anchored_read_eq c a b ha hb hcol) hbp

/-- Every completed earlier chosen column has a plain current annotation. -/
theorem prefixColumn_named_false (take : SelectStationRole) (hodd : take.odd = false)
    {events : List Bool}
    (whole : EffectPath (Tile.Construction.Passes.Out.OutgoingSource.cbpData take.side take.odd)
        namedTakeB 3
      (take.word.bits.take take.column.val) take.trace.writtenPrefix events take.trace.state)
    (plain : ∀ e ∈ events, e = false) (j : Nat) (hj : j < take.column.val) :
    namedTakeB (prefixColumn take j hj).row.s (prefixColumn take j hj).row.b
      (prefixColumn take j hj).row.bp (prefixColumn take j hj).row.t = false := by
  let tr := prefixColumn take j hj
  let D := Tile.Construction.Passes.Out.OutgoingSource.cbpData take.side take.odd
  have hW : D.WF := by
    dsimp only [D]
    rw [hodd]
    exact Tile.Construction.Select.ExitTake.evenData_wf _
  obtain ⟨ev,pref,zpref⟩ := prefixColumn_events_false take hodd whole plain j hj
  have one : EffectPath D namedTakeB tr.state [tr.row.b] [tr.row.bp]
      [namedTakeB tr.state tr.row.b tr.row.bp tr.row.t] tr.row.t :=
    .cons _ _ [] [] [] _ tr.row tr.row_mem tr.source_eq rfl
      (prefixColumn_key_live take j hj) (.nil _)
  have ext := pref.append one
  have hbit : take.word.bits[j]? = some tr.row.b := by
    rw [List.getElem?_eq_getElem (lt_trans hj take.column.isLt), tr.read_eq]
  have hinput : (take.word.bits.take take.column.val).take (j+1) =
      take.word.bits.take j ++ [tr.row.b] := by
    rw [List.take_take, Nat.min_eq_left (Nat.succ_le_iff.mpr hj), List.take_add_one,hbit]
    rfl
  have hjout : j < take.trace.writtenPrefix.length := by
    rw [take.trace.path.length,List.length_take,Nat.min_eq_left (Nat.le_of_lt take.column.isLt)]
    exact hj
  have hbp := prefixColumn_bp take j hj
  rw [List.getElem?_eq_getElem hjout] at hbp
  have houtput : take.trace.writtenPrefix.take (j+1) = tr.writtenPrefix ++ [tr.row.bp] := by
    rw [List.take_succ_eq_append_getElem hjout, Option.some.inj hbp,
      ← prefixColumn_writtenPrefix take j hj]
  have ext' : EffectPath D namedTakeB 3
      ((take.word.bits.take take.column.val).take (j+1))
      (take.trace.writtenPrefix.take (j+1))
      (ev ++ [namedTakeB tr.state tr.row.b tr.row.bp tr.row.t]) tr.row.t := by
    rw [hinput,houtput]
    exact ext
  have hjlen : j+1 ≤ (take.word.bits.take take.column.val).length := by
    rw [List.length_take,Nat.min_eq_left (Nat.le_of_lt take.column.isLt)]
    exact Nat.succ_le_iff.mpr hj
  have hz := annotation_plain_of_output_prefix hW whole plain (j+1) hjlen ext'
  have he := hz (namedTakeB tr.state tr.row.b tr.row.bp tr.row.t)
    (List.mem_append_right _ (List.mem_singleton_self _))
  change namedTakeB tr.row.s tr.row.b tr.row.bp tr.row.t = false
  rw [tr.source_eq]
  exact he

/-- The TAKE plan's own complete prefix is event-free. -/
theorem plan_events_false {c : ReceiverContext code}
    (P : SfPlan (hcode := hcode) (hseed := hseed) c) :
    ∃ events, EffectPath (Tile.Construction.Passes.Out.OutgoingSource.cbpData P.take.side
        P.take.odd) namedTakeB 3
      (P.take.word.bits.take P.take.column.val) P.take.trace.writtenPrefix events
      P.take.trace.state ∧ ∀ e ∈ events, e = false := by
  have hEnc : Tile.Construction.Select.Payload.Encodes code hcode
      (Tile.Construction.Model.Scale.widths code.tiles.length).1
      P.take.word.bits P.p P.s := by
    rw [P.take_role.1]
    exact Tile.Construction.Prefix.q6Run_head_encodes code hcode _ c.original.bits P.p P.s P.hEnc
  exact take_trace_events_false P.take P.take_role.2.2.1 P.take_isTake (2+c.side)
    (by rw [P.take_role.2.1]; rfl) (Tile.Construction.Model.Scale.widths code.tiles.length).1 P.p
        P.s hEnc

/-- Each planned role is in an earlier plain column or in the TAKE column itself;
its current table key is live in either case. -/
theorem planned_role_facts {c : ReceiverContext code}
    (P : SfPlan (hcode := hcode) (hseed := hseed) c)
    (r : SelectStationRole) (hr : r ∈ rolesThroughTake P.take) :
    r.column.val ≤ P.take.column.val ∧
    (r.column.val < P.take.column.val →
      namedTakeB r.trace.row.s r.trace.row.b r.trace.row.bp r.trace.row.t = false) ∧
    (r.column.val = P.take.column.val → r.trace.row = P.take.trace.row) ∧
    4 ≤ (Tile.Construction.Passes.Out.OutgoingSource.cbpData r.side r.odd).keyOf r.trace.state := by
  obtain ⟨ev,whole,plain⟩ := plan_events_false P
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨j,hj⟩ := List.mem_flatMap.mp hr
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj.2
    refine ⟨Nat.le_of_lt j.isLt, ?_, ?_, prefixColumn_key_live P.take j.val j.isLt⟩
    · intro _
      exact prefixColumn_named_false P.take P.take_role.2.2.1 whole plain j.val j.isLt
    · intro he
      exact (Nat.ne_of_lt j.isLt he).elim
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
    refine ⟨le_rfl, ?_, fun _ => rfl, ?_⟩
    · intro he
      exact (Nat.lt_irrefl _ he).elim
    · have hk := Tile.Construction.Invariant.StationTake.take_source_keyed P.take.side P.take.odd
        P.take.trace.row.s P.take.trace.row.b P.take.trace.row.bp P.take.trace.row.t
        P.take_isTake.2
      change 4 ≤ (Tile.Construction.Passes.Out.OutgoingSource.cbpData P.take.side P.take.odd).keyOf
          P.take.trace.state
      simpa only [P.take.trace.source_eq] using hk

/-- Actual SELECT material in an undecoded receiver agrees with its prescribed final-binder list. -/
theorem prefixAgreement_sf_proof : PrefixAgreement code hcode hseed
    (S_f (hcode := hcode) (hseed := hseed)) := by
  intro st placements run raw ancestry materials child c hclaim hsel hund
    occurrence actual choice hreg hactual hnotTake prescribed hprescribed hpos
  have hp : Nonempty (SfPlan (hcode := hcode) (hseed := hseed) c) :=
    sfPlanExists st placements run raw ancestry materials child c hclaim hsel hund
  let P := Classical.choice hp
  have hr : prescribed ∈ rolesThroughTake P.take := by
    simpa only [S_f,dif_pos hp] using hprescribed
  have hplanned := rolesThroughTake_scriptRole P prescribed hr
  have hcol := (Tile.Construction.Select.PrefixGeometry.anchored_position_eq c actual prescribed
    hactual hplanned hpos).1
  obtain ⟨ea,pa,za⟩ := Tile.Construction.Select.PrefixPlain.station_prefix_events_false
    ancestry materials c hund occurrence actual choice hreg hactual
  obtain ⟨eb,pb,zb⟩ := planned_role_events_false P prescribed hr
  have hEnc : Tile.Construction.Select.Payload.Encodes code hcode
      (Tile.Construction.Model.Scale.widths code.tiles.length).1
      c.selectWord.bits P.p P.s :=
    Tile.Construction.Prefix.q6Run_head_encodes code hcode _ c.original.bits P.p P.s P.hEnc
  have hstate := (anchored_plain_controls c hEnc actual prescribed hactual hplanned
    hcol pa pb za zb).2
  have hsource : actual.trace.row.s = prescribed.trace.row.s :=
    actual.trace.source_eq.trans (hstate.trans prescribed.trace.source_eq.symm)
  by_cases hnamed : namedTakeB actual.trace.row.s actual.trace.row.b
      actual.trace.row.bp actual.trace.row.t = true
  · obtain ⟨-, -, -, -, hb0, -, -⟩ := Tile.Construction.Take.PrimeRecognition.namedTake_names _ _ _
      _ hnamed
    have hslot := Tile.Construction.Select.PrefixPlain.station_named_preSA ancestry materials c hund
      occurrence actual choice hreg hactual hnamed
    exact Tile.Construction.Select.PrefixGeometry.preSA_tile_eq c actual prescribed hactual hplanned
      hpos hsource hb0 hslot
  · have hfalse : namedTakeB actual.trace.row.s actual.trace.row.b
        actual.trace.row.bp actual.trace.row.t = false := Bool.eq_false_iff.mpr hnamed
    obtain ⟨hle,hprior,hcurrent,hkey⟩ := planned_role_facts P prescribed hr
    by_cases hbefore : prescribed.column.val < P.take.column.val
    · have hrow := anchored_plain_rows_eq c hEnc actual prescribed hactual hplanned hcol
        pa pb za zb hkey hfalse (hprior hbefore)
      exact Tile.Construction.Select.PrefixGeometry.sameRow_tile_eq c actual prescribed hactual
          hplanned hpos hrow
    · have heq : prescribed.column.val = P.take.column.val :=
        le_antisymm hle (Nat.le_of_not_gt hbefore)
      have hrow := hcurrent heq
      have hsourceTake : actual.trace.row.s = P.take.trace.state :=
        hsource.trans ((congrArg Tile.Construction.Select.Select.Row.s hrow).trans
            P.take.trace.source_eq)
      obtain ⟨-, -, -, -, hread, -, -⟩ := Tile.Construction.Take.PrimeRecognition.namedTake_names _
          _ _ _ P.take_isTake.2
      have hreadActual : actual.trace.row.b = false :=
        (anchored_read_eq c actual prescribed hactual hplanned hcol).trans
          ((congrArg Tile.Construction.Select.Select.Row.b hrow).trans hread)
      have hside : actual.side = P.take.side := hactual.2.1.trans P.take_role.2.1.symm
      have hodd : actual.odd = P.take.odd := hactual.2.2.1.trans P.take_role.2.2.1.symm
      have hmem : actual.trace.row ∈ (Tile.Construction.Passes.Out.OutgoingSource.cbpData
          P.take.side P.take.odd).rows := by
        have hD : Tile.Construction.Passes.Out.OutgoingSource.cbpData actual.side actual.odd =
            Tile.Construction.Passes.Out.OutgoingSource.cbpData P.take.side P.take.odd := by
                rw [hside,hodd]
        exact Eq.mp (congrArg (fun D : Tile.Construction.Select.Select.Data => actual.trace.row ∈
            D.rows) hD)
          actual.trace.row_mem
      have hforced := P.take_all_named actual.trace.row hmem hsourceTake hreadActual
      exact (hnamed hforced).elim

end

end Tile.Construction.Progress.CaseEntrySfClosed



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Progress in
open Tile.Construction.Progress.CaseEntrySfClosed in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Blocks in
open Tile.Simulation in
open Tile.Construction.Tower.History in
open Tile.Construction.Prefix.Source in
open Tile.Construction.Progress.CaseEntry in
open Tile.Construction.Progress.CaseEntrySf in
open Tile.Construction.Select.PrefixEffect in
theorem solution :
    ∀ {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1},
    PrefixAgreement code hcode hseed
    (S_f (hcode := hcode) (hseed := hseed)) :=
  @Tile.Construction.Progress.CaseEntrySfClosed.prefixAgreement_sf_proof
end
