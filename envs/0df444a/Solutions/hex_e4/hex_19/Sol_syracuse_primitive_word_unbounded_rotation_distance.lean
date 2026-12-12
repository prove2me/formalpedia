-- Prove2me | solution 1 for syracuse_primitive_word_unbounded_rotation_distance
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-12T07:51:21.644555+00:00
-- url     : https://prove2.me/submissions/79acde5a-d3f8-4b76-a3ab-8355afab537b

import Mathlib
import Definitions.hex_86.hex_45.Def_syracuseOffsetMod
import Theorems.hex_4e.hex_77.Thm_CollatzPade_log_two_log_three_separation
import Theorems.hex_fc.hex_e8.Thm_SubspaceTheorem_p_adic_subspace_theorem

/-!
# A lap of the reduced numerator orbit

The reference cut is any cut with the common small height bound.
Only periodically indexed positive exponents and integer rows enter
the finite estimates.
-/

set_option autoImplicit false

namespace SyracuseRotation

/-- Exact positive rows over a single lap, extended periodically. -/
structure Cycle where
  /-- The period of the word. -/
  p : ℕ
  /-- Positive additive term in the rows. -/
  K : ℕ
  /-- A height bound in bits for the reference cut. -/
  B : ℕ
  /-- Periodic letters. -/
  e : ℕ → ℕ
  /-- Periodic numerators. -/
  X : ℕ → ℕ
  /-- Nonempty lap. -/
  hp : 0 < p
  /-- Positive denominator. -/
  hK : 0 < K
  /-- All exponents are positive. -/
  he : ∀ i, 0 < e i
  /-- Positive numerators. -/
  hx : ∀ i, 0 < X i
  /-- All numerators have the same odd parity. -/
  hodd : ∀ i, X i % 2 ≠ 0
  /-- Periodicity of the exponents. -/
  ep : ∀ i, e (i+p) = e i
  /-- Periodicity of the numerators. -/
  xp : ∀ i, X (i+p) = X i
  /-- Low reference cut. -/
  hlow : X 0 + K ≤ 2^B
  /-- Exact one-row relation. -/
  row : ∀ i, 2^e i * X (i+1) = 3 * X i + K
  /-- Distinctness of numerators at a proper lag. -/
  hneq : ∀ i t, 0 < t → t < p → X i ≠ X (i+t)

namespace Cycle

/-- Changed sources over one lap. -/
def changes (C : Cycle) (t : ℕ) : Finset ℕ :=
  (Finset.range C.p).filter fun i => C.e i ≠ C.e (i+t)

/-- Number of changed letters under a translation. -/
def d (C : Cycle) (t : ℕ) : ℕ := (C.changes t).card

/-- Letter sum of the specified cyclic interval. -/
def clock (C : Cycle) (a L : ℕ) : ℕ :=
  ∑ i ∈ Finset.range L, C.e (a+i)

/-- Order of a translation of the positions. -/
def order (C : Cycle) (t : ℕ) : ℕ := C.p / Nat.gcd t C.p

end Cycle
end SyracuseRotation

/-!
# Two tracks around a complete period

The inputs of block i carry index i+1 and its outputs carry index i.
The states and the offsets include the ternary multiplier for the
part of the lap already traversed backwards.
-/

set_option autoImplicit false

namespace SyracuseQuotient

/-- Paired integer equations with a common affine offset on each block. -/
structure Tracks (r p B : ℕ) where
  /-- Cumulative number of letters from the terminal cut. -/
  N : ℕ → ℕ
  /-- Ternary multiples of the states on the first track. -/
  X : ℕ → ℕ
  /-- Ternary multiples of the states on the second track. -/
  Y : ℕ → ℕ
  /-- First dyadic clock. -/
  u : Fin r → ℕ
  /-- Second dyadic clock. -/
  v : Fin r → ℕ
  /-- Common scaled affine offset. -/
  O : Fin r → ℕ
  /-- Excess of the smaller clock over the length. -/
  w : Fin r → ℕ
  /-- The empty segment. -/
  initial : N 0 = 0
  /-- A full period. -/
  terminal : N r = p
  /-- Successive segments are nested. -/
  ordered : Monotone N
  /-- Nonzero first state. -/
  first : 0 < X 0
  /-- Nonzero second state. -/
  second : 0 < Y 0
  /-- Small origin. -/
  low : X 0 ≤ 2 ^ B
  /-- Forward growth up to the other origin. -/
  rise : Y 0 * 2 ^ p ≤ 3 ^ p * 2 ^ B
  /-- Nonzero offsets. -/
  positive : ∀ i, 0 < O i
  /-- Recursion on the first track. -/
  left : ∀ i : Fin r, X (i.val+1) + O i = 2 ^ u i * X i.val
  /-- Recursion on the second track. -/
  right : ∀ i : Fin r, Y (i.val+1) + O i = 2 ^ v i * Y i.val
  /-- The first state carries its cumulative ternary power. -/
  ternaryX : ∀ j, j ≤ r → 3 ^ N j ∣ X j
  /-- The second state carries its cumulative ternary power. -/
  ternaryY : ∀ j, j ≤ r → 3 ^ N j ∣ Y j
  /-- The states of a proper translation are distinct. -/
  distinct : ∀ j, j ≤ r → X j ≠ Y j
  /-- First clock bound. -/
  boundU : ∀ i, u i ≤ 6 * (p+B)
  /-- Second clock bound. -/
  boundV : ∀ i, v i ≤ 6 * (p+B)
  /-- The offset costs at most its length charge and excess. -/
  offset : ∀ i : Fin r, O i ≤ 3 ^ N (i.val+1) * 2 ^ (B+w i)
  /-- Total excess bound obtained by telescoping the pair maxima. -/
  budget : 2 ^ (p + ∑ i, w i) ≤ 3 ^ p * 2 ^ (r*B)

end SyracuseQuotient

/-!
# Backward cuts for a translated lap

The interior cuts include every position immediately after a disagreement.
Additional cuts give the specified number of nonempty blocks.
-/

set_option autoImplicit false

namespace SyracuseQuotient

open SyracuseRotation

/-- Complete the disagreement cuts to a prescribed subdivision of the lap. -/
theorem backwards_cuts (C : Cycle) (t A : ℕ) (hd : C.d t ≤ A) (hp : A+1 ≤ C.p) :
    ∃ N : ℕ → ℕ, N 0 = 0 ∧ N (A+1) = C.p ∧ Monotone N ∧
      (∀ i < A+1, N i < N (i+1)) ∧
      (∀ i < A+1, ∀ j, j+1 < N (i+1)-N i →
        C.e (C.p-N (i+1)+j) = C.e (C.p-N (i+1)+j+t)) := by
  classical
  let sources := (C.changes t).filter (fun j => j+1 < C.p)
  let cuts := sources.image (fun j => C.p-(j+1))
  let interior := (Finset.range C.p).erase 0
  have hsub : cuts ⊆ interior := by
    intro n hn
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hn
    have hjp := (Finset.mem_filter.mp hj).2
    simp only [interior, Finset.mem_erase, Finset.mem_range]
    omega
  have hcard : cuts.card ≤ A := by
    exact Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans hd)
  have hinterior : interior.card = C.p-1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_range.mpr C.hp), Finset.card_range]
  obtain ⟨s, hcs, hsi, hs⟩ :=
    Finset.exists_subsuperset_card_eq hsub hcard (show A ≤ interior.card by omega)
  let emb := s.orderEmbOfFin hs
  let N : ℕ → ℕ
    | 0 => 0
    | j+1 => if h : j < A then emb ⟨j,h⟩ else C.p
  have hmem (j : Fin A) : emb j ∈ interior :=
    hsi (s.orderEmbOfFin_mem hs j)
  have hbound (j : Fin A) : 0 < emb j ∧ emb j < C.p := by
    simpa only [interior, Finset.mem_erase, Finset.mem_range, Nat.pos_iff_ne_zero] using hmem j
  have hstep (i : ℕ) (hi : i < A+1) : N i < N (i+1) := by
    cases i with
    | zero =>
      change 0 < (if h : 0 < A then emb ⟨0,h⟩ else C.p)
      split
      · rename_i h
        exact (hbound ⟨0,h⟩).1
      · exact C.hp
    | succ i =>
      have hi' : i < A := by omega
      change (if h : i < A then emb ⟨i,h⟩ else C.p) <
        (if h : i+1 < A then emb ⟨i+1,h⟩ else C.p)
      rw [dif_pos hi']
      split
      · rename_i h
        exact emb.strictMono (show (⟨i,hi'⟩ : Fin A) < ⟨i+1,h⟩ from Nat.lt_succ_self i)
      · exact (hbound ⟨i,hi'⟩).2
  have hlast : N (A+1) = C.p := by simp [N]
  have hlate (i : ℕ) (hi : A+1 ≤ i) : N i = C.p := by
    cases i with
    | zero => omega
    | succ i => simp [N, show ¬ i < A by omega]
  have hmono : Monotone N := monotone_nat_of_le_succ (fun i => by
    by_cases hi : i < A+1
    · exact (hstep i hi).le
    · rw [hlate i (by omega), hlate (i+1) (by omega)])
  refine ⟨N, rfl, hlast, hmono, hstep, ?_⟩
  intro i hi j hj
  let a := C.p-N (i+1)+j
  have htop : N (i+1) ≤ C.p := (hmono (by omega : i+1 ≤ A+1)).trans_eq hlast
  have hle : N i ≤ N (i+1) := (hstep i hi).le
  change C.e a = C.e (a+t)
  by_contra hn
  have ha : a+1 < C.p := by dsimp [a]; omega
  have hc : C.p-(a+1) ∈ s := hcs (Finset.mem_image.mpr ⟨a, by
    simp only [sources, Cycle.changes, Finset.mem_filter, Finset.mem_range]
    exact ⟨⟨by omega, hn⟩, ha⟩, rfl⟩)
  have hrange : C.p-(a+1) ∈ Set.range emb := by
    rw [Finset.range_orderEmbOfFin]
    exact hc
  obtain ⟨k, hk⟩ := hrange
  have hkN : N (k.val+1) = C.p-(a+1) := by simpa [N, k.isLt] using hk
  have hbetween : N i < N (k.val+1) ∧ N (k.val+1) < N (i+1) := by
    rw [hkN]
    dsimp [a]
    omega
  have hik : i < k.val+1 := lt_of_not_ge (fun h => not_lt_of_ge (hmono h) hbetween.1)
  have hki : k.val+1 < i+1 := lt_of_not_ge (fun h => not_lt_of_ge (hmono h) hbetween.2)
  omega

end SyracuseQuotient

/-!
# Affine transfers on a block

The offset omits the last clock letter. Positive letters bound the
offset by the excess of the clock over the length.
-/

set_option autoImplicit false

namespace SyracuseQuotient

open SyracuseRotation

/-- The accumulated additive term when the powers of two are cleared. -/
def blockOffset (C : Cycle) (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | l+1 => 3 * blockOffset C a l + C.K * 2 ^ C.clock a l

/-- The last letter adds to the clock of the preceding rows. -/
private theorem clock_succ (C : Cycle) (a l : ℕ) :
    C.clock a (l+1) = C.clock a l + C.e (a+l) := by
  simp only [Cycle.clock, Finset.sum_range_succ]

/-- Each letter spends at least one unit of clock. -/
theorem length_le_clock (C : Cycle) (a l : ℕ) : l ≤ C.clock a l := by
  induction l with
  | zero => exact Nat.zero_le _
  | succ l ih =>
    rw [clock_succ]
    have h := C.he (a+l)
    omega

/-- A whole block has a ternary multiplier and the accumulated offset. -/
theorem block_transfer (C : Cycle) (a l : ℕ) :
    2 ^ C.clock a l * C.X (a+l) = 3 ^ l * C.X a + blockOffset C a l := by
  induction l with
  | zero => simp [Cycle.clock, blockOffset]
  | succ l ih =>
    rw [clock_succ, pow_add, mul_assoc, show a+(l+1) = a+l+1 by omega, C.row]
    calc
      _ = 3 * (2 ^ C.clock a l * C.X (a+l)) + C.K * 2 ^ C.clock a l := by ring
      _ = _ := by rw [ih, blockOffset, pow_succ]; ring

/-- The offsets agree when all letters before the last agree. -/
theorem blockOffset_eq (C : Cycle) (a t l : ℕ)
    (h : ∀ j, j+1 < l → C.e (a+j) = C.e (a+j+t)) :
    blockOffset C a l = blockOffset C (a+t) l := by
  induction l with
  | zero => rfl
  | succ l ih =>
    have hclock : C.clock a l = C.clock (a+t) l := by
      apply Finset.sum_congr rfl
      intro j hj
      have hj' := Finset.mem_range.mp hj
      rw [Nat.add_right_comm a t j]
      exact h j (by omega)
    rw [blockOffset, blockOffset, ih (fun j hj => h j (by omega)), hclock]

/-- A positive block has a positive offset. -/
theorem blockOffset_pos (C : Cycle) (a l : ℕ) (hl : 0 < l) :
    0 < blockOffset C a l := by
  cases l with
  | zero => omega
  | succ l =>
    rw [blockOffset]
    have h := C.hK
    positivity

/-- The excess clock bounds the additive offset and the terminal power. -/
private theorem blockOffset_add_pow_le (C : Cycle) (a l : ℕ) :
    blockOffset C a l + C.K * 2 ^ C.clock a l ≤
      3 ^ l * C.K * 2 ^ (C.clock a l-l) := by
  induction l with
  | zero => simp [blockOffset, Cycle.clock]
  | succ l ih =>
    let u := C.clock a l
    let v := C.e (a+l)-1
    have hv : C.e (a+l) = v+1 := by dsimp [v]; have h := C.he (a+l); omega
    have hu : l ≤ u := length_le_clock C a l
    have hpow : (2 : ℕ) ^ (u+(v+1)) = 2^u * (2*2^v) := by
      rw [pow_add, pow_succ]
      ring
    have hp : 0 < (2 : ℕ)^v := by positivity
    have hM : 3 * blockOffset C a l ≤ (3 * blockOffset C a l) * 2^v :=
      Nat.le_mul_of_pos_right _ hp
    have hK : C.K*2^u ≤ (C.K*2^u)*2^v := Nat.le_mul_of_pos_right _ hp
    rw [blockOffset, clock_succ, hv]
    change 3 * blockOffset C a l + C.K * 2^u + C.K * 2^(u+(v+1)) ≤
      3^(l+1) * C.K * 2^(u+(v+1)-(l+1))
    rw [hpow, show u+(v+1)-(l+1) = u-l+v by omega]
    calc
      _ ≤ (3 * blockOffset C a l) * 2^v + (C.K*2^u)*2^v + C.K*(2^u*(2*2^v)) :=
        Nat.add_le_add_right (Nat.add_le_add hM hK) _
      _ = (3*2^v) * (blockOffset C a l + C.K*2^u) := by ring
      _ ≤ (3*2^v) * (3^l*C.K*2^(u-l)) := Nat.mul_le_mul_left _ ih
      _ = _ := by rw [pow_succ, pow_add]; ring

/-- The block offset is paid by its ternary multiplier and excess clock. -/
theorem blockOffset_le (C : Cycle) (a l : ℕ) :
    blockOffset C a l ≤ 3 ^ l * C.K * 2 ^ (C.clock a l-l) :=
  (Nat.le_add_right _ _).trans (blockOffset_add_pow_le C a l)

/-- A common offset forces a dyadic divisor of the distinct input difference. -/
theorem pair_max_bound (l u v x y x' y' M : ℕ) (hn : x ≠ y)
    (hx : 2^u*x' = 3^l*x+M) (hy : 2^v*y' = 3^l*y+M) :
    2 ^ min u v ≤ max x y := by
  let d := (2 : ℕ)^min u v
  have hd₁ : d ∣ 3^l*x+M := by
    rw [← hx]
    exact (pow_dvd_pow 2 (min_le_left u v)).trans (dvd_mul_right _ _)
  have hd₂ : d ∣ 3^l*y+M := by
    rw [← hy]
    exact (pow_dvd_pow 2 (min_le_right u v)).trans (dvd_mul_right _ _)
  have hcop : Nat.Coprime d (3^l) :=
    ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
  have hdiv : d ∣ max x y - min x y := by
    apply hcop.dvd_of_dvd_mul_left
    rcases le_total x y with h | h
    · rw [max_eq_right h, min_eq_left h, Nat.mul_sub_left_distrib, ← Nat.add_sub_add_right]
      exact Nat.dvd_sub hd₂ hd₁
    · rw [max_eq_left h, min_eq_right h, Nat.mul_sub_left_distrib, ← Nat.add_sub_add_right]
      exact Nat.dvd_sub hd₁ hd₂
  have hpos : 0 < max x y - min x y := by omega
  exact (Nat.le_of_dvd hpos hdiv).trans (Nat.sub_le _ _)

end SyracuseQuotient

/-!
# A pair of translated tracks

A subdivision at disagreements gives common affine offsets.
The smaller clocks telescope against the larger states at the cuts.
-/

set_option autoImplicit false

namespace SyracuseQuotient

open SyracuseRotation

/-- The exact forward growth factor for a row is at most three halves. -/
private theorem pair_row_growth (C : Cycle) (i : ℕ) :
    2 * (C.X (i+1)+C.K) ≤ 3 * (C.X i+C.K) := by
  have he : (2 : ℕ)^1 ≤ 2^C.e i := Nat.pow_le_pow_right (by decide) (C.he i)
  rw [pow_one] at he
  have h := Nat.mul_le_mul_right (C.X (i+1)) he
  rw [C.row] at h
  omega

/-- Retain the ternary forward growth bound from the low origin. -/
private theorem pair_forward_rate (C : Cycle) (i : ℕ) :
    2^i * (C.X i+C.K) ≤ 2^C.B * 3^i := by
  induction i with
  | zero => simpa only [pow_zero, one_mul, mul_one] using C.hlow
  | succ i ih =>
    calc
      _ = 2^i*(2*(C.X (i+1)+C.K)) := by rw [pow_succ, mul_assoc]
      _ ≤ 2^i*(3*(C.X i+C.K)) := Nat.mul_le_mul_left _ (pair_row_growth C i)
      _ = 3*(2^i*(C.X i+C.K)) := by ring
      _ ≤ 3*(2^C.B*3^i) := Nat.mul_le_mul_left _ ih
      _ = _ := by rw [pow_succ]; ring

/-- The lifted state at each cut has a dyadic forward height bound. -/
private theorem pair_forward_height (C : Cycle) (i : ℕ) :
    C.X i+C.K ≤ 2^(i+C.B) := by
  induction i with
  | zero => simpa only [zero_add] using C.hlow
  | succ i ih =>
    have h := pair_row_growth C i
    have hstep : C.X (i+1)+C.K ≤ 2*(C.X i+C.K) := by omega
    calc
      _ ≤ 2*(C.X i+C.K) := hstep
      _ ≤ 2*2^(i+C.B) := Nat.mul_le_mul_left _ ih
      _ = _ := by rw [show i+1+C.B = i+C.B+1 by omega, pow_succ, mul_comm]

/-- The translated origin grows at most as far as a full lap. -/
private theorem pair_origin_rise (C : Cycle) (t : ℕ) (ht : t ≤ C.p) :
    C.X t * 2^C.p ≤ 3^C.p * 2^C.B := by
  have h : 2^t * C.X t ≤ 2^C.B * 3^t :=
    (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)).trans (pair_forward_rate C t)
  have hg : (2 : ℕ)^(C.p-t) ≤ 3^(C.p-t) := Nat.pow_le_pow_left (by decide) _
  calc
    _ = 2^(C.p-t)*(2^t*C.X t) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel ht, mul_comm]
    _ ≤ 2^(C.p-t)*(2^C.B*3^t) := Nat.mul_le_mul_left _ h
    _ ≤ 3^(C.p-t)*(2^C.B*3^t) := Nat.mul_le_mul_right _ hg
    _ = (3^(C.p-t)*3^t)*2^C.B := by ring
    _ = _ := by rw [← pow_add, Nat.sub_add_cancel ht]

/-- Multiplying a block equation by the ternary power already traversed. -/
private theorem scale_block_transfer (n l u x y M : ℕ)
    (h : 2^u*y = 3^l*x+M) :
    3^(n+l)*x+3^n*M = 2^u*(3^n*y) := by
  rw [pow_add]
  calc
    _ = 3^n*(3^l*x+M) := by ring
    _ = _ := by rw [← h]; ring

/-- The common pair maxima cancel over one full lap. -/
private theorem telescope_pair_maxima (r p B : ℕ) (N Q w : ℕ → ℕ)
    (hN : Monotone N) (hzero : N 0 = 0) (hterminal : N r = p)
    (hQ : Q r = Q 0) (hq : 0 < Q 0)
    (hstep : ∀ i < r, 2^(N (i+1)-N i+w i)*Q i ≤
      3^(N (i+1)-N i)*Q (i+1)*2^B) :
    2^(p+∑ i : Fin r, w i.val) ≤ 3^p*2^(r*B) := by
  have hprod (n : ℕ) (hn : n ≤ r) :
      2^(N n+∑ i ∈ Finset.range n, w i)*Q 0 ≤ 3^N n*2^(n*B)*Q n := by
    induction n with
    | zero => simp [hzero]
    | succ n ih =>
      have hns : n < r := by omega
      have hle : N n ≤ N (n+1) := hN (Nat.le_succ n)
      change 2^(N (n+1)+∑ i ∈ Finset.range (n+1), w i)*Q 0 ≤
        3^N (n+1)*2^((n+1)*B)*Q (n+1)
      rw [Finset.sum_range_succ]
      calc
        _ = 2^(N (n+1)-N n+w n)*(2^(N n+∑ i ∈ Finset.range n, w i)*Q 0) := by
          rw [← mul_assoc, ← pow_add]
          congr 2
          omega
        _ ≤ 2^(N (n+1)-N n+w n)*(3^N n*2^(n*B)*Q n) :=
          Nat.mul_le_mul_left _ (ih (by omega))
        _ = (3^N n*2^(n*B))*(2^(N (n+1)-N n+w n)*Q n) := by ring
        _ ≤ (3^N n*2^(n*B))*(3^(N (n+1)-N n)*Q (n+1)*2^B) :=
          Nat.mul_le_mul_left _ (hstep n hns)
        _ = (3^N n*3^(N (n+1)-N n))*(2^(n*B)*2^B)*Q (n+1) := by ring
        _ = _ := by rw [← pow_add, ← pow_add, Nat.add_sub_of_le hle, Nat.succ_mul]
  apply Nat.le_of_mul_le_mul_right _ hq
  rw [Fin.sum_univ_eq_sum_range]
  simpa only [hterminal, hQ] using hprod r le_rfl

/-- Subdivide a lap into positive blocks shared with its proper translate. -/
theorem tracks_exists (C : Cycle) (t A : ℕ) (ht : 0<t) (hlt : t<C.p)
    (hd : C.d t≤A) (hp : A+1≤C.p) : Nonempty (Tracks (A+1) C.p C.B) := by
  obtain ⟨N, hzero, hterminal, hN, hstrict, hmatch⟩ := backwards_cuts C t A hd hp
  let a (i : ℕ) := C.p-N i
  let l (i : ℕ) := N (i+1)-N i
  let u (i : ℕ) := C.clock (a (i+1)) (l i)
  let v (i : ℕ) := C.clock (a (i+1)+t) (l i)
  let m (i : ℕ) := min (u i) (v i)
  let w (i : ℕ) := m i-l i
  let M (i : ℕ) := blockOffset C (a (i+1)) (l i)
  let Q (i : ℕ) := max (C.X (a i)) (C.X (a i+t))
  have hlen (i : ℕ) (hi : i < A+1) : 0 < l i :=
    Nat.sub_pos_of_lt (hstrict i hi)
  have hsum (i : ℕ) : N i+l i = N (i+1) := Nat.add_sub_of_le (hN (Nat.le_succ i))
  have hcut (i : ℕ) (hi : i < A+1) : a (i+1)+l i = a i := by
    have htop : N (i+1) ≤ C.p := (hN (show i+1 ≤ A+1 by omega)).trans_eq hterminal
    have hle : N i ≤ N (i+1) := hN (Nat.le_succ i)
    dsimp only [a, l]
    omega
  have hcut' (i : ℕ) (hi : i < A+1) : a (i+1)+t+l i = a i+t := by
    rw [Nat.add_right_comm, hcut i hi]
  have hleft (i : ℕ) (hi : i < A+1) :
      2^u i * C.X (a i) = 3^l i * C.X (a (i+1))+M i := by
    simpa only [hcut i hi] using block_transfer C (a (i+1)) (l i)
  have hright (i : ℕ) (hi : i < A+1) :
      2^v i * C.X (a i+t) = 3^l i * C.X (a (i+1)+t)+M i := by
    have hm : M i = blockOffset C (a (i+1)+t) (l i) :=
      blockOffset_eq C (a (i+1)) t (l i) (hmatch i hi)
    rw [hm]
    simpa only [hcut' i hi] using block_transfer C (a (i+1)+t) (l i)
  have hlm (i : ℕ) : l i ≤ m i :=
    le_min (length_le_clock C (a (i+1)) (l i)) (length_le_clock C (a (i+1)+t) (l i))
  have hMw (i : ℕ) (hi : i < A+1) : M i ≤ 3^l i * C.K * 2^w i := by
    rcases le_total (u i) (v i) with h | h
    · simpa only [w, m, min_eq_left h, u] using blockOffset_le C (a (i+1)) (l i)
    · have hm : M i = blockOffset C (a (i+1)+t) (l i) :=
        blockOffset_eq C (a (i+1)) t (l i) (hmatch i hi)
      simpa only [hm, w, m, min_eq_right h, v] using blockOffset_le C (a (i+1)+t) (l i)
  have hmin (i : ℕ) (hi : i < A+1) : 2^m i ≤ Q (i+1) :=
    pair_max_bound (l i) (u i) (v i) _ _ _ _ (M i)
      (C.hneq (a (i+1)) t ht hlt) (hleft i hi) (hright i hi)
  have hK : 1+C.K ≤ 2^C.B :=
    (Nat.add_le_add_right (C.hx 0) _).trans C.hlow
  have hlocal (i : ℕ) (hi : i < A+1) : 3^l i * Q (i+1)+M i ≤
      3^l i * Q (i+1)*2^C.B := by
    have hw : w i ≤ m i := Nat.sub_le _ _
    have hwQ : 2^w i ≤ Q (i+1) :=
      (Nat.pow_le_pow_right (by decide) hw).trans (hmin i hi)
    calc
      _ ≤ 3^l i * Q (i+1)+(3^l i*C.K)*2^w i := Nat.add_le_add_left (hMw i hi) _
      _ ≤ 3^l i * Q (i+1)+(3^l i*C.K)*Q (i+1) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ hwQ) _
      _ = (3^l i*Q (i+1))*(1+C.K) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hK
  have hstep (i : ℕ) (hi : i < A+1) :
      2^(N (i+1)-N i+w i)*Q i ≤ 3^(N (i+1)-N i)*Q (i+1)*2^C.B := by
    change 2^(l i+w i)*Q i ≤ _
    rw [show l i+w i = m i from Nat.add_sub_of_le (hlm i)]
    change 2^m i*max (C.X (a i)) (C.X (a i+t)) ≤ _
    rw [mul_max]
    apply max_le
    · calc
        _ ≤ 2^u i*C.X (a i) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (min_le_left _ _))
        _ ≤ 3^l i*Q (i+1)+M i := by
          rw [hleft i hi]
          exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (le_max_left _ _)) _
        _ ≤ _ := hlocal i hi
    · calc
        _ ≤ 2^v i*C.X (a i+t) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (min_le_right _ _))
        _ ≤ 3^l i*Q (i+1)+M i := by
          rw [hright i hi]
          exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (le_max_right _ _)) _
        _ ≤ _ := hlocal i hi
  have hstate (z : ℕ) (hz : z ≤ 2*C.p) : C.X z ≤ 2^(2*C.p+C.B) :=
    (Nat.le_add_right _ _).trans ((pair_forward_height C z).trans
      (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right hz _)))
  have hQ (i : ℕ) : Q i ≤ 2^(2*C.p+C.B) := by
    have ha : a i ≤ C.p := Nat.sub_le _ _
    exact max_le (hstate _ (by omega)) (hstate _ (by omega))
  have hfull (i : ℕ) (hi : i < A+1) :
      3^l i*Q (i+1)*2^C.B ≤ 2^(6*(C.p+C.B)) := by
    have hlp : l i ≤ C.p := by
      have htop := (hN (show i+1 ≤ A+1 by omega)).trans_eq hterminal
      exact (Nat.sub_le _ _).trans htop
    have hpow : (3 : ℕ)^l i ≤ 2^(2*C.p) := calc
      _ ≤ 3^C.p := Nat.pow_le_pow_right (by decide) hlp
      _ ≤ 4^C.p := Nat.pow_le_pow_left (by decide) _
      _ = _ := by rw [show (4 : ℕ) = 2^2 by decide, pow_mul]
    calc
      _ ≤ 2^(2*C.p)*2^(2*C.p+C.B)*2^C.B :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul hpow (hQ (i+1)))
      _ = 2^(4*C.p+2*C.B) := by rw [← pow_add, ← pow_add]; congr 1; omega
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  let X (j : ℕ) := 3^N j * C.X (a j)
  let Y (j : ℕ) := 3^N j * C.X (a j+t)
  have hX : X 0 = C.X 0 := by simpa [X, a, hzero] using C.xp 0
  have hY : Y 0 = C.X t := by simpa [Y, a, hzero, Nat.add_comm C.p t] using C.xp t
  have hQperiod : Q (A+1) = Q 0 := by
    simp only [Q, a, hterminal, hzero, Nat.sub_self, Nat.sub_zero, zero_add]
    rw [Nat.add_comm C.p t, C.xp]
    simpa only [zero_add] using congrArg (fun z => max z (C.X t)) (C.xp 0).symm
  refine ⟨{
    N := N
    X := X
    Y := Y
    u := fun i => u i.val
    v := fun i => v i.val
    O := fun i => 3^N i.val*M i.val
    w := fun i => w i.val
    initial := hzero
    terminal := hterminal
    ordered := hN
    first := hX.symm ▸ C.hx 0
    second := hY.symm ▸ C.hx t
    low := hX.symm ▸ ((Nat.le_add_right _ _).trans C.hlow)
    rise := hY.symm ▸ pair_origin_rise C t hlt.le
    positive := ?_
    left := ?_
    right := ?_
    ternaryX := fun j _ => dvd_mul_right _ _
    ternaryY := fun j _ => dvd_mul_right _ _
    distinct := ?_
    boundU := ?_
    boundV := ?_
    offset := ?_
    budget := telescope_pair_maxima (A+1) C.p C.B N Q w hN hzero hterminal hQperiod
      ((C.hx (a 0)).trans_le (le_max_left _ _)) hstep
  }⟩
  · intro i
    exact Nat.mul_pos (by positivity) (blockOffset_pos C _ _ (hlen i.val i.isLt))
  · intro i
    simpa only [X, hsum] using scale_block_transfer (N i.val) (l i.val) (u i.val)
      _ _ (M i.val) (hleft i.val i.isLt)
  · intro i
    simpa only [Y, hsum] using scale_block_transfer (N i.val) (l i.val) (v i.val)
      _ _ (M i.val) (hright i.val i.isLt)
  · intro j _ h
    exact C.hneq (a j) t ht hlt (Nat.eq_of_mul_eq_mul_left (by positivity) h)
  · intro i
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp
    calc
      _ ≤ 2^u i.val*C.X (a i.val) := Nat.le_mul_of_pos_right _ (C.hx (a i.val))
      _ ≤ 3^l i.val*Q (i.val+1)+M i.val := by
        rw [hleft i.val i.isLt]
        exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (le_max_left _ _)) _
      _ ≤ _ := (hlocal i.val i.isLt).trans (hfull i.val i.isLt)
  · intro i
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp
    calc
      _ ≤ 2^v i.val*C.X (a i.val+t) := Nat.le_mul_of_pos_right _ (C.hx (a i.val+t))
      _ ≤ 3^l i.val*Q (i.val+1)+M i.val := by
        rw [hright i.val i.isLt]
        exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (le_max_right _ _)) _
      _ ≤ _ := (hlocal i.val i.isLt).trans (hfull i.val i.isLt)
  · intro i
    calc
      _ ≤ 3^N i.val*(3^l i.val*C.K*2^w i.val) := Nat.mul_le_mul_left _ (hMw i.val i.isLt)
      _ ≤ 3^N i.val*(3^l i.val*2^C.B*2^w i.val) := by
        have hk : C.K ≤ 2^C.B := (Nat.le_add_left _ _).trans hK
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hk))
      _ = (3^N i.val*3^l i.val)*(2^C.B*2^w i.val) := by ring
      _ = _ := by rw [← pow_add, ← pow_add, hsum]

end SyracuseQuotient

/-!
# Data of successive returns of a rotation

The early convergents may be omitted. The positive error is the unit
of length and the ratio records the size of the preceding error.
-/

set_option autoImplicit false

namespace SyracuseRotation

/-- No nonzero multiple of this phase is an integer. -/
def aperiodic (α : ℝ) : Prop :=
  ∀ m l : ℤ, m ≠ 0 → (m : ℝ)*α ≠ l

/-- Consecutive signed convergents, indexed after the initial exceptional terms. -/
structure Returns (α : ℝ) where
  /-- Denominator. -/
  q : ℕ → ℤ
  /-- Numerator. -/
  p : ℕ → ℤ
  /-- Alternating sign. -/
  s : ℕ → ℤ
  /-- Absolute error. -/
  e : ℕ → ℝ
  /-- Ratio of previous to current error. -/
  r : ℕ → ℝ
  /-- Partial quotient. -/
  k : ℕ → ℕ
  /-- Positive denominators. -/
  hq : ∀ n, 0 < q n
  /-- Positive partial quotients. -/
  hk : ∀ n, 1 ≤ k n
  /-- The remaining term in the denominator recursion is positive. -/
  hQ : ∀ n, (k n : ℤ)*q n < q (n+1)
  /-- Allowed signs. -/
  hs : ∀ n, s n = 1 ∨ s n = -1
  /-- Errors alternate in sign. -/
  hflip : ∀ n, s (n+1) = -s n
  /-- Unimodularity. -/
  hdet : ∀ n, q n*p (n+1)-q (n+1)*p n = 1 ∨ q n*p (n+1)-q (n+1)*p n = -1
  /-- A signed integer approximation. -/
  heq : ∀ n, (q n : ℝ)*α-p n = (s n : ℝ)*e n
  /-- Positive errors. -/
  he : ∀ n, 0 < e n
  /-- The previous error exceeds the current one. -/
  hr : ∀ n, 1 < r n
  /-- Euclidean recursion for consecutive errors. -/
  hfold : ∀ n, r n * e n = (k n : ℝ)*e n + e (n+1)
  /-- The previous error at the next scale. -/
  hnext : ∀ n, r (n+1) * e (n+1) = e n
  /-- Smaller multiples cannot return inside the previous error. -/
  hbest : ∀ n (m l : ℤ), 0 < m → m < q n → r n * e n ≤ |(m : ℝ)*α-l|
  /-- The limiting width vanishes. -/
  hzero : Filter.Tendsto e Filter.atTop (nhds 0)
  /-- The denominators diverge. -/
  hinf : Filter.Tendsto q Filter.atTop Filter.atTop

/-- Signed comparison indices. The right endpoint is excluded for either sign. -/
def inBlock {α : ℝ} (T : Returns α) (n : ℕ) (j : ℤ) : Prop :=
  (T.s n = 1 ∧ 0 ≤ j ∧ j < T.q n) ∨
  (T.s n = -1 ∧ -T.q n ≤ j ∧ j < 0)

/-- A phase contributes an interior candidate at this rescaled position. -/
def visible {α : ℝ} (T : Returns α) (n : ℕ) (β x : ℝ) : Prop :=
  0 < x ∧ x < T.r n ∧ ∃ j l : ℤ, inBlock T n j ∧
    x * T.e n = β - (j : ℝ)*α - l

end SyracuseRotation

/-!
# Families of cyclic comparisons with a small initial height

A free ultrafilter fixes the limits of finitely many normalized quantities
at once. All inequalities in the individual laps are ordinary natural
number inequalities.
-/

set_option autoImplicit false

namespace SyracuseRotation

open Filter

/-- A single free ultrafilter used throughout the comparison. -/
noncomputable def tail : Ultrafilter ℕ := Ultrafilter.of atTop

/-- The filter of the chosen comparison sequence. -/
noncomputable abbrev along : Filter ℕ := tail

/-- Every ordinary tail condition holds along the comparison. -/
theorem along_le : along ≤ atTop := Ultrafilter.of_le _

/-- A finite disjunction valid along the comparison has a persistent witness. -/
theorem stable_choice {ι : Type} [Finite ι] (P : ℕ → ι → Prop)
    (h : ∀ᶠ n in along, ∃ i, P n i) : ∃ i, ∀ᶠ n in along, P n i := by
  by_contra hneg
  have hn : ∀ i, ∀ᶠ n in along, ¬ P n i :=
    fun i => Ultrafilter.eventually_not.mpr (fun hi => hneg ⟨i, hi⟩)
  obtain ⟨n, ⟨i, hi⟩, hh⟩ := (h.and (Filter.eventually_all.mpr hn)).exists
  exact hh i hi

/-- A bounded real sequence has a limit along the comparison. -/
theorem along_limit (f : ℕ → ℝ) (a b : ℝ) (hf : ∀ᶠ n in along, a ≤ f n ∧ f n ≤ b) :
    ∃ x ∈ Set.Icc a b, Tendsto f along (nhds x) := by
  obtain ⟨x, hx, h⟩ := (isCompact_Icc (a := a) (b := b)).ultrafilter_le_nhds'
    (tail.map f) hf
  exact ⟨x, hx, h⟩

/-- Integer differences persist on taking real limits. -/
theorem integer_limit {f : ℕ → ℝ} {x : ℝ} (ht : Tendsto f along (nhds x))
    (hf : ∀ᶠ i in along, ∃ l : ℤ, f i = l) : ∃ l : ℤ, x = l := by
  by_contra h
  have hl : (⌊x⌋ : ℝ) < x :=
    lt_of_le_of_ne (Int.floor_le x) (fun h' => h ⟨_, h'.symm⟩)
  have hm := (tendsto_order.mp ht).1 (⌊x⌋ : ℝ) hl
  have hn := (tendsto_order.mp ht).2 _ (Int.lt_floor_add_one x)
  obtain ⟨i, ⟨l, he⟩, hlo, hhi⟩ := (hf.and (hm.and hn)).exists
  rw [he] at hlo hhi
  have h₁ : ⌊x⌋ < l := by exact_mod_cast hlo
  have h₂ : l < ⌊x⌋ + 1 := by exact_mod_cast hhi
  omega

/-- A natural number expressed in units of the period. -/
noncomputable def Cycle.frac (C : Cycle) (i : ℕ) : ℝ := (i : ℝ) / C.p

/-- Additivity in the numerator of a normalized quantity. -/
theorem Cycle.frac_add (C : Cycle) (i j : ℕ) :
    C.frac (i+j) = C.frac i + C.frac j := by
  simp only [frac, Nat.cast_add, add_div]

/-- Multiplication by a natural coefficient before normalization. -/
theorem Cycle.frac_mul (C : Cycle) (i j : ℕ) :
    C.frac (i*j) = (i : ℝ) * C.frac j := by
  simp only [frac, Nat.cast_mul, mul_div_assoc]

/-- A normalized quantity is nonnegative. -/
theorem Cycle.frac_nonneg (C : Cycle) (i : ℕ) : 0 ≤ C.frac i := by
  unfold frac
  positivity

/-- The entire period has normalized size one. -/
theorem Cycle.frac_period (C : Cycle) : C.frac C.p = 1 :=
  div_self (by exact_mod_cast C.hp.ne' : (C.p : ℝ) ≠ 0)

/-- Strict order is preserved by normalization. -/
theorem Cycle.frac_lt (C : Cycle) {i j : ℕ} : C.frac i < C.frac j ↔ i < j := by
  unfold frac
  rw [div_lt_div_iff_of_pos_right (by exact_mod_cast C.hp : (0 : ℝ) < C.p)]
  exact Nat.cast_lt

/-- Weak order is preserved by normalization. -/
theorem Cycle.frac_le (C : Cycle) {i j : ℕ} : C.frac i ≤ C.frac j ↔ i ≤ j :=
  le_iff_le_iff_lt_iff_lt.mpr C.frac_lt

/-- Finitely many changed sources and their limiting phases and letters. -/
structure Family (d : ℕ) where
  /-- The laps. -/
  C : ℕ → Cycle
  /-- The proper shifts. -/
  t : ℕ → ℕ
  /-- Positions of the changed sources in one lap. -/
  b : ℕ → Fin d → ℕ
  /-- Limiting shift. -/
  α : ℝ
  /-- Limiting source positions. -/
  β : Fin d → ℝ
  /-- Limiting exponents at these positions. -/
  w : Fin d → ℝ
  /-- At most five labels. -/
  hd : d ≤ 5
  /-- Periods diverge. -/
  hp : Tendsto (fun i => (C i).p) along atTop
  /-- The height budget divided by the period goes to zero. -/
  hB : Tendsto (fun i => (C i).frac (C i).B) along (nhds 0)
  /-- Use the minimum as the initial state. -/
  hmin : ∀ i j, (C i).X 0 ≤ (C i).X j
  /-- Proper translation of each word. -/
  ht : ∀ i, 0 < t i ∧ t i < (C i).p
  /-- A uniform disagreement bound. -/
  hcount : ∀ i, (C i).d (t i) ≤ d
  /-- Labels cover all disagreements on one lap. -/
  hlist : ∀ i z, z < (C i).p → (C i).e z ≠ (C i).e (z+t i) → ∃ j, b i j = z
  /-- The labels are lap indices. -/
  hb : ∀ i j, b i j < (C i).p
  /-- Every fixed positive multiple is eventually a proper shift. -/
  horder : Tendsto (fun i => (C i).order (t i)) along atTop
  /-- The coarse cyclic lag estimate at all proper shifts. -/
  hlag : ∀ i s, 0 < s → s < (C i).p →
    (C i).p ≤ 2^((C i).d s) * ((C i).B + min s ((C i).p-s))
  /-- The positive-mass estimate at the chosen shift. -/
  hlarge : ∀ i M, (∀ z < (C i).p, (C i).e z ≤ M) →
    (C i).p ≤ 32 * ((C i).B + 5*M)
  /-- The shift phase converges. -/
  htend : Tendsto (fun i => (C i).frac (t i)) along (nhds α)
  /-- The changed positions converge. -/
  hpos : ∀ j, Tendsto (fun i => (C i).frac (b i j)) along (nhds (β j))
  /-- The normalized letters at the changed positions converge. -/
  hmass : ∀ j, Tendsto (fun i => (C i).frac ((C i).e (b i j))) along (nhds (w j))

/-- A point of the rotation orbit of the origin. -/
def anchored (α β : ℝ) : Prop := ∃ h l : ℤ, β = (h : ℝ)*α+l

end SyracuseRotation

/-!
# Dimensions of dyadic monomial spaces

The clock exponents are sequences. No independence of the clocks
is needed. All dimensions are taken over the rationals.
-/

set_option autoImplicit false

namespace SyracuseQuotient

open Filter SyracuseRotation Module Submodule

noncomputable section

/-- Sequence germs over the comparison filter. -/
abbrev Scalar := Germ along ℚ

/-- Pointwise operations followed by passage to the comparison filter. -/
def sample : (ℕ → ℚ) →+* Scalar := Germ.coeRingHom along

/-- A positive or zero integer sequence viewed as a rational germ. -/
def natSeq (x : ℕ → ℕ) : Scalar := sample fun n => (x n : ℚ)

/-- A signed integer sequence viewed as a rational germ. -/
def intSeq (z : ℕ → ℤ) : Scalar := sample fun n => (z n : ℚ)

/-- Products of integer sequences give products of germs. -/
theorem natSeq_mul (x y : ℕ → ℕ) :
    natSeq (fun n => x n * y n) = natSeq x * natSeq y := by
  unfold natSeq
  rw [← map_mul]
  congr 1
  ext n
  simp

/-- Addition of integer sequences gives addition of germs. -/
theorem natSeq_add (x y : ℕ → ℕ) :
    natSeq (fun n => x n + y n) = natSeq x + natSeq y := by
  unfold natSeq
  rw [← map_add]
  congr 1
  ext n
  simp

/-- Pointwise distinct sequences give different germs. -/
theorem natSeq_ne {x y : ℕ → ℕ} (h : ∀ n, x n ≠ y n) : natSeq x ≠ natSeq y := by
  intro he
  have hh : ∀ᶠ n in along, (x n : ℚ) = (y n : ℚ) := Germ.coe_eq.mp he
  obtain ⟨n, hn⟩ := hh.exists
  exact h n (by exact_mod_cast hn)

/-- Multiplicities of the dyadic generators in a box of radius q. -/
abbrev Powers (ι : Type) (q : ℕ) := ι → Fin (q+1)

variable {ι : Type} [Fintype ι] (g : ι → ℕ → ℕ) {q Q : ℕ}

/-- Exponent of a monomial in the dyadic clocks. -/
def degree (e : Powers ι q) (n : ℕ) := ∑ j, (e j : ℕ) * g j n

/-- The corresponding power of two in the comparison field. -/
def mono (e : Powers ι q) : Scalar := natSeq fun n => 2 ^ degree g e n

/-- All dyadic translates of bounded multiplicity, followed by linear span. -/
def box (q : ℕ) : Submodule ℚ Scalar :=
  span ℚ (Set.range fun e : Powers ι q => mono g e)

/-- The box is spanned by a finite list of translates. -/
instance box_finite (q : ℕ) : FiniteDimensional ℚ (box g q) := by
  classical
  exact Module.Finite.span_of_finite ℚ (Set.finite_range _)

/-- Dimension of the space of translates. -/
def dimBox (q : ℕ) : ℕ := finrank ℚ (box g q)

/-- The unit belongs to every box. -/
theorem one_mem_box (q : ℕ) : (1 : Scalar) ∈ box g q := by
  refine subset_span ⟨fun _ => 0, ?_⟩
  unfold mono natSeq
  simp only [degree, Fin.val_zero, zero_mul, Finset.sum_const_zero, pow_zero, Nat.cast_one]
  exact map_one sample

/-- A box has positive rational dimension. -/
theorem dimBox_pos (q : ℕ) : 0 < dimBox g q := by
  have hn : box g q ≠ ⊥ := by
    intro he
    have h := one_mem_box g q
    rw [he, Submodule.mem_bot] at h
    exact one_ne_zero h
  exact Nat.pos_of_ne_zero fun h => hn (Submodule.finrank_eq_zero.mp h)

/-- Counting multiplicities gives a polynomial dimension bound. -/
theorem dimBox_le (q : ℕ) : dimBox g q ≤ (q+1) ^ Fintype.card ι := by
  classical
  have h : dimBox g q ≤ Fintype.card (Powers ι q) :=
    finrank_range_le_card (R := ℚ) (fun e : Powers ι q => mono g e)
  simpa only [Powers, Fintype.card_fun, Fintype.card_fin] using h

/-- A monomial stays available at all larger radii. -/
theorem mono_lift (e : Powers ι q) (h : q ≤ Q) :
    ∃ e' : Powers ι Q, mono g e' = mono g e := by
  exact ⟨fun j => (e j).castLE (Nat.succ_le_succ h), rfl⟩

/-- Multiplying by one clock costs one extra unit of radius. -/
theorem mono_mul (e : Powers ι q) (i : ι) (h : q < Q) :
    ∃ e' : Powers ι Q, mono g e' = mono g e * natSeq (fun n => 2 ^ g i n) := by
  classical
  let e' : Powers ι Q := fun j =>
    ⟨(e j : ℕ) + if j = i then 1 else 0, by have := (e j).isLt; split <;> omega⟩
  refine ⟨e', ?_⟩
  unfold mono
  rw [← natSeq_mul]
  congr 1
  ext n
  have he : degree g e' n = degree g e n + g i n := by
    simp [degree, e', add_mul, Finset.sum_add_distrib, ite_mul]
  rw [he, pow_add]

/-- Monomial heights are uniformly bounded when each clock is bounded. -/
theorem degree_le (e : Powers ι q) (n c : ℕ) (hc : ∀ i, g i n ≤ c) :
    degree g e n ≤ Fintype.card ι * (q * c) := by
  calc
    _ ≤ ∑ _ : ι, q * c :=
      Finset.sum_le_sum fun i _ => Nat.mul_le_mul (Nat.le_of_lt_succ (e i).isLt) (hc i)
    _ = _ := by simp

/-- A nonzero germ preserves the dimension of a box under multiplication. -/
theorem dimBox_mul (q : ℕ) {x : Scalar} (hx : x ≠ 0) :
    finrank ℚ (span ℚ (Set.range fun e : Powers ι q => x * mono g e)) = dimBox g q := by
  let f := LinearMap.mulLeft ℚ x
  have hf : Function.Injective f := fun _ _ h => mul_left_cancel₀ hx h
  have h := ((box g q).equivMapOfInjective f hf).finrank_eq
  unfold box at h
  rw [map_span, ← Set.range_comp] at h
  exact h.symm

/-- Polynomial growth forces a small relative jump at some radius. -/
private theorem short_step (d : ℕ → ℕ) (a r : ℕ)
    (h0 : 0 < d 0) (hd : ∀ n, d n ≤ (n+1)^a) :
    ∃ k, 6 * d (k+r) ≤ 7 * d k := by
  let ρ : ℝ := 7 / 6
  have hr : 1 < ρ := by norm_num [ρ]
  have hr0 : 0 < ρ := zero_lt_one.trans hr
  by_contra! hn
  have hpow (n : ℕ) : ρ^n ≤ (d (n*r) : ℝ) := by
    induction n with
    | zero =>
      rw [pow_zero, zero_mul]
      exact_mod_cast h0
    | succ n ih =>
      rw [pow_succ', Nat.succ_mul]
      have hh : 7 * (d (n*r) : ℝ) < 6 * (d (n*r+r) : ℝ) := by
        exact_mod_cast hn (n*r)
      apply (mul_le_mul_of_nonneg_left ih hr0.le).trans
      unfold ρ
      linarith
  let C := ((r : ℝ) + 1)^a
  have hC : 0 < C := by unfold C; positivity
  have ht := tendsto_pow_const_div_const_pow_of_one_lt a hr
  obtain ⟨n, hnear⟩ := Filter.eventually_atTop.mp
    ((tendsto_order.mp ht).2 (1 / (C*ρ)) (by positivity))
  have hsmall : (((n+1 : ℕ) : ℝ)^a)*C < ρ^n := by
    have h := (div_lt_div_iff₀ (pow_pos hr0 _) (mul_pos hC hr0)).mp
      (hnear (n+1) (Nat.le_succ n))
    rwa [← mul_assoc, one_mul, pow_succ, mul_lt_mul_iff_left₀ hr0] at h
  have hbound : d (n*r) ≤ (n+1)^a * (r+1)^a :=
    (hd _).trans (by rw [← mul_pow]; exact Nat.pow_le_pow_left (by nlinarith) _)
  have hle : (d (n*r) : ℝ) ≤ (((n+1 : ℕ) : ℝ)^a)*C := by
    unfold C
    exact_mod_cast hbound
  exact (not_lt_of_ge ((hpow n).trans hle)) hsmall

/-- There is a radius with at most one sixth relative expansion over r steps. -/
theorem dimBox_growth (r : ℕ) :
    ∃ k, 6 * dimBox g (k+r) ≤ 7 * dimBox g k :=
  short_step (dimBox g) (Fintype.card ι) r (dimBox_pos g 0) (dimBox_le g)

end

end SyracuseQuotient

/-!
# The finite family of paired coordinates

Each slot consists of an origin or an offset and a monomial.
The radius available to a block decreases with its index.
-/

set_option autoImplicit false

namespace SyracuseQuotient

open Filter SyracuseRotation Module Submodule

noncomputable section

/-- An arbitrary sequence of paired laps with a common number of blocks. -/
structure Laps (r : ℕ) where
  /-- Periods. -/
  p : ℕ → ℕ
  /-- Origin budgets. -/
  B : ℕ → ℕ
  /-- The two tracks on each lap. -/
  T : ∀ n, Tracks r (p n) (B n)

/-- One of the two clocks on a specified block. -/
abbrev Dial (r : ℕ) := Bool × Fin r

/-- Either of the two origins, or the common offset of a block. -/
abbrev Row (r : ℕ) := Bool ⊕ Fin r

variable {r k : ℕ}

/-- Cumulative depth of a coordinate. -/
def layer : Row r → ℕ := Sum.elim (fun _ => 0) fun i => i.val+1

/-- The last depth is the full period. -/
theorem layer_le (s : Row r) : layer s ≤ r := by
  rcases s with b|i
  · exact Nat.zero_le _
  · exact i.isLt

/-- The dyadic exponent vectors allowed at a given depth. -/
abbrev Terms (r k j : ℕ) := Powers (Dial r) (k+r-j)

/-- A positive coordinate together with its translating monomial. -/
abbrev Slot (r k : ℕ) := Σ s : Row r, Terms r k (layer s)

/-- The level attached to the ternary replacement of a real coordinate. -/
def level (j : Slot r k) : ℕ := layer j.1

/-- Indices of ternary coordinates, including every translated difference. -/
abbrev Choice (r k : ℕ) := Slot r k ⊕ (Fin r × Powers (Dial r) k)

namespace Laps

variable (L : Laps r)

/-- The list of generators of all the monomial spaces for these laps. -/
def clock (a : Dial r) (n : ℕ) : ℕ :=
  if a.1 then (L.T n).v a.2 else (L.T n).u a.2

/-- A chosen track state including its cumulative ternary multiplier. -/
def track (b : Bool) (j n : ℕ) : ℕ :=
  if b then (L.T n).Y j else (L.T n).X j

/-- Positive real-place entries before translation. -/
def entry (s : Row r) : ℕ → ℕ :=
  Sum.elim (fun b => L.track b 0) (fun i n => (L.T n).O i) s

/-- The power of two contributed by a translating monomial. -/
def shift (j : Slot r k) : ℕ → ℕ := degree L.clock j.2

/-- Positive integer coordinate at the real place. -/
def realEntry (j : Slot r k) (n : ℕ) := 2 ^ L.shift j n * L.entry j.1 n

/-- At three, the negative first state replaces the common offset. -/
def replace (s : Row r) : ℕ → ℤ :=
  Sum.elim (fun b n => (L.track b 0 n : ℤ))
    (fun i n => -((L.T n).X (i.val+1) : ℤ)) s

/-- Translation of the replacement by the same monomial. -/
def move (j : Slot r k) (n : ℕ) : ℤ :=
  2 ^ L.shift j n * L.replace j.1 n

/-- A translated difference of states at a positive depth. -/
def diff (i : Fin r) (t : Powers (Dial r) k) (n : ℕ) : ℤ :=
  2 ^ degree L.clock t n * (((L.T n).Y (i.val+1) : ℤ) - (L.T n).X (i.val+1))

/-- Either a translated replacement or a translated difference. -/
def primeEntry : Choice r k → ℕ → ℤ := Sum.elim L.move (Function.uncurry L.diff)

/-- Positivity of the entries before translation. -/
theorem entry_pos (s : Row r) (n : ℕ) : 0 < L.entry s n := by
  rcases s with (_|_)|i
  · exact (L.T n).first
  · exact (L.T n).second
  · exact (L.T n).positive i

/-- Translation preserves positivity. -/
theorem real_pos (j : Slot r k) (n : ℕ) : 0 < L.realEntry j n :=
  Nat.mul_pos (by positivity) (L.entry_pos j.1 n)

/-- The dyadic divisor used at two. -/
theorem real_dvd (j : Slot r k) (n : ℕ) : 2 ^ L.shift j n ∣ L.realEntry j n :=
  dvd_mul_right _ _

/-- The cumulative ternary power divides a translated replacement. -/
theorem move_dvd (j : Slot r k) (n : ℕ) : (3 : ℤ) ^ (L.T n).N (level j) ∣ L.move j n := by
  apply dvd_mul_of_dvd_right
  rcases j with ⟨b|i,e⟩
  · simp [level, layer, (L.T n).initial]
  · change (3 : ℤ) ^ (L.T n).N (i.val+1) ∣ -((L.T n).X (i.val+1) : ℤ)
    rw [dvd_neg]
    exact_mod_cast (L.T n).ternaryX _ i.isLt

/-- The cumulative ternary power divides a translated difference. -/
theorem diff_dvd (i : Fin r) (t : Powers (Dial r) k) (n : ℕ) :
    (3 : ℤ) ^ (L.T n).N (i.val+1) ∣ L.diff i t n := by
  apply dvd_mul_of_dvd_right
  apply dvd_sub
  · exact_mod_cast (L.T n).ternaryY _ i.isLt
  · exact_mod_cast (L.T n).ternaryX _ i.isLt

/-- Evaluation of a slot as a rational translate. -/
theorem real_eq (j : Slot r k) :
    natSeq (L.realEntry j) = mono L.clock j.2 * natSeq (L.entry j.1) :=
  natSeq_mul _ _

/-- Evaluation of a translated negative first state. -/
theorem move_eq (i : Fin r) (e : Terms r k (i.val+1)) :
    intSeq (L.move (k := k) ⟨.inr i, e⟩) =
      -(mono L.clock e * natSeq (L.track false (i.val+1))) := by
  unfold mono natSeq intSeq
  rw [← map_mul, ← map_neg]
  congr 1
  ext n
  simp [move, shift, replace, track, layer]

/-- The origins are unchanged under replacement. -/
theorem move_origin (b : Bool) (e : Terms r k 0) :
    intSeq (L.move (k := k) ⟨.inl b, e⟩) = natSeq (L.realEntry (k := k) ⟨.inl b, e⟩) := by
  unfold natSeq intSeq
  congr 1

/-- Evaluation of a translated difference in the rational vector space. -/
theorem diff_eq (i : Fin r) (e : Powers (Dial r) k) :
    intSeq (L.diff i e) = (natSeq (L.track true (i.val+1)) -
      natSeq (L.track false (i.val+1))) * mono L.clock e := by
  unfold mono natSeq intSeq
  rw [← map_sub, ← map_mul]
  congr 1
  ext n
  simp [diff, track, mul_comm]

/-- Every difference spans exactly one copy of the small monomial space. -/
theorem diff_rank (i : Fin r) :
    dimBox L.clock k ≤ finrank ℚ (span ℚ (Set.range fun e : Powers (Dial r) k =>
      intSeq (L.diff i e))) := by
  let D := natSeq (L.track true (i.val+1)) - natSeq (L.track false (i.val+1))
  have hD : D ≠ 0 := sub_ne_zero.mpr
    (natSeq_ne fun n => ((L.T n).distinct _ i.isLt).symm)
  have he : (fun e : Powers (Dial r) k => intSeq (L.diff i e)) =
      (fun e : Powers (Dial r) k => D * mono L.clock e) := funext (L.diff_eq i)
  rw [he, dimBox_mul L.clock k hD]

end Laps

end

end SyracuseQuotient

/-!
# Backward propagation through the translated rows

Both recursions have a common offset. Their difference is already
in the span of strictly earlier levels. The same triangular identity
controls each replacement at the ternary place.
-/

set_option autoImplicit false

namespace SyracuseQuotient

open Filter SyracuseRotation Module Submodule

noncomputable section

namespace Laps

variable {r k : ℕ} (L : Laps r)

/-- A rational vector for each selected real coordinate. -/
def vec (j : Slot r k) := natSeq (L.realEntry j)

/-- The real span up to a given depth. -/
def prefixSpace (k j : ℕ) : Submodule ℚ Scalar :=
  span ℚ (L.vec '' {s : Slot r k | level s ≤ j})

/-- Prefix spans are nested. -/
theorem prefix_mono {j J : ℕ} (h : j ≤ J) : L.prefixSpace k j ≤ L.prefixSpace k J :=
  span_mono (Set.image_mono (fun _ hs => Nat.le_trans hs h))

/-- Every admitted monomial times its base belongs to the appropriate prefix. -/
theorem slot_mem (s : Row r) (e : Terms r k (layer s)) :
    mono L.clock e * natSeq (L.entry s) ∈ L.prefixSpace k (layer s) := by
  refine subset_span ⟨⟨s,e⟩, Nat.le_refl (layer s), ?_⟩
  exact L.real_eq (k := k) ⟨s,e⟩

/-- Both recurrence relations, read as equalities of germs. -/
theorem track_step (i : Fin r) (b : Bool) :
    natSeq (L.track b (i.val+1)) + natSeq (L.entry (.inr i)) =
      natSeq (fun n => 2 ^ L.clock (b,i) n) * natSeq (L.track b i.val) := by
  rw [← natSeq_mul, ← natSeq_add]
  congr 1
  funext n
  cases b
  · exact (L.T n).left i
  · exact (L.T n).right i

/-- A one-step translate is a legal translate at the preceding depth. -/
theorem lower_slot {q : ℕ} (i : Fin r) (b : Bool) (e : Powers (Dial r) q)
    (hq : q < k+r-i.val) :
    ∃ e' : Terms r k i.val, mono L.clock e' * natSeq (L.track b i.val) =
      mono L.clock e * (natSeq (L.track b (i.val+1)) + natSeq (L.entry (.inr i))) := by
  obtain ⟨e', he⟩ := mono_mul L.clock e (b,i) hq
  exact ⟨e', by rw [L.track_step, he, mul_assoc]⟩

/-- All translated track states lie in the corresponding prefix span. -/
theorem track_mem (j : ℕ) (hj : j ≤ r) (b : Bool) (e : Terms r k j) :
    mono L.clock e * natSeq (L.track b j) ∈ L.prefixSpace k j := by
  induction j with
  | zero => exact L.slot_mem (k := k) (.inl b) e
  | succ j ih =>
    let i : Fin r := ⟨j,hj⟩
    obtain ⟨e', he⟩ := L.lower_slot (k := k) i b e (by change k+r-(j+1) < k+r-j; omega)
    have h := L.prefix_mono (Nat.le_succ j) (ih (by omega) e')
    change mono L.clock e' * natSeq (L.track b i.val) ∈ _ at h
    rw [he, mul_add] at h
    have ho := L.slot_mem (k := k) (.inr i) e
    have hh := (L.prefixSpace k (j+1)).sub_mem h ho
    erw [add_sub_cancel_right] at hh
    exact hh

/-- One translated state plus offset has strictly lower depth. -/
theorem prev_mem {q : ℕ} (i : Fin r) (b : Bool) (e : Powers (Dial r) q)
    (hq : q < k+r-i.val) :
    mono L.clock e * natSeq (L.track b (i.val+1)) +
    mono L.clock e * natSeq (L.entry (.inr i)) ∈ L.prefixSpace k i.val := by
  obtain ⟨e', he⟩ := L.lower_slot i b e hq
  rw [← mul_add, ← he]
  exact L.track_mem i.val i.isLt.le b e'

/-- Each replacement differs from its original slot by an earlier vector. -/
theorem move_lower (j : Slot r k) :
    intSeq (L.move j) - L.vec j ∈ span ℚ (L.vec '' {l : Slot r k | level l < level j}) := by
  rcases j with ⟨b|i,e⟩
  · rw [L.move_origin (k := k) b e]
    rw [vec, sub_self]
    exact Submodule.zero_mem _
  · have h := L.prev_mem (k := k) i false e
      (by change k+r-(i.val+1) < k+r-i.val; omega)
    have he : {l : Slot r k | level l < level (k := k) ⟨.inr i,e⟩} =
        {l : Slot r k | level l ≤ i.val} := by
      ext l
      exact Nat.lt_succ_iff
    rw [he, L.move_eq (k := k) i e, vec, L.real_eq, sub_eq_add_neg, ← neg_add]
    exact (L.prefixSpace k i.val).neg_mem h

/-- Subtracting the recurrences cancels the offset at every depth. -/
theorem diff_lower (i : Fin r) (e : Powers (Dial r) k) :
    intSeq (L.diff i e) ∈ L.prefixSpace k i.val := by
  have hq : k < k+r-i.val := by omega
  have h := (L.prefixSpace k i.val).sub_mem (L.prev_mem i true e hq)
    (L.prev_mem i false e hq)
  rw [add_sub_add_right_eq_sub] at h
  rw [L.diff_eq i e, mul_comm, mul_sub]
  exact h

end Laps

end

end SyracuseQuotient

/-!
# Basis selection for finite families with ordered weights
-/

set_option autoImplicit false

namespace SyracuseQuotient

open scoped BigOperators

/-- One independent subfamily spans the original family at every weight threshold. -/
theorem exists_threshold_basis {ι M : Type} [AddCommGroup M] [Module ℚ M]
    (s : Finset ι) (v : ι → M) (w : ι → ℕ) :
    ∃ b : Finset ι, b ⊆ s ∧ LinearIndependent ℚ (fun i : b => v i) ∧
      ∀ j : ℕ, Submodule.span ℚ (v '' {i | i ∈ b ∧ j ≤ w i}) =
        Submodule.span ℚ (v '' {i | i ∈ s ∧ j ≤ w i}) := by
  classical
  refine Finset.strongInductionOn s ?_
  intro s ih
  rcases s.eq_empty_or_nonempty with rfl | hs
  · exact ⟨∅, Finset.Subset.rfl, linearIndependent_empty_type, fun _ => rfl⟩
  obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image s w hs
  obtain ⟨b₀, hb₀, hli₀, hspan₀⟩ := ih (s.erase a) (Finset.erase_ssubset ha)
  obtain ⟨b, hkeep, hbound, hli, hav⟩ :
      ∃ b : Finset ι, b₀ ⊆ b ∧ b ⊆ insert a b₀ ∧
        LinearIndependent ℚ (fun i : b => v i) ∧ v a ∈ Submodule.span ℚ (v '' (b : Set ι)) := by
    by_cases hv : v a ∈ Submodule.span ℚ (v '' (b₀ : Set ι))
    · exact ⟨b₀, Finset.Subset.rfl, Finset.subset_insert _ _, hli₀, hv⟩
    · have hn : a ∉ (b₀ : Set ι) := fun h => Finset.notMem_erase a s (hb₀ h)
      refine ⟨insert a b₀, Finset.subset_insert _ _, Finset.Subset.rfl, ?_, ?_⟩
      · change LinearIndepOn ℚ v ((insert a b₀ : Finset ι) : Set ι)
        rw [Finset.coe_insert]
        exact (linearIndepOn_insert hn).mpr ⟨hli₀, hv⟩
      · exact Submodule.subset_span ⟨a, Finset.mem_insert_self _ _, rfl⟩
  have hb : b ⊆ s :=
    hbound.trans (Finset.insert_subset ha (hb₀.trans (Finset.erase_subset _ _)))
  refine ⟨b, hb, hli, fun j => le_antisymm (Submodule.span_mono ?_) ?_⟩
  · exact Set.image_mono fun i hi => ⟨hb hi.1, hi.2⟩
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, ⟨hi, hj⟩, rfl⟩
    rcases eq_or_ne i a with rfl | hne
    · have hsub : (b : Set ι) ⊆ {k | k ∈ b ∧ j ≤ w k} :=
        fun k hk => ⟨hk, hj.trans (hmin k (hb hk))⟩
      exact (Submodule.span_mono (Set.image_mono hsub)) hav
    · have hv : v i ∈ Submodule.span ℚ (v '' {k | k ∈ s.erase a ∧ j ≤ w k}) :=
        Submodule.subset_span ⟨i, ⟨Finset.mem_erase.mpr ⟨hne, hi⟩, hj⟩, rfl⟩
      rw [← hspan₀ j] at hv
      have hsub : {k | k ∈ b₀ ∧ j ≤ w k} ⊆ {k | k ∈ b ∧ j ≤ w k} :=
        fun _ hk => ⟨hkeep hk.1, hk.2⟩
      exact (Submodule.span_mono (Set.image_mono hsub)) hv

/-- The threshold span of an independent family has dimension equal to its threshold count. -/
private theorem threshold_finrank {ι M : Type} [AddCommGroup M] [Module ℚ M]
    (b : Finset ι) (v : ι → M) (w : ι → ℕ)
    (hli : LinearIndependent ℚ (fun i : b => v i)) (i : ℕ) :
    Module.finrank ℚ (Submodule.span ℚ (v '' {j | j ∈ b ∧ i ≤ w j})) =
      (b.filter fun j => i ≤ w j).card := by
  let t := b.filter fun j => i ≤ w j
  let f (j : t) : b := ⟨j, Finset.filter_subset _ _ j.property⟩
  have hf : Function.Injective f :=
    fun _ _ h => Subtype.ext (congrArg (fun j : b => (j : ι)) h)
  have ht : LinearIndependent ℚ (fun j : t => v j) := hli.comp f hf
  have hset : Set.range (fun j : t => v j) = v '' {j | j ∈ b ∧ i ≤ w j} := by
    ext x
    constructor
    · rintro ⟨⟨j, hj⟩, rfl⟩
      exact ⟨j, Finset.mem_filter.mp hj, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨⟨j, Finset.mem_filter.mpr hj⟩, rfl⟩
  rw [← hset]
  simpa only [Fintype.card_coe] using finrank_span_eq_card ht

/-- A sum of monotone weights is a sum of their successive differences over thresholds. -/
private theorem sum_threshold_weights {ι : Type} (s : Finset ι) (w : ι → ℕ)
    (F : ℕ → ℕ) (hF : Monotone F) (hF₀ : F 0 = 0)
    (B : ℕ) (hB : ∀ j ∈ s, w j ≤ B) :
    (∑ j ∈ s, F (w j)) =
      ∑ i ∈ Finset.range B, (s.filter fun j => i + 1 ≤ w j).card * (F (i + 1) - F i) := by
  have htel (a : ℕ) : (∑ i ∈ Finset.range a, (F (i + 1) - F i)) = F a := by
    induction a with
    | zero => simpa using hF₀.symm
    | succ a ih =>
      rw [Finset.sum_range_succ, ih]
      have hle : F a ≤ F (a + 1) := hF (Nat.le_succ _)
      omega
  have hsplit (a : ℕ) (ha : a ≤ B) :
      F a = ∑ i ∈ Finset.range B, if i + 1 ≤ a then F (i + 1) - F i else 0 := by
    rw [← Finset.sum_filter]
    have hf : (Finset.range B).filter (fun i => i + 1 ≤ a) = Finset.range a := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hf, htel]
  calc
    _ = ∑ j ∈ s, ∑ i ∈ Finset.range B, if i + 1 ≤ w j then F (i + 1) - F i else 0 :=
      Finset.sum_congr rfl fun j hj => hsplit (w j) (hB j hj)
    _ = ∑ i ∈ Finset.range B, ∑ j ∈ s, if i + 1 ≤ w j then F (i + 1) - F i else 0 :=
      Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.cast_id]

/-- A threshold basis dominates any family whose threshold counts fit the corresponding spans. -/
theorem weighted_threshold_basis_le {ι M β : Type} [AddCommGroup M] [Module ℚ M] [Fintype β]
    (s b : Finset ι) (v : ι → M) (w : ι → ℕ) (hb : b ⊆ s)
    (hli : LinearIndependent ℚ (fun i : b => v i))
    (hs : ∀ i : ℕ, Submodule.span ℚ (v '' {j | j ∈ b ∧ i ≤ w j}) =
      Submodule.span ℚ (v '' {j | j ∈ s ∧ i ≤ w j}))
    (l : β → ℕ) (hr : ∀ i : ℕ, 0 < i →
      Fintype.card {j : β // i ≤ l j} ≤ Module.finrank ℚ (Submodule.span ℚ (v '' {j | j ∈ s ∧ i ≤ w j})))
    (N : ℕ → ℕ) (hN : Monotone N) (hN₀ : N 0 = 0) :
    (∑ j ∈ b, N (w j)) ≥ ∑ j : β, N (l j) := by
  let B := max (s.sup w) (Finset.univ.sup l)
  have hbw (j : ι) (hj : j ∈ b) : w j ≤ B :=
    (Finset.le_sup (hb hj)).trans (le_max_left _ _)
  have hbl (j : β) (hj : j ∈ Finset.univ) : l j ≤ B :=
    (Finset.le_sup hj).trans (le_max_right _ _)
  rw [sum_threshold_weights b w N hN hN₀ B hbw,
    sum_threshold_weights Finset.univ l N hN hN₀ B hbl]
  refine Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ ?_
  rw [← Fintype.card_subtype, ← threshold_finrank b v w hli, hs]
  exact hr _ (Nat.succ_pos _)

end SyracuseQuotient

/-!
# Paired bases for triangular substitutions
-/

set_option autoImplicit false

namespace SyracuseQuotient

open Module Submodule

open scoped BigOperators

/-- The transformed vectors together with the vectors supplied at each layer. -/
def triangleVector {ι κ M : Type} {r : ℕ} (x : ι → M) (u : Fin r → κ → M) :
    ι ⊕ (Fin r × κ) → M :=
  Sum.elim x (Function.uncurry u)

/-- Each layer contributes candidates of weight one more than its index. -/
def triangleWeight {ι κ : Type} {r : ℕ} (w : ι → ℕ) : ι ⊕ (Fin r × κ) → ℕ :=
  Sum.elim w (fun a => a.1.val + 1)

/-- The span of the vectors strictly below a weight. -/
private def prefixSpan {ι M : Type} [AddCommGroup M] [Module ℚ M]
    (w : ι → ℕ) (v : ι → M) (i : ℕ) : Submodule ℚ M :=
  span ℚ (v '' {j | w j < i})

/-- Prefix spans increase with their cutoff. -/
private theorem prefix_mono {ι M : Type} [AddCommGroup M] [Module ℚ M]
    (w : ι → ℕ) (v : ι → M) : Monotone (prefixSpan w v) :=
  fun _ _ hij => span_mono (Set.image_mono fun _ hj => lt_of_lt_of_le hj hij)

/-- A triangular replacement preserves every prefix span. -/
private theorem prefix_triangle {ι M : Type} [AddCommGroup M] [Module ℚ M]
    (w : ι → ℕ) (v x : ι → M) (hx : ∀ j, x j - v j ∈ prefixSpan w v (w j)) (i : ℕ) :
    prefixSpan w x i = prefixSpan w v i := by
  induction i with
  | zero => simp [prefixSpan]
  | succ i ih =>
    have hdiff (j : ι) (hj : w j < i + 1) : x j - v j ∈ prefixSpan w v i :=
      prefix_mono w v (Nat.le_of_lt_succ hj) (hx j)
    apply le_antisymm
    · apply span_le.mpr
      rintro _ ⟨j, hj, rfl⟩
      have hv : v j ∈ prefixSpan w v (i + 1) := subset_span ⟨j, hj, rfl⟩
      have hsub := prefix_mono w v (Nat.le_succ i) (hdiff j hj)
      change x j ∈ prefixSpan w v (i + 1)
      simpa only [sub_add_cancel] using (prefixSpan w v (i + 1)).add_mem hsub hv
    · apply span_le.mpr
      rintro _ ⟨j, hj, rfl⟩
      have hx' : x j ∈ prefixSpan w x (i + 1) := subset_span ⟨j, hj, rfl⟩
      have hsub := prefix_mono w x (Nat.le_succ i) (ih.symm ▸ hdiff j hj)
      change v j ∈ prefixSpan w x (i + 1)
      simpa only [sub_sub_cancel] using (prefixSpan w x (i + 1)).sub_mem hx' hsub

/-- Imaging a restricted family records membership of its original indices. -/
private theorem image_subfamily {ι M : Type} (b : Finset ι) (v : ι → M) (p : ι → Prop) :
    (fun j : b => v j) '' {j : b | p j} = v '' {j | j ∈ b ∧ p j} := by
  ext y
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, ⟨j.property, hj⟩, rfl⟩
  · rintro ⟨j, ⟨hj, hp⟩, rfl⟩
    exact ⟨⟨j, hj⟩, hp, rfl⟩

/-- A prefix covering all weights is the span of the entire family. -/
private theorem prefix_full {ι M : Type} [AddCommGroup M] [Module ℚ M]
    (w : ι → ℕ) (v : ι → M) (i : ℕ) (hi : ∀ j, w j < i) :
    prefixSpan w v i = span ℚ (Set.range v) := by
  unfold prefixSpan
  have hset : {j | w j < i} = Set.univ := Set.eq_univ_of_forall hi
  rw [hset, Set.image_univ]

/-- The selected original vectors and selected candidate vectors satisfy a uniform weighted comparison. -/
theorem paired_threshold_bases {ι κ M : Type} [Fintype ι] [Fintype κ]
    [AddCommGroup M] [Module ℚ M] {r d : ℕ} (w : ι → ℕ) (v x : ι → M) (u : Fin r → κ → M)
    (hw : ∀ j, w j ≤ r)
    (hx : ∀ j, x j - v j ∈ span ℚ (v '' {l | w l < w j}))
    (hu : ∀ i : Fin r, ∀ t, u i t ∈ span ℚ (v '' {l | w l ≤ i.val}))
    (hd : ∀ i, d ≤ finrank ℚ (span ℚ (Set.range (u i)))) :
    ∃ b : Finset ι, ∃ a : Finset (ι ⊕ (Fin r × κ)),
      LinearIndependent ℚ (fun j : b => v j) ∧
      LinearIndependent ℚ (fun j : a => triangleVector x u j) ∧
      (∀ j, triangleVector x u j ∈ span ℚ (Set.range (fun i : b => v i))) ∧
      Fintype.card a = Fintype.card b ∧
      ∀ N : ℕ → ℕ, Monotone N → N 0 = 0 →
        (∑ j : b, N (w j)) + d * N r ≤ ∑ j : a, N (triangleWeight w (j : ι ⊕ (Fin r × κ))) := by
  classical
  obtain ⟨b, _, hb, hbflag⟩ := exists_threshold_basis Finset.univ v (fun j => r - w j)
  let wb (j : b) := w j
  let vb (j : b) := v j
  let xb (j : b) := x j
  have hlo (i : ℕ) : prefixSpan wb vb i = prefixSpan w v i := by
    unfold prefixSpan
    rw [image_subfamily b v (fun j => w j < i)]
    cases i with
    | zero => simp
    | succ i =>
      have hcut (j : ι) : w j < i + 1 ↔ r - i ≤ r - w j := by
        have hj := hw j
        omega
      simpa only [Finset.mem_univ, true_and, wb, hcut] using hbflag (r - i)
  have hxB (j : b) : xb j - vb j ∈ prefixSpan wb vb (wb j) := by
    rw [hlo]
    exact hx j
  have hlowx (i : ℕ) : prefixSpan wb xb i = prefixSpan w v i :=
    (prefix_triangle wb vb xb hxB i).trans (hlo i)
  have hwb (j : b) : wb j < r + 1 := Nat.lt_succ_of_le (hw j)
  have hwall (j : ι) : w j < r + 1 := Nat.lt_succ_of_le (hw j)
  have hvb : span ℚ (Set.range vb) = span ℚ (Set.range v) := by
    simpa only [prefix_full wb vb (r + 1) hwb, prefix_full w v (r + 1) hwall]
      using hlo (r + 1)
  have hxb : span ℚ (Set.range xb) = span ℚ (Set.range v) := by
    simpa only [prefix_full wb xb (r + 1) hwb, prefix_full w v (r + 1) hwall]
      using hlowx (r + 1)
  have hxfull : span ℚ (Set.range x) = span ℚ (Set.range v) := by
    simpa only [prefix_full _ _ (r + 1) (fun j => Nat.lt_succ_of_le (hw j))]
      using prefix_triangle w v x hx (r + 1)
  have hixb : LinearIndependent ℚ xb := by
    apply linearIndependent_iff_card_eq_finrank_span.mpr
    change Fintype.card b = finrank ℚ (span ℚ (Set.range xb))
    rw [hxb, ← hvb, finrank_span_eq_card hb]
  let cand := triangleVector x u
  let weight : ι ⊕ (Fin r × κ) → ℕ := triangleWeight w
  have hmem (j) : cand j ∈ span ℚ (Set.range vb) := by
    rw [hvb]
    cases j with
    | inl j =>
      rw [← hxfull]
      exact subset_span (Set.mem_range_self j)
    | inr z =>
      exact (span_mono (Set.image_subset_range _ _)) (hu z.1 z.2)
  have hfull : span ℚ (Set.range cand) = span ℚ (Set.range vb) := by
    apply le_antisymm (span_le.mpr (Set.range_subset_iff.mpr hmem))
    rw [hvb, ← hxb]
    refine span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    exact subset_span ⟨Sum.inl (j : ι), rfl⟩
  obtain ⟨a, ha, hia, haflag⟩ := exists_threshold_basis Finset.univ cand weight
  have haFull : span ℚ (Set.range (fun j : a => cand j)) = span ℚ (Set.range vb) := by
    have he := image_subfamily a cand (fun _ => True)
    simp only [Set.ofPred_true, Set.image_univ, and_true] at he
    simpa only [Nat.zero_le, and_true, Finset.mem_univ, Set.ofPred_true, Set.image_univ,
      ← he, hfull] using haflag 0
  have hacard : Fintype.card a = Fintype.card b := by
    rw [← finrank_span_eq_card hia, haFull, finrank_span_eq_card hb]
  let l : b ⊕ Fin d → ℕ := Sum.elim wb (fun _ => r)
  have hrank (i : ℕ) (hi : 0 < i) :
      Fintype.card {j : b ⊕ Fin d // i ≤ l j} ≤
        finrank ℚ (span ℚ (cand '' {j | j ∈ Finset.univ ∧ i ≤ weight j})) := by
    by_cases hir : i ≤ r
    · let p : Fin r := ⟨i - 1, by omega⟩
      let Tail := {j : b // i ≤ wb j}
      let T := span ℚ (Set.range (fun j : Tail => xb j))
      let U := span ℚ (Set.range (u p))
      let C := span ℚ (cand '' {j | j ∈ Finset.univ ∧ i ≤ weight j})
      have hpi : p.val + 1 = i := by dsimp [p]; omega
      have htrange : Set.range (fun j : Tail => xb j) = xb '' {j : b | i ≤ wb j} := by
        ext z
        constructor
        · rintro ⟨j, rfl⟩
          exact ⟨j, j.property, rfl⟩
        · rintro ⟨j, hj, rfl⟩
          exact ⟨⟨j, hj⟩, rfl⟩
      have hUlo : U ≤ prefixSpan wb xb i := by
        rw [hlowx]
        refine span_le.mpr ?_
        rintro _ ⟨t, rfl⟩
        have hsets : {j | w j ≤ p.val} = {j | w j < i} := by
          ext j
          change w j ≤ p.val ↔ w j < i
          omega
        change u p t ∈ span ℚ (v '' {j | w j < i})
        rw [← hsets]
        exact hu p t
      have hdisj : Disjoint T U := by
        refine Disjoint.mono_right hUlo ?_
        rw [show T = span ℚ (xb '' {j : b | i ≤ wb j}) from congrArg (span ℚ) htrange]
        apply hixb.disjoint_span_image
        apply Set.disjoint_left.mpr
        intro j h₁ h₂
        exact (not_lt_of_ge (show i ≤ wb j from h₁)) h₂
      have hTC : T ≤ C := by
        refine span_le.mpr ?_
        rintro _ ⟨j, rfl⟩
        exact subset_span ⟨Sum.inl (j.val : ι), ⟨Finset.mem_univ _, j.property⟩, rfl⟩
      have hUC : U ≤ C := by
        refine span_le.mpr ?_
        rintro _ ⟨t, rfl⟩
        refine subset_span ⟨Sum.inr (p, t), ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        exact hpi.symm.le
      let : Module.Finite ℚ T := Module.Finite.span_of_finite _ (Set.finite_range _)
      let : Module.Finite ℚ U := Module.Finite.span_of_finite _ (Set.finite_range _)
      let : Module.Finite ℚ C := Module.Finite.span_of_finite _ ((Set.toFinite _).image _)
      have hdim := finrank_sup_add_finrank_inf_eq T U
      rw [hdisj.eq_bot, finrank_bot, add_zero] at hdim
      have hTcard : finrank ℚ T = Fintype.card Tail :=
        finrank_span_eq_card (hixb.comp Subtype.val Subtype.val_injective)
      have hsum : Fintype.card Tail + d ≤ finrank ℚ C := calc
        _ ≤ finrank ℚ T + finrank ℚ U := by rw [hTcard]; exact Nat.add_le_add_left (hd p) _
        _ = finrank ℚ (T ⊔ U : Submodule ℚ M) := hdim.symm
        _ ≤ _ := finrank_mono (sup_le hTC hUC)
      have hcard : Fintype.card {j : b ⊕ Fin d // i ≤ l j} = Fintype.card Tail + d := by
        rw [Fintype.card_congr (Equiv.subtypeSum (p := fun j => i ≤ l j)), Fintype.card_sum]
        change Fintype.card Tail + Fintype.card {j : Fin d // i ≤ r} = _
        simp [hir]
      rw [hcard]
      exact hsum
    · let : IsEmpty {j : b ⊕ Fin d // i ≤ l j} := ⟨fun j => hir (j.property.trans (by
          rcases j.val with j | j
          · exact hw j
          · exact le_rfl))⟩
      simp
  refine ⟨b, a, hb, hia, hmem, hacard, ?_⟩
  intro N hN hN₀
  have hm := weighted_threshold_basis_le Finset.univ a cand weight ha hia haflag l hrank N hN hN₀
  rw [Fintype.sum_sum_type, ← Finset.sum_coe_sort] at hm
  simpa [l, wb, cand, weight, nsmul_eq_mul] using hm

end SyracuseQuotient

/-!
# Simultaneous choices at the three places

The two index sets are independent of the sampling index. Cumulative
lengths can then be substituted into the flag inequality on each lap.
-/

set_option autoImplicit false

namespace SyracuseQuotient

open Filter SyracuseRotation Module Submodule

noncomputable section

namespace Laps

variable {r k : ℕ} (L : Laps r)

/-- The depth of any candidate at the ternary place. -/
def depth : Choice r k → ℕ :=
  triangleWeight (r := r) (κ := Powers (Dial r) k) (level (r := r) (k := k))

/-- Ternary divisibility of the full candidate family. -/
theorem prime_dvd (j : Choice r k) (n : ℕ) :
    (3 : ℤ) ^ (L.T n).N (depth j) ∣ L.primeEntry j n := by
  rcases j with i|⟨i,e⟩
  · exact L.move_dvd i n
  · exact L.diff_dvd i e n

/-- The candidates have the required triangular form as rational germs. -/
private theorem prime_vector (j : Choice r k) :
    triangleVector (fun s : Slot r k => intSeq (L.move s))
      (fun i e => intSeq (L.diff (k := k) i e)) j = intSeq (L.primeEntry j) := by
  rcases j with s|⟨i,e⟩ <;> rfl

/-- The pair of finite rational bases, with its valuation gain on each lap. -/
theorem select (k : ℕ) :
    ∃ b : Finset (Slot r k), ∃ a : Finset (Choice r k),
      LinearIndependent ℚ (fun j : b => natSeq (L.realEntry j.val)) ∧
      LinearIndependent ℚ (fun j : a => intSeq (L.primeEntry j.val)) ∧
      (∀ j : a, intSeq (L.primeEntry j.val) ∈
        span ℚ (Set.range fun i : b => natSeq (L.realEntry i.val))) ∧
      Fintype.card a = Fintype.card b ∧
      ∀ n, (∑ j : b, (L.T n).N (level j.val)) + dimBox L.clock k * L.p n ≤
        ∑ j : a, (L.T n).N (depth j.val) := by
  classical
  obtain ⟨b,a,hb,ha,hs,hc,hw⟩ := paired_threshold_bases
    (d := dimBox L.clock k) (level (r := r) (k := k)) L.vec
    (fun j => intSeq (L.move j)) (fun i e => intSeq (L.diff (k := k) i e))
    (fun j => layer_le j.1) L.move_lower L.diff_lower L.diff_rank
  refine ⟨b,a,hb,?_,?_,hc,?_⟩
  · have he := funext (fun j : a => L.prime_vector j.val)
    rwa [← he]
  · intro j
    rw [← L.prime_vector j.val]
    exact hs j.val
  · intro n
    have h := hw (L.T n).N (L.T n).ordered (L.T n).initial
    rw [(L.T n).terminal] at h
    exact h

end Laps

end

end SyracuseQuotient

/-!
# Real coordinate costs

The number of independent translates of a row is bounded by the common
box dimension. The unshifted factors then spend at most the product of
the track budgets.
-/

set_option autoImplicit false

namespace SyracuseQuotient

open Module Submodule

namespace Laps

/-- Remove the ternary depth charge from the bound on a row. -/
private def rowCost {r p B : ℕ} (T : Tracks r p B) : Row r → ℕ
  | .inl false => T.X 0
  | .inl true => T.Y 0
  | .inr i => 2^(B+T.w i)

/-- The cost of a row is at least one. -/
private theorem rowCost_pos {r p B : ℕ} (T : Tracks r p B) (s : Row r) :
    0 < rowCost T s := by
  rcases s with (_|_)|i
  · exact T.first
  · exact T.second
  · simp only [rowCost]
    positivity

/-- The unshifted entry pays its depth and its row cost. -/
private theorem entry_le_rowCost {r : ℕ} (L : Laps r) (s : Row r) (n : ℕ) :
    L.entry s n ≤ 3^(L.T n).N (layer s) * rowCost (L.T n) s := by
  rcases s with (_|_)|i
  · simp [entry, track, layer, rowCost, (L.T n).initial]
  · simp [entry, track, layer, rowCost, (L.T n).initial]
  · exact (L.T n).offset i

/-- The product of all row costs uses only the two origin bounds and the excess budget. -/
private theorem rowCost_prod {r p B : ℕ} (T : Tracks r p B) :
    (∏ s : Row r, rowCost T s) * 4^p ≤ 9^p * 2^((2+2*r)*B) := by
  have hprod : (∏ s : Row r, rowCost T s) =
      (T.Y 0*T.X 0)*2^(r*B+∑ i, T.w i) := by
    rw [Fintype.prod_sum_type, Fintype.prod_bool]
    change (T.Y 0*T.X 0)*(∏ i, (2 : ℕ)^(B+T.w i)) = _
    rw [Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib]
    simp
  rw [hprod]
  calc
    _ = (T.X 0*(T.Y 0*2^p))*(2^(r*B)*2^(p+∑ i, T.w i)) := by
      rw [show (4 : ℕ) = 2*2 by decide, mul_pow, pow_add, pow_add]
      ring
    _ ≤ (2^B*(3^p*2^B))*(2^(r*B)*(3^p*2^(r*B))) :=
      Nat.mul_le_mul (Nat.mul_le_mul T.low T.rise) (Nat.mul_le_mul_left _ T.budget)
    _ = (3^p*3^p)*(2^B*2^B*2^(r*B)*2^(r*B)) := by ring
    _ = _ := by
      rw [← mul_pow, ← pow_add, ← pow_add, ← pow_add]
      congr 2
      ring

/-- Each row contributes at most one box worth of independent slots. -/
private theorem row_card {r k : ℕ} (L : Laps r) (b : Finset (Slot r k))
    (hi : LinearIndependent ℚ (fun j : b => natSeq (L.realEntry j.val))) (s : Row r) :
    (b.filter fun j => j.1 = s).card ≤ dimBox L.clock (k+r) := by
  classical
  let fiber := b.filter fun j => j.1 = s
  let embed (j : fiber) : b := ⟨j.val, (Finset.mem_filter.mp j.property).1⟩
  have hinj : Function.Injective embed := by
    intro x y h
    exact Subtype.ext (congrArg (fun z : b => z.val) h)
  let M := box L.clock (k+r)
  let f (j : fiber) : M := ⟨mono L.clock j.val.2, by
    obtain ⟨e, he⟩ := mono_lift L.clock j.val.2 (Nat.sub_le (k+r) (layer j.val.1))
    exact subset_span ⟨e, he⟩⟩
  let g : M →ₗ[ℚ] Scalar := (LinearMap.mulRight ℚ (natSeq (L.entry s))).comp M.subtype
  have heq : g ∘ f = fun j => natSeq (L.realEntry (embed j).val) := by
    funext j
    change mono L.clock j.val.2 * natSeq (L.entry s) = natSeq (L.realEntry (embed j).val)
    rw [L.real_eq]
    have hs : j.val.1 = s := (Finset.mem_filter.mp j.property).2
    change mono L.clock j.val.2 * natSeq (L.entry s) =
      mono L.clock j.val.2 * natSeq (L.entry j.val.1)
    exact congrArg (fun s' => mono L.clock j.val.2 * natSeq (L.entry s')) hs.symm
  have hgf : LinearIndependent ℚ (g ∘ f) := by
    rw [heq]
    exact hi.comp embed hinj
  have hf : LinearIndependent ℚ f := LinearIndependent.of_comp g hgf
  have hc := hf.fintype_card_le_finrank
  change fiber.card ≤ finrank ℚ M
  simpa only [Fintype.card_coe] using hc

/-- The independent slots spend at most the common box dimension in each row. -/
private theorem slot_cost_prod {r k : ℕ} (L : Laps r) (b : Finset (Slot r k))
    (hi : LinearIndependent ℚ (fun j : b => natSeq (L.realEntry j.val))) (n : ℕ) :
    (∏ j : b, rowCost (L.T n) j.val.1) ≤
      (∏ s : Row r, rowCost (L.T n) s)^dimBox L.clock (k+r) := by
  classical
  let f := rowCost (L.T n)
  change (∏ j : b, f j.val.1) ≤ (∏ s : Row r, f s)^dimBox L.clock (k+r)
  rw [Finset.prod_coe_sort b (fun j : Slot r k => f j.1),
    ← Finset.prod_fiberwise' b (fun j : Slot r k => j.1) f]
  simp only [Finset.prod_const, ← Finset.prod_pow]
  exact Finset.prod_le_prod' fun s _ =>
    Nat.pow_le_pow_right (rowCost_pos (L.T n) s) (row_card L b hi s)

/-- Bound the real-place product by its ternary depths and the row costs. -/
theorem real_cost {r k : ℕ} (L : Laps r) (b : Finset (Slot r k))
    (hi : LinearIndependent ℚ (fun j : b => natSeq (L.realEntry j.val))) (n : ℕ) :
    (∏ j : b, L.entry j.val.1 n) * 4 ^ (L.p n * dimBox L.clock (k+r)) ≤
      3 ^ (∑ j : b, (L.T n).N (level j.val)) *
        (9 ^ (L.p n * dimBox L.clock (k+r)) *
          2 ^ (((2+2*r) * dimBox L.clock (k+r)) * L.B n)) := by
  let D := dimBox L.clock (k+r)
  let h := ∑ j : b, (L.T n).N (level j.val)
  let U := ∏ s : Row r, rowCost (L.T n) s
  have he : (∏ j : b, L.entry j.val.1 n) ≤
      3^h * (∏ j : b, rowCost (L.T n) j.val.1) := by
    calc
      _ ≤ ∏ j : b, 3^(L.T n).N (level j.val) * rowCost (L.T n) j.val.1 :=
        Finset.prod_le_prod' fun j _ => entry_le_rowCost L j.val.1 n
      _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  calc
    _ ≤ (3^h * U^D)*4^(L.p n*D) := Nat.mul_le_mul_right _
      (he.trans (Nat.mul_le_mul_left _ (slot_cost_prod L b hi n)))
    _ = 3^h*((U*4^L.p n)^D) := by rw [mul_pow, ← pow_mul]; ring
    _ ≤ 3^h*((9^L.p n * 2^((2+2*r)*L.B n))^D) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (rowCost_prod (L.T n)) D)
    _ = _ := by
      rw [mul_pow, ← pow_mul, ← pow_mul]
      congr 3
      ring

end Laps

end SyracuseQuotient

/-!
# A common exponential bound for the real coordinates

Only the number of blocks and the box radius enter the exponent
multiplying the total size of a lap.
-/

set_option autoImplicit false

namespace SyracuseQuotient

open Filter SyracuseRotation Module Submodule

noncomputable section

namespace Laps

variable {r k : ℕ} (L : Laps r)

/-- Bounding a ternary power by a dyadic one. -/
private theorem three_power (p : ℕ) : 3^p ≤ (2:ℕ)^(2*p) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left (by decide) _

/-- An individual excess cannot exceed the budget of the full lap. -/
private theorem excess_le {p B : ℕ} (T : Tracks r p B) (i : Fin r) :
    T.w i ≤ 2*p + r*B := by
  have hw : T.w i ≤ ∑ j, T.w j :=
    Finset.single_le_sum (f := T.w) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
    (2 : ℕ) ^ T.w i ≤ 2 ^ (p + ∑ j, T.w j) :=
      Nat.pow_le_pow_right (by decide) (hw.trans (Nat.le_add_left _ _))
    _ ≤ 3 ^ p * 2 ^ (r*B) := T.budget
    _ ≤ 2 ^ (2*p) * 2 ^ (r*B) := Nat.mul_le_mul_right _ (three_power p)
    _ = _ := (pow_add _ _ _).symm

/-- Uniform height of the unshifted origins and offsets. -/
private theorem entry_bound (s : Row r) (n : ℕ) :
    L.entry s n ≤ 2 ^ ((r+5)*(L.p n + L.B n)) := by
  let T := L.T n
  have hbase : 3^(L.p n) * 2^(L.B n) ≤ 2 ^ ((r+5)*(L.p n + L.B n)) := by
    apply (Nat.mul_le_mul_right (2^L.B n) (three_power (L.p n))).trans
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by nlinarith)
  rcases s with (_|_)|i
  · exact T.low.trans ((Nat.le_mul_of_pos_left _ (by positivity : 0 < 3^L.p n)).trans hbase)
  · exact (Nat.le_mul_of_pos_right _ (by positivity : 0 < 2^L.p n)).trans
      (T.rise.trans hbase)
  · have ht : T.N (i.val+1) ≤ L.p n := (T.ordered i.isLt).trans_eq T.terminal
    have hn := (Nat.pow_le_pow_right (by decide : 0 < 3) ht).trans (three_power (L.p n))
    apply (T.offset i).trans
    apply (Nat.mul_le_mul_right _ hn).trans
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by nlinarith [excess_le T i])

/-- A uniform coefficient for the growth of every translated slot. -/
def cap (r k : ℕ) := Fintype.card (Dial r) * (k+r) * 6 + (r+5)

/-- Every selected real coordinate is below one exponential majorant. -/
theorem real_bound (j : Slot r k) (n : ℕ) :
    L.realEntry j n ≤ 2 ^ (cap r k * (L.p n + L.B n)) := by
  have hclock (i : Dial r) : L.clock i n ≤ 6 * (L.p n + L.B n) := by
    unfold clock
    split
    · exact (L.T n).boundV i.2
    · exact (L.T n).boundU i.2
  have hd : L.shift j n ≤ Fintype.card (Dial r) * (k+r) * 6 * (L.p n + L.B n) := by
    apply (degree_le L.clock j.2 n _ hclock).trans
    rw [mul_assoc, mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
  unfold cap
  rw [add_mul, pow_add]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hd) (L.entry_bound j.1 n)

end Laps

end

end SyracuseQuotient

/-!
# The input to the three-place argument

The first proposition states the general p-adic subspace theorem in
the same form as Prove2Me. The second is its required arithmetic
consequence for positive integer triples.
-/

set_option autoImplicit false

namespace SyracuseSparse

/-- Integer-vector formulation with real and p-adic algebraic forms. -/
def subspace : Prop :=
  ∀ (n : ℕ) (_hn : 2 ≤ n)
    (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (L_inf : Matrix (Fin n) (Fin n) ℝ)
    (_hL_inf_alg : ∀ i j, IsAlgebraic ℚ (L_inf i j))
    (_hL_inf_det : L_inf.det ≠ 0)
    (L_p : ∀ p : ℕ, [Fact p.Prime] → Matrix (Fin n) (Fin n) ℚ_[p])
    (_hL_p_alg : ∀ (p : ℕ) [Fact p.Prime], p ∈ S → ∀ i j, IsAlgebraic ℚ (L_p p i j))
    (_hL_p_det : ∀ (p : ℕ) [Fact p.Prime], p ∈ S → (L_p p).det ≠ 0)
    (δ : ℝ) (_hδ : 0 < δ),
    ∃ (T : Finset (Submodule ℚ (Fin n → ℚ))),
      (∀ V ∈ T, V ≠ ⊤) ∧
      ∀ x : Fin n → ℤ, x ≠ 0 →
        (∏ i : Fin n, |L_inf.mulVec (fun j => (x j : ℝ)) i|) *
          (∏ p : {p : ℕ // p ∈ S},
            haveI : Fact p.1.Prime := ⟨hS p.1 p.2⟩
            ∏ i : Fin n, ‖(L_p p.1).mulVec (fun j => (x j : ℚ_[p.1])) i‖) <
          ((Finset.univ.sup (fun i => (x i).natAbs) : ℕ) : ℝ) ^ (-δ) →
        ∃ V ∈ T, (fun j => (x j : ℚ)) ∈ V

/-- The product constraint on separated triples at the primes two and three. -/
def triple_estimate : Prop :=
  ∀ m : ℕ, 0 < m → ∃ Q : ℕ, 1 ≤ Q ∧ ∀ X Y U a b k : ℕ,
    0 < X → Q*X < Y → Q*Y < U → U = 2^k * X →
    2^a ∣ Y-X → 3^b ∣ U-Y → (2^a * 3^b)^m ≤ (X^2 * Y)^m * U

end SyracuseSparse

/-!
# Finite consequences of the rational subspace theorem

Both propositions are targets. The first records the common
two-prime calculation for arbitrary finite sets of coordinates.
The second concerns two outputs at one marked row.
-/

set_option autoImplicit false

namespace SyracuseAmp

/-- A strict integral product deficit puts the vector on one of finitely many hyperplanes. -/
def integer_cover : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι], 2 ≤ Fintype.card ι →
    ∀ L M : Matrix ι ι ℤ, L.det ≠ 0 → M.det ≠ 0 →
    ∀ r : ℕ, 0 < r →
    ∃ T : Finset (ι → ℤ), (∀ c ∈ T, c ≠ 0) ∧
      ∀ (x a b : ι → ℕ) (U : ℕ),
        (∀ i, 0 < x i) → (∀ i, x i ≤ U) →
        (∀ i, (2 : ℤ)^(a i) ∣ L.mulVec (fun j => (x j : ℤ)) i) →
        (∀ i, (3 : ℤ)^(b i) ∣ M.mulVec (fun j => (x j : ℤ)) i) →
        (∏ i, x i)^r * U < (∏ i, 2^(a i) * 3^(b i))^r →
          ∃ c ∈ T, (∑ i, c i * (x i : ℤ)) = 0

/-- The mixed divisibility estimate with a uniform threshold for each loss exponent. -/
def pair_estimate : Prop :=
  ∀ r : ℕ, 0 < r → ∃ H₀ : ℕ, ∀ X Y a b k H : ℕ,
    H₀ ≤ H → 0 < X → 0 < Y → X ≠ Y → 2^k * X ≠ Y →
    2^k * X ≤ H → Y ≤ H →
    (2 : ℤ)^a ∣ (X : ℤ) - Y →
    (3 : ℤ)^b ∣ (2 : ℤ)^k * X - Y →
    (2^a * 3^b)^r ≤ (X * Y)^r * H

end SyracuseAmp

/-!
# Comparison of two integral bases

Fixed rational changes of basis give fixed integer forms after
clearing denominators. Independence of sequence germs then excludes
the finitely many relations from the integer cover.
-/

set_option autoImplicit false

namespace SyracuseQuotient

open Filter SyracuseRotation
open scoped BigOperators

/-- Taking the germ commutes with fixed rational linear combinations. -/
private theorem germ_sum {ι : Type} [Fintype ι] (c : ι → ℚ) (f : ι → ℕ → ℚ) :
    ((fun n => ∑ i, c i * f i n) : Germ along ℚ) =
      ∑ i, c i • (f i : Germ along ℚ) := by
  let φ := Germ.coeRingHom (R := ℚ) along
  change φ _ = _
  have h : (fun n => ∑ i, c i * f i n) = ∑ i, c i • f i := by
    ext n
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [h, map_sum]
  exact Finset.sum_congr rfl (fun i _ => Germ.coe_smul (c i) (f i))

/-- A nonzero fixed integer equation fails eventually on independent germs. -/
private theorem eventually_no_relation {ι : Type} [Fintype ι] (x : ι → ℕ → ℕ)
    (hX : LinearIndependent ℚ (fun i => (↑(fun n => (x i n : ℚ)) : Germ along ℚ)))
    (c : ι → ℤ) (hc : c ≠ 0) :
    ∀ᶠ n in along, (∑ i, c i * (x i n : ℤ)) ≠ 0 := by
  apply Ultrafilter.eventually_not.mpr
  intro he
  have hzero : ((fun n => ∑ i, (c i : ℚ) * (x i n : ℚ)) : Germ along ℚ) = 0 := by
    apply Germ.coe_eq.mpr
    filter_upwards [he] with n hn
    exact_mod_cast hn
  rw [germ_sum] at hzero
  apply hc
  funext i
  have hi := (linearIndependent_iff'.mp hX) Finset.univ (fun j => (c j : ℚ)) hzero i
    (Finset.mem_univ i)
  exact_mod_cast hi

/-- A single positive denominator clears all entries of a rational matrix. -/
private theorem integer_matrix {ι : Type} [Fintype ι] [DecidableEq ι]
    (R : Matrix ι ι ℚ) (hR : R.det ≠ 0) :
    ∃ k : ℕ, 0 < k ∧ ∃ M : Matrix ι ι ℤ, M.det ≠ 0 ∧
      ∀ i j, (M i j : ℚ) = (k : ℚ) * R i j := by
  let k := ∏ e : ι × ι, (R e.1 e.2).den
  have hk : 0 < k := Finset.prod_pos (fun e _ => (R e.1 e.2).den_pos)
  let M : Matrix ι ι ℤ := fun i j => (k / (R i j).den : ℕ) * (R i j).num
  have hM (i j : ι) : (M i j : ℚ) = (k : ℚ) * R i j := by
    have hd : (R i j).den ∣ k :=
      Finset.dvd_prod_of_mem (fun e : ι × ι => (R e.1 e.2).den) (Finset.mem_univ (i, j))
    have hmul : ((k / (R i j).den : ℕ) : ℚ) * ((R i j).den : ℚ) = (k : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hd
    have hf : ((R i j).den : ℚ) * R i j = ((R i j).num : ℚ) := by
      calc
        _ = ((R i j).den : ℚ) * ((R i j).num / (R i j).den) := by rw [Rat.num_div_den]
        _ = _ := by
          field_simp [(show ((R i j).den : ℚ) ≠ 0 by exact_mod_cast (R i j).den_ne_zero)]
    calc
      (M i j : ℚ) = ((k / (R i j).den : ℕ) : ℚ) * ((R i j).num : ℚ) := by
        simp only [M, Int.cast_mul, Int.cast_natCast]
      _ = (k : ℚ) * R i j := by rw [← hf, ← mul_assoc, hmul]
  have hmap : (Int.castRingHom ℚ).mapMatrix M = (k : ℚ) • R := by
    ext i j
    exact hM i j
  refine ⟨k, hk, M, ?_, hM⟩
  intro he
  have he' : (Int.castRingHom ℚ) M.det = 0 := by rw [he, map_zero]
  rw [RingHom.map_det, hmap, Matrix.det_smul] at he'
  exact mul_ne_zero (pow_ne_zero _ (by exact_mod_cast hk.ne')) hR he'

/-- Reexpress the second independent family by nonsingular integer forms in the first. -/
private theorem germ_forms {ι : Type} [Fintype ι] [DecidableEq ι]
    (x : ι → ℕ → ℕ) (z : ι → ℕ → ℤ)
    (hZ : LinearIndependent ℚ (fun i => (↑(fun n => (z i n : ℚ)) : Germ along ℚ)))
    (hspan : ∀ i, (↑(fun n => (z i n : ℚ)) : Germ along ℚ) ∈
      Submodule.span ℚ (Set.range (fun i => (↑(fun n => (x i n : ℚ)) : Germ along ℚ)))) :
    ∃ k : ℕ, 0 < k ∧ ∃ M : Matrix ι ι ℤ, M.det ≠ 0 ∧
      ∀ᶠ n in along, ∀ i, M.mulVec (fun j => (x j n : ℤ)) i = (k : ℤ) * z i n := by
  let X (i : ι) : Germ along ℚ := ↑(fun n => (x i n : ℚ))
  let Z (i : ι) : Germ along ℚ := ↑(fun n => (z i n : ℚ))
  have hrep (i : ι) : ∃ c : ι → ℚ, ∑ j, c j • X j = Z i :=
    (Submodule.mem_span_range_iff_exists_fun ℚ).mp (hspan i)
  choose R hR using hrep
  let C : Matrix ι ι ℚ := R
  let f := Fintype.linearCombination ℚ X
  have hf (i : ι) : f (C.row i) = Z i := hR i
  have hrows : LinearIndependent ℚ C.row := by
    refine linearIndependent_iff'.mpr fun s c he i hi => ?_
    apply (linearIndependent_iff'.mp hZ) s c _ i hi
    have H := congrArg f he
    simpa only [map_sum, map_smul, map_zero, hf] using H
  have hdet : C.det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det C).mp (Matrix.linearIndependent_rows_iff_isUnit.mp hrows)).ne_zero
  obtain ⟨k, hk, M, hM, hentry⟩ := integer_matrix C hdet
  refine ⟨k, hk, M, hM, ?_⟩
  have he (i : ι) :
      ((fun n => ∑ j, (M i j : ℚ) * (x j n : ℚ)) : Germ along ℚ) =
        ((fun n => (k : ℚ) * (z i n : ℚ)) : Germ along ℚ) := by
    calc
      _ = ∑ j, (M i j : ℚ) • X j := germ_sum _ _
      _ = (k : ℚ) • Z i := by
        calc
          _ = ∑ j, (k : ℚ) • (R i j • X j) := by simp only [hentry, C, mul_smul]
          _ = (k : ℚ) • (∑ j, R i j • X j) := by
            have hscale (v : Germ along ℚ) :
                (k : ℚ) • v = ((fun _ : ℕ => (k : ℚ)) : Germ along ℚ) * v :=
              Germ.inductionOn v (fun f => by
                change ((fun n => (k : ℚ) • f n) : Germ along ℚ) =
                  ((fun n => (k : ℚ) * f n) : Germ along ℚ)
                simp only [smul_eq_mul])
            simp only [hscale, Finset.mul_sum]
          _ = _ := by rw [hR]
      _ = _ := (Germ.coe_smul (k : ℚ) (fun n => (z i n : ℚ))).symm
  filter_upwards [Filter.eventually_all.mpr (fun i => Germ.coe_eq.mp (he i))] with n hn i
  have hni := hn i
  unfold Matrix.mulVec dotProduct
  exact_mod_cast hni

/-- Coprimality combines the two prime powers in dimension one. -/
private theorem single_comparison (x a b m : ℕ) (s : ℤ)
    (hx : 0 < x) (hs : s ≠ 0)
    (ha : 2^a ∣ x) (hb : (3 : ℤ)^b ∣ s * (x : ℤ)) :
    (2^a * 3^b)^m ≤ x^m * s.natAbs^m := by
  have h₂ : 2^a ∣ s.natAbs * x := dvd_mul_of_dvd_right ha _
  obtain ⟨w, hw⟩ := hb
  have h₃ : 3^b ∣ s.natAbs * x := by
    refine ⟨w.natAbs, ?_⟩
    have h3 : (3 : ℤ).natAbs = 3 := rfl
    simpa only [Int.natAbs_mul, Int.natAbs_pow, h3, Int.natAbs_natCast]
      using congrArg Int.natAbs hw
  have hp : Nat.Coprime (2^a) (3^b) := (by decide : Nat.Coprime 2 3).pow _ _
  have hd : 2^a * 3^b ∣ s.natAbs * x := hp.mul_dvd_of_dvd_of_dvd h₂ h₃
  have hl := Nat.pow_le_pow_left (Nat.le_of_dvd (Nat.mul_pos (Int.natAbs_pos.mpr hs) hx) hd) m
  simpa only [mul_pow, mul_comm (s.natAbs^m)] using hl

/-- Independent integral bases give a uniform finite-power comparison of their divisibilities. -/
theorem compare_bases (hc : SyracuseAmp.integer_cover) {ι κ : Type}
    [Fintype ι] [Fintype κ] (x : ι → ℕ → ℕ) (z : κ → ℕ → ℤ)
    (a : ι → ℕ → ℕ) (b : κ → ℕ → ℕ)
    (hx : ∀ i n, 0 < x i n) (ha : ∀ i n, 2^a i n ∣ x i n)
    (hb : ∀ i n, (3 : ℤ)^b i n ∣ z i n)
    (hX : LinearIndependent ℚ (fun i => (↑(fun n => (x i n : ℚ)) : Germ along ℚ)))
    (hZ : LinearIndependent ℚ (fun i => (↑(fun n => (z i n : ℚ)) : Germ along ℚ)))
    (hspan : ∀ i, (↑(fun n => (z i n : ℚ)) : Germ along ℚ) ∈
      Submodule.span ℚ (Set.range (fun i => (↑(fun n => (x i n : ℚ)) : Germ along ℚ))))
    (hcard : Fintype.card κ = Fintype.card ι) (m : ℕ) (hm : 0 < m) :
    ∃ q : ℕ, 0 < q ∧ ∀ᶠ n in along, ∀ U : ℕ, 0 < U → (∀ i, x i n ≤ U) →
      ((∏ i, 2^a i n) * (∏ j, 3^b j n))^m ≤ (∏ i, x i n)^m * U * q := by
  classical
  let e : ι ≃ κ := Fintype.equivOfCardEq hcard.symm
  let B (i : ι) (n : ℕ) := b (e i) n
  have hprod (n : ℕ) : (∏ j : κ, 3^b j n) = ∏ i : ι, 3^B i n :=
    (e.prod_comp (fun j : κ => (3 : ℕ)^b j n)).symm
  obtain ⟨k, _, M, hM, he⟩ := germ_forms x (fun i => z (e i))
    (hZ.comp e e.injective) (fun i => hspan (e i))
  have hthree : ∀ᶠ n in along, ∀ i : ι,
      (3 : ℤ)^B i n ∣ M.mulVec (fun j => (x j n : ℤ)) i := by
    filter_upwards [he] with n hn i
    rw [hn i]
    exact dvd_mul_of_dvd_right (hb (e i) n) _
  by_cases hdim : 2 ≤ Fintype.card ι
  · obtain ⟨T, hT, hcover⟩ := hc ι hdim (1 : Matrix ι ι ℤ) M (by simp) hM m hm
    have havoid : ∀ᶠ n in along, ∀ c : ↥T, (∑ i, c.1 i * (x i n : ℤ)) ≠ 0 :=
      Filter.eventually_all.mpr (fun c => eventually_no_relation x hX c (hT c c.2))
    refine ⟨1, Nat.one_pos, ?_⟩
    filter_upwards [hthree, havoid] with n ht hn U _ hU
    rw [hprod, ← Finset.prod_mul_distrib, mul_one]
    apply le_of_not_gt
    intro hbad
    have htwo (i : ι) : (2 : ℤ)^a i n ∣
        (1 : Matrix ι ι ℤ).mulVec (fun j => (x j n : ℤ)) i := by
      rw [Matrix.one_mulVec]
      exact_mod_cast ha i n
    obtain ⟨c, hcT, hcn⟩ := hcover (fun i => x i n) (fun i => a i n) (fun i => B i n)
      U (fun i => hx i n) hU htwo ht hbad
    exact hn ⟨c, hcT⟩ hcn
  · by_cases hzero : Fintype.card ι = 0
    · let _ := Fintype.card_eq_zero_iff.mp hzero
      refine ⟨1, Nat.one_pos, Filter.Eventually.of_forall fun n U hU _ => ?_⟩
      simpa only [hprod, Fintype.prod_empty, one_mul, mul_one, one_pow] using (show 1 ≤ U from hU)
    · obtain ⟨u⟩ := Fintype.card_eq_one_iff_nonempty_unique.mp (by omega : Fintype.card ι = 1)
      let _ : Unique ι := u
      let i : ι := default
      have hi : M i i ≠ 0 := by
        simpa only [Matrix.det_unique, i] using hM
      refine ⟨(M i i).natAbs^m, pow_pos (Int.natAbs_pos.mpr hi) _, ?_⟩
      filter_upwards [hthree] with n hn U hU _
      have hd : (3 : ℤ)^B i n ∣ M i i * (x i n : ℤ) := by
        simpa only [Matrix.mulVec, dotProduct, Fintype.sum_unique, i] using hn i
      rw [hprod]
      simp only [Fintype.prod_unique]
      have h := single_comparison (x i n) (a i n) (B i n) m (M i i) (hx i n) hi (ha i n) hd
      have h' : (x i n)^m ≤ (x i n)^m * U := by
        simpa only [mul_one] using Nat.mul_le_mul_left ((x i n)^m) (show 1 ≤ U from hU)
      exact h.trans (Nat.mul_le_mul_right _ h')

end SyracuseQuotient

/-!
# Cancellation of the comparison factors

The common dyadic factor leaves an inequality on the ternary
divisors. The bound on the remaining heights then permits
cancellation of the ternary factor already present in those heights.
-/

set_option autoImplicit false

namespace SyracuseQuotient

open scoped BigOperators

/-- Combine the comparison, the ternary divisor count, and the height bound. -/
theorem cancel_cost {ι κ : Type} [Fintype ι] [Fintype κ]
    (y a : ι → ℕ) (b : κ → ℕ) (s d e H p B U q m : ℕ)
    (hr : (∏ i, y i) * 4^(p*e) ≤ 3^s * (9^(p*e) * 2^(H*B)))
    (ht : s+d*p ≤ ∑ j, b j)
    (hc : ((∏ i, 2^a i) * (∏ j, 3^b j))^m ≤ (∏ i, 2^a i * y i)^m * U * q) :
    (3^(p*d) * 4^(p*e))^m ≤ (9^(p*e) * 2^(H*B))^m * U * q := by
  have hdy : 0 < (∏ i, (2 : ℕ)^a i)^m := pow_pos (Finset.prod_pos fun _ _ => by positivity) _
  have hdiv : (∏ j, 3^b j)^m ≤ (∏ i, y i)^m * U * q := by
    simp only [Finset.prod_mul_distrib, mul_pow, mul_assoc] at hc
    simpa only [mul_assoc] using Nat.le_of_mul_le_mul_left hc hdy
  have hpow : 3^(s+p*d) ≤ ∏ j, 3^b j := by
    rw [Finset.prod_pow_eq_pow_sum]
    exact Nat.pow_le_pow_right (by decide) (by simpa only [Nat.mul_comm p d] using ht)
  have hcount := (Nat.pow_le_pow_left hpow m).trans hdiv
  apply Nat.le_of_mul_le_mul_left _ (show 0 < ((3 : ℕ)^s)^m by positivity)
  calc
    (3^s)^m * (3^(p*d) * 4^(p*e))^m = (3^(s+p*d))^m * (4^(p*e))^m := by
      rw [pow_add, mul_pow, mul_pow, mul_assoc]
    _ ≤ ((∏ i, y i)^m * U * q) * (4^(p*e))^m := Nat.mul_le_mul_right _ hcount
    _ = ((∏ i, y i) * 4^(p*e))^m * U * q := by rw [mul_pow]; ac_rfl
    _ ≤ (3^s * (9^(p*e) * 2^(H*B)))^m * U * q :=
      Nat.mul_le_mul_right q (Nat.mul_le_mul_right U (Nat.pow_le_pow_left hr m))
    _ = (3^s)^m * ((9^(p*e) * 2^(H*B))^m * U * q) := by simp only [mul_pow, mul_assoc]

end SyracuseQuotient

/-!
# A power gap for the comparison

A fixed comparison power makes the gain from the ternary factors
larger than the height factor and all terms proportional to the
initial charge.
-/

set_option autoImplicit false

namespace SyracuseQuotient

open Filter SyracuseRotation

/-- The numerical power comparison gives one dyadic factor per selected monomial. -/
private theorem margin_product (d e : ℕ) (he : 6*e ≤ 7*d) :
    2^d * 9^(6*e) ≤ 3^(6*d) * 4^(6*e) := by
  let k := 7*d-6*e
  have hk : 6*e+k = 7*d := by dsimp only [k]; omega
  have hnum : (2 : ℕ)*9^7 ≤ 3^6*4^7 := by decide
  have hpow := Nat.pow_le_pow_left hnum d
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (9 : ℕ)^k by positivity)
  calc
    (2^d * 9^(6*e))*9^k = 2^d * 9^(7*d) := by rw [mul_assoc, ← pow_add, hk]
    _ ≤ 3^(6*d) * 4^(7*d) := by simpa only [mul_pow, ← pow_mul] using hpow
    _ = (3^(6*d) * 4^(6*e))*4^k := by rw [mul_assoc, ← pow_add, hk]
    _ ≤ (3^(6*d) * 4^(6*e))*9^k :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : (4 : ℕ) ≤ 9) _)

/-- Raise the comparison to the sixth power and cancel the shared ternary factor. -/
private theorem margin_cancel (p B d e C H m q : ℕ) (he : 6*e ≤ 7*d)
    (h : (3^(p*d) * 4^(p*e))^m ≤
      (9^(p*e) * 2^(H*B))^m * 2^(C*(p+B)) * q) :
    2^(p*d*m) ≤ 2^(6*H*B*m) * 2^(6*C*(p+B)) * q^6 := by
  have hl :
      (9^(p*e))^(m*6) * 2^(p*d*m) ≤ (3^(p*d) * 4^(p*e))^(m*6) := by
    simpa only [mul_pow, ← pow_mul, mul_assoc, mul_left_comm, mul_comm] using
      Nat.pow_le_pow_left (margin_product d e he) (p*m)
  have hr :
      (3^(p*d) * 4^(p*e))^(m*6) ≤
        (9^(p*e))^(m*6) * (2^(6*H*B*m) * 2^(6*C*(p+B)) * q^6) := by
    simpa only [mul_pow, ← pow_mul, mul_assoc, mul_left_comm, mul_comm] using
      Nat.pow_le_pow_left h 6
  exact Nat.le_of_mul_le_mul_left (hl.trans hr) (by positivity)

/-- An unbounded period-to-charge ratio is incompatible with every comparison power. -/
theorem margin_absurd (p B : ℕ → ℕ) (d e C H : ℕ) (hd : 0 < d)
    (he : 6*e ≤ 7*d) (hb : ∀ n, 0 < B n) (hp : ∀ n, (n+1)*B n ≤ p n)
    (h : ∀ m : ℕ, 0 < m → ∃ q : ℕ, 0 < q ∧ ∀ᶠ n in along,
      (3^(p n*d) * 4^(p n*e))^m ≤
        (9^(p n*e) * 2^(H*B n))^m * 2^(C*(p n+B n)) * q) : False := by
  let m := 6*C+2
  have hm : 0 < m := by dsimp only [m]; omega
  obtain ⟨q, _, hq⟩ := h m hm
  let L := 6*H*m+6*C+q^6
  have hlarge : ∀ᶠ n in along, L ≤ n := along_le (eventually_ge_atTop L)
  obtain ⟨n, hn, hLn⟩ := (hq.and hlarge).exists
  have hp₀ : 0 < p n := (Nat.mul_pos (Nat.succ_pos n) (hb n)).trans_le (hp n)
  have hcharge : L*B n ≤ p n :=
    (Nat.mul_le_mul_right _ (hLn.trans (Nat.le_succ n))).trans (hp n)
  have hqB : q^6 ≤ q^6*B n := by
    simpa only [mul_one] using Nat.mul_le_mul_left (q^6) (show 1 ≤ B n from hb n)
  have hexp : 6*H*B n*m + 6*C*(p n+B n) + q^6 ≤ (6*C+1)*p n := by
    calc
      _ ≤ 6*H*B n*m + 6*C*(p n+B n) + q^6*B n := Nat.add_le_add_left hqB _
      _ = 6*C*p n + L*B n := by dsimp only [L]; ring
      _ ≤ 6*C*p n + p n := Nat.add_le_add_left hcharge _
      _ = _ := by ring
  have hstrict : (6*C+1)*p n < p n*d*m := by
    calc
      _ < m*p n := Nat.mul_lt_mul_of_pos_right (by dsimp only [m]; omega) hp₀
      _ = (p n*1)*m := by rw [mul_one, mul_comm]
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (show 1 ≤ d from hd))
  have hupper :
      (2 : ℕ)^(6*H*B n*m) * 2^(6*C*(p n+B n)) * q^6 ≤ 2^((6*C+1)*p n) := by
    calc
      _ ≤ 2^(6*H*B n*m) * 2^(6*C*(p n+B n)) * 2^(q^6) :=
        Nat.mul_le_mul_left _ (Nat.le_of_lt Nat.lt_two_pow_self)
      _ = 2^(6*H*B n*m + 6*C*(p n+B n) + q^6) := by rw [pow_add, pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hexp
  have hbound := margin_cancel (p n) (B n) d e C H m q he hn
  exact (not_lt_of_ge (hbound.trans hupper)) (Nat.pow_lt_pow_right (by decide) hstrict)

end SyracuseQuotient

/-!
# A period is bounded by a multiple of the origin budget

The simultaneous ternary basis pays for the common offsets.
After cancellation, the discrepancy between the two growth rates
excludes laps of unbounded length relative to their initial height.
-/

set_option autoImplicit false

namespace SyracuseQuotient

open Filter SyracuseRotation Module Submodule

noncomputable section

namespace Laps

variable {r : ℕ} (L : Laps r)

/-- Compare the two chosen bases and cancel the powers common to both sides. -/
theorem compare (hc : SyracuseAmp.integer_cover) (k m : ℕ) (hm : 0 < m) :
    ∃ q : ℕ, 0 < q ∧ ∀ᶠ n in along,
      (3 ^ (L.p n * dimBox L.clock k) * 4 ^ (L.p n * dimBox L.clock (k+r)))^m ≤
        (9 ^ (L.p n * dimBox L.clock (k+r)) *
          2 ^ (((2+2*r) * dimBox L.clock (k+r)) * L.B n))^m *
            2 ^ (cap r k * (L.p n + L.B n)) * q := by
  obtain ⟨b,a,hb,ha,hs,hcard,hw⟩ := L.select k
  let x (j : b) := L.realEntry j.val
  let z (j : a) := L.primeEntry j.val
  let A (j : b) := L.shift j.val
  let T (j : a) (n : ℕ) := (L.T n).N (depth j.val)
  obtain ⟨q,hq,hcmp⟩ := compare_bases hc x z A T
    (fun j => L.real_pos j.val) (fun j => L.real_dvd j.val) (fun j => L.prime_dvd j.val)
    hb ha hs hcard m hm
  refine ⟨q,hq,?_⟩
  filter_upwards [hcmp] with n hn
  have h := hn (2 ^ (cap r k * (L.p n + L.B n))) (by positivity)
    (fun j => L.real_bound j.val n)
  exact cancel_cost (fun j : b => L.entry j.val.1 n) (fun j : b => A j n)
    (fun j : a => T j n) _ _ _ _ _ _ _ _ _ (L.real_cost b hb n) (hw n) h

/-- No sequence of paired laps has unbounded period-to-budget ratio. -/
theorem impossible (hc : SyracuseAmp.integer_cover)
    (hb : ∀ n, 0 < L.B n) (hp : ∀ n, (n+1) * L.B n ≤ L.p n) : False := by
  obtain ⟨k, hk⟩ := dimBox_growth L.clock r
  exact margin_absurd L.p L.B _ _ (cap r k) ((2+2*r) * dimBox L.clock (k+r))
    (dimBox_pos L.clock k) hk hb hp (L.compare hc k)

end Laps

/-- A uniform charge for paired tracks with any fixed number of blocks. -/
theorem tracks_charge (hc : SyracuseAmp.integer_cover) (r : ℕ) :
    ∃ R : ℕ, 0 < R ∧ ∀ p B : ℕ, 0 < B → Tracks r p B → p < R * B := by
  by_contra! h
  have hs (n : ℕ) : ∃ p B, 0 < B ∧ Nonempty (Tracks r p B) ∧ (n+1)*B ≤ p := by
    obtain ⟨p,B,hb,t,hp⟩ := h (n+1) (by omega)
    exact ⟨p,B,hb,⟨t⟩,hp⟩
  choose p B hb ht hp using hs
  let L : Laps r := ⟨p,B,fun n => Classical.choice (ht n)⟩
  exact L.impossible hc hb hp

end

end SyracuseQuotient

/-!
# Algebraic integer matrices at two finite places

Integral divisibility of each row is enough to estimate the
three-place product. The estimate permits vanishing row values.
The real forms are the coordinate projections throughout.
-/

set_option autoImplicit false

namespace SyracuseAmp

/-- The finite places in the height estimate. -/
private def primes : Finset ℕ := {2, 3}

/-- Primality of the two places. -/
private theorem primes_prime (p : ℕ) (hp : p ∈ primes) : p.Prime := by
  simp only [primes, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl <;> decide

/-- Split the dependent product into the two finite places. -/
private theorem split_primes (f : {p : ℕ // p ∈ primes} → ℝ) :
    (∏ p, f p) = f ⟨2, by simp [primes]⟩ * f ⟨3, by simp [primes]⟩ := by
  have h : (Finset.univ : Finset {p : ℕ // p ∈ primes}) =
      {⟨2, by simp [primes]⟩, ⟨3, by simp [primes]⟩} := by
    ext p
    obtain ⟨p, hp⟩ := p
    simp only [primes, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> simp
  rw [h, Finset.prod_pair]
  decide

variable {n : ℕ}

/-- The two integral matrices viewed over the respective completions. -/
private noncomputable def atPrime (L M : Matrix (Fin n) (Fin n) ℤ)
    (p : ℕ) [Fact p.Prime] : Matrix (Fin n) (Fin n) ℚ_[p] :=
  (if p = 2 then L else M).map fun x => (x : ℚ_[p])

/-- Algebraicity of the real coordinate forms. -/
private theorem coord_alg (i j : Fin n) :
    IsAlgebraic ℚ ((1 : Matrix (Fin n) (Fin n) ℝ) i j) := by
  rw [Matrix.one_apply]
  split <;> first | exact isAlgebraic_one | exact isAlgebraic_zero

/-- Rational integers in each completion are algebraic. -/
private theorem atPrime_alg (L M : Matrix (Fin n) (Fin n) ℤ)
    (p : ℕ) [Fact p.Prime] (_ : p ∈ primes) (i j : Fin n) :
    IsAlgebraic ℚ (atPrime L M p i j) := by
  let z : ℤ := (if p = 2 then L else M) i j
  change IsAlgebraic ℚ (z : ℚ_[p])
  simpa only [map_intCast] using (isAlgebraic_algebraMap (A := ℚ_[p]) (z : ℚ))

/-- The determinant test survives the change of scalars. -/
private theorem atPrime_det (L M : Matrix (Fin n) (Fin n) ℤ)
    (hL : L.det ≠ 0) (hM : M.det ≠ 0) (p : ℕ) [Fact p.Prime] (_ : p ∈ primes) :
    (atPrime L M p).det ≠ 0 := by
  rw [atPrime, ← Int.cast_det, Int.cast_ne_zero]
  split <;> assumption

/-- A signed multiple of a prime power has the corresponding norm bound. -/
private theorem norm_signed (p : ℕ) [Fact p.Prime] (a : ℕ) (z : ℤ)
    (h : (p : ℤ)^a ∣ z) : ‖(z : ℚ_[p])‖ ≤ ((p : ℝ)^a)⁻¹ := by
  obtain ⟨w, rfl⟩ := h
  rw [Int.cast_mul, Int.cast_pow, Int.cast_natCast, Padic.padicNormE.mul,
    Padic.norm_p_pow, zpow_neg, zpow_natCast]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (Padic.norm_int_le_one (p := p) w)
    (by positivity : 0 ≤ ((p : ℝ)^a)⁻¹)

/-- Product bound at one prime for the specified divisors of all rows. -/
private theorem prime_bound (p : ℕ) [Fact p.Prime] (L : Matrix (Fin n) (Fin n) ℤ)
    (x : Fin n → ℤ) (a : Fin n → ℕ)
    (ha : ∀ i, (p : ℤ)^(a i) ∣ L.mulVec x i) :
    (∏ i, ‖(L.map fun z => (z : ℚ_[p])).mulVec (fun j => (x j : ℚ_[p])) i‖) ≤
      (∏ i, (p : ℝ)^(a i))⁻¹ := by
  rw [← Finset.prod_inv_distrib]
  refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => ?_)
  simpa only [Matrix.mulVec, dotProduct, Matrix.map_apply, Int.cast_sum, Int.cast_mul] using
    norm_signed p (a i) _ (ha i)

/-- Transfer a strict inequality between integer powers to the height exponent. -/
private theorem small_ratio (r P D U : ℕ) (hr : 0 < r) (hd : 0 < D) (hu : 0 < U)
    (h : P^r * U < D^r) : (P : ℝ) / D < (U : ℝ)^(-(1/(r : ℝ))) := by
  have hU : (0 : ℝ) < U := by exact_mod_cast hu
  have hR : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have h' : (P : ℝ)^r * U < (D : ℝ)^r := by exact_mod_cast h
  by_contra! hge
  have hmono := pow_le_pow_left₀ (Real.rpow_nonneg hU.le _) hge r
  rw [← Real.rpow_mul_natCast hU.le, neg_mul, div_mul_cancel₀ _ hR,
    Real.rpow_neg_one, div_pow] at hmono
  have hpow : 0 < (D : ℝ)^r := by positivity
  have hh := (le_div_iff₀ hpow).mp hmono
  rw [← div_eq_inv_mul, div_le_iff₀ hU] at hh
  exact h'.not_ge hh

/-- The analytic input bounds all positive integral vectors of a fixed dimension. -/
theorem integral_spaces (hs : SyracuseSparse.subspace) (hn : 2 ≤ n)
    (L M : Matrix (Fin n) (Fin n) ℤ) (hL : L.det ≠ 0) (hM : M.det ≠ 0)
    (r : ℕ) (hr : 0 < r) :
    ∃ T : Finset (Submodule ℚ (Fin n → ℚ)), (∀ V ∈ T, V ≠ ⊤) ∧
      ∀ (x a b : Fin n → ℕ) (U : ℕ),
        (∀ i, 0 < x i) → (∀ i, x i ≤ U) →
        (∀ i, (2 : ℤ)^(a i) ∣ L.mulVec (fun j => (x j : ℤ)) i) →
        (∀ i, (3 : ℤ)^(b i) ∣ M.mulVec (fun j => (x j : ℤ)) i) →
        (∏ i, x i)^r * U < (∏ i, 2^(a i) * 3^(b i))^r →
          ∃ V ∈ T, (fun i => (x i : ℚ)) ∈ V := by
  obtain ⟨T, hT, hc⟩ :=
    hs n hn primes primes_prime 1 coord_alg (by simp)
      (atPrime L M) (atPrime_alg L M) (atPrime_det L M hL hM)
      (1 / (r : ℝ)) (by positivity)
  refine ⟨T, hT, ?_⟩
  intro x a b U hx hU ha hb h
  let i₀ : Fin n := ⟨0, by omega⟩
  let z : Fin n → ℤ := fun j => (x j : ℤ)
  have hz : z ≠ 0 := by
    intro he
    have h0 := congrFun he i₀
    simp [z, (hx i₀).ne'] at h0
  let N := Finset.univ.sup x
  have hn₀ : 0 < N := (hx i₀).trans_le (Finset.le_sup (f := x) (Finset.mem_univ i₀))
  have hnU : N ≤ U := Finset.sup_le fun i _ => hU i
  have hsml := small_ratio r (∏ i, x i) (∏ i, 2^(a i)*3^(b i)) N hr
    (Finset.prod_pos fun _ _ => by positivity) hn₀
    ((Nat.mul_le_mul_left _ hnU).trans_lt h)
  let fp (p : {p : ℕ // p ∈ primes}) : ℝ :=
    haveI : Fact p.1.Prime := ⟨primes_prime p.1 p.2⟩
    ∏ i : Fin n, ‖(atPrime L M p.1).mulVec (fun j => (z j : ℚ_[p.1])) i‖
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h2 : fp ⟨2, by simp [primes]⟩ ≤ (∏ i, (2 : ℝ)^(a i))⁻¹ := by
    simpa only [fp, atPrime, if_true, Nat.cast_ofNat] using prime_bound 2 L z a ha
  have h3 : fp ⟨3, by simp [primes]⟩ ≤ (∏ i, (3 : ℝ)^(b i))⁻¹ := by
    simpa only [fp, atPrime, show (3 : ℕ) ≠ 2 by decide, if_false, Nat.cast_ofNat] using
      prime_bound 3 M z b hb
  have hfp : (∏ p, fp p) ≤ ((∏ i, 2^(a i) * 3^(b i) : ℕ) : ℝ)⁻¹ := by
    rw [split_primes, Nat.cast_prod]
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Finset.prod_mul_distrib,
      mul_inv]
    have hnn : 0 ≤ fp ⟨3, by simp [primes]⟩ := Finset.prod_nonneg fun _ _ => norm_nonneg _
    exact mul_le_mul h2 h3 hnn (by positivity)
  have hreal : (∏ i : Fin n, |(1 : Matrix (Fin n) (Fin n) ℝ).mulVec
      (fun j => (z j : ℝ)) i|) = ((∏ i, x i : ℕ) : ℝ) := by
    simp [z, abs_of_nonneg]
  have hheight : Finset.univ.sup (fun i => (z i).natAbs) = N := by simp [z, N]
  obtain ⟨V, hv, hmem⟩ := hc z hz (by
    rw [hheight, hreal]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hfp (Nat.cast_nonneg _))
    rwa [← div_eq_mul_inv])
  exact ⟨V, hv, by simpa only [z, Int.cast_natCast] using hmem⟩

end SyracuseAmp

/-!
# Integral equations for proper rational subspaces

The annihilator of a proper subspace can be written with one
denominator for all coordinates. This gives a finite family of
nonzero integer relations from a finite cover.
-/

set_option autoImplicit false

namespace SyracuseAmp

variable {ι : Type} [Fintype ι]

/-- A finite list of rational numbers admits a common positive denominator. -/
theorem clear_vector (v : ι → ℚ) :
    ∃ d : ℕ, 0 < d ∧ ∃ c : ι → ℤ, ∀ i, (c i : ℚ) = d * v i := by
  let A : Matrix Unit ι ℚ := Matrix.of fun _ i => v i
  refine ⟨A.den, Nat.pos_of_ne_zero A.den_ne_zero, fun i => A.num () i, ?_⟩
  intro i
  rw [mul_comm]
  exact (div_eq_iff (Nat.cast_ne_zero.mpr A.den_ne_zero)).mp (A.num_div_den () i)

/-- Duality on the quotient gives an annihilator nonzero on the full space. -/
private theorem annihilator (V : Submodule ℚ (ι → ℚ)) (hv : V ≠ ⊤) :
    ∃ f : (ι → ℚ) →ₗ[ℚ] ℚ, f ≠ 0 ∧ ∀ x ∈ V, f x = 0 := by
  obtain ⟨x, hx⟩ : ∃ x : ι → ℚ, x ∉ V := by
    by_contra! hall
    apply hv
    ext x
    simp [hall]
  have hq : V.mkQ x ≠ 0 := by
    intro h
    exact hx ((Submodule.Quotient.mk_eq_zero V).mp h)
  obtain ⟨g, hg⟩ : ∃ g : ((ι → ℚ) ⧸ V) →ₗ[ℚ] ℚ, g (V.mkQ x) = 1 :=
    Module.Projective.exists_dual_eq_one ℚ hq
  refine ⟨g.comp V.mkQ, ?_, ?_⟩
  · intro hf
    have h := congrArg (fun l : (ι → ℚ) →ₗ[ℚ] ℚ => l x) hf
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, hg] at h
    norm_num at h
  · intro y hy
    have hyq : V.mkQ y = 0 := (Submodule.Quotient.mk_eq_zero V).mpr hy
    simp only [LinearMap.comp_apply, hyq, map_zero]

/-- Evaluate a linear functional using its values at the coordinate vectors. -/
private theorem expand_linear [DecidableEq ι] (f : (ι → ℚ) →ₗ[ℚ] ℚ) (x : ι → ℚ) :
    (∑ i, f (Pi.single i 1) * x i) = f x := by
  have he : (∑ i, x i • (Pi.single i 1 : ι → ℚ)) = x := by
    ext j
    rw [Finset.sum_apply, Fintype.sum_eq_single j]
    · simp
    · intro i hi
      simp [Pi.single_eq_of_ne hi.symm]
  conv => rhs; rw [← he, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]

/-- One nonzero integral relation vanishes throughout the subspace. -/
private theorem one_equation (V : Submodule ℚ (ι → ℚ)) (hv : V ≠ ⊤) :
    ∃ c : ι → ℤ, c ≠ 0 ∧
      ∀ x : ι → ℕ, (fun i => (x i : ℚ)) ∈ V → (∑ i, c i * (x i : ℤ)) = 0 := by
  classical
  obtain ⟨f, hf, hann⟩ := annihilator V hv
  obtain ⟨d, hd, c, hc⟩ := clear_vector (fun i => f (Pi.single i 1))
  have he (z : ι → ℚ) : (∑ i, (c i : ℚ) * z i) = d * f z := by
    rw [← expand_linear f z, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hc, mul_assoc]
  refine ⟨c, ?_, ?_⟩
  · intro hzero
    apply hf
    apply LinearMap.ext
    intro z
    have h := he z
    rw [hzero] at h
    simpa [hd.ne', eq_comm] using h
  · intro x hx
    have h := he (fun i => (x i : ℚ))
    rw [hann _ hx, mul_zero] at h
    exact_mod_cast h

/-- Replace an entire finite cover by a finite set of integer equations. -/
theorem finite_equations (T : Finset (Submodule ℚ (ι → ℚ))) (hT : ∀ V ∈ T, V ≠ ⊤) :
    ∃ S : Finset (ι → ℤ), (∀ c ∈ S, c ≠ 0) ∧
      ∀ x : ι → ℕ, (∃ V ∈ T, (fun i => (x i : ℚ)) ∈ V) →
        ∃ c ∈ S, (∑ i, c i * (x i : ℤ)) = 0 := by
  classical
  choose c hc hf using fun V : ↥T => one_equation V.val (hT _ V.property)
  refine ⟨T.attach.image c, ?_, ?_⟩
  · intro v hv
    obtain ⟨V, _, rfl⟩ := Finset.mem_image.mp hv
    exact hc V
  · rintro x ⟨V, hv, hx⟩
    exact ⟨c ⟨V, hv⟩, Finset.mem_image_of_mem c (T.mem_attach _), hf ⟨V, hv⟩ x hx⟩

end SyracuseAmp

/-!
# The finite integral cover

Use a simultaneous reindexing of the matrix rows and columns so
the arithmetic estimate can be applied on any finite index type.
-/

set_option autoImplicit false

namespace SyracuseAmp

variable {ι : Type} [Fintype ι]

/-- Simultaneous reindexing preserves the divisibility at the corresponding row. -/
private theorem reindex_dvd {n : ℕ} (e : ι ≃ Fin n) (L : Matrix ι ι ℤ)
    (x a : ι → ℕ) (p : ℤ) (h : ∀ i, p^(a i) ∣ L.mulVec (fun j => (x j : ℤ)) i)
    (i : Fin n) : p^(a (e.symm i)) ∣
      (Matrix.reindex e e L).mulVec (fun j => (x (e.symm j) : ℤ)) i := by
  rw [Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv]
  simpa only [Function.comp_def, Equiv.symm_symm, Equiv.symm_apply_apply] using h (e.symm i)

/-- Two nonsingular integer forms and a strict deficit give finitely many integer equations. -/
theorem integer_of_subspace (hs : SyracuseSparse.subspace) : integer_cover := by
  intro ι hfin heq hn L M hL hM r hr
  let n := Fintype.card ι
  let e : ι ≃ Fin n := Fintype.equivFin ι
  obtain ⟨T, hT, hc⟩ := integral_spaces hs hn (Matrix.reindex e e L) (Matrix.reindex e e M)
    (by rwa [Matrix.det_reindex_self]) (by rwa [Matrix.det_reindex_self]) r hr
  obtain ⟨S, hS, hrel⟩ := finite_equations T hT
  let pull (c : Fin n → ℤ) (i : ι) := c (e i)
  refine ⟨S.image pull, ?_, ?_⟩
  · intro u hu
    obtain ⟨c, hc', rfl⟩ := Finset.mem_image.mp hu
    intro h
    apply hS _ hc'
    ext i
    simpa [pull] using congrFun h (e.symm i)
  intro x a b U hx hU ha hb h
  have hdef : (∏ i : Fin n, x (e.symm i))^r * U <
      (∏ i : Fin n, 2^(a (e.symm i)) * 3^(b (e.symm i)))^r := by
    rw [e.symm.prod_comp x, e.symm.prod_comp (fun j => 2^(a j)*3^(b j))]
    exact h
  obtain ⟨c, hmem, he⟩ := hrel (fun i => x (e.symm i))
    (hc _ (fun i => a (e.symm i)) (fun i => b (e.symm i)) U
      (fun i => hx _) (fun i => hU _) (reindex_dvd e L x a 2 ha)
      (reindex_dvd e M x b 3 hb) hdef)
  refine ⟨pull c, Finset.mem_image_of_mem pull hmem, ?_⟩
  rw [← e.symm.sum_comp (fun i => pull c i * (x i : ℤ))]
  simpa only [pull, Equiv.apply_symm_apply] using he

end SyracuseAmp

/-!
# One-sided bounds for the period of a Syracuse word

The logarithms are enclosed by Taylor sums with a proved remainder. For two
neighboring rationals the determinant identity controls every integer pair
between the prescribed period bounds, including nonprimitive multiples.
-/

set_option autoImplicit false

namespace SyracuseCapacity

/-- A rational enclosure of the natural logarithm of two. -/
lemma log_two_bounds :
    (0.69314718055994530941 : ℝ) < Real.log 2 ∧
    Real.log 2 < 0.69314718055994530942 := by
  have h := Real.sum_range_sub_log_div_le
    (x := (1 / 3 : ℝ)) (by norm_num) 24
  have ha : (1 + (1 / 3 : ℝ)) / (1 - 1 / 3) = 2 := by norm_num
  rw [ha, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)] at h
  have hlo := (abs_le.mp h).1
  have hhi := (abs_le.mp h).2
  norm_num [Finset.sum_range_succ] at hlo hhi
  exact ⟨by linarith only [hlo], by linarith only [hhi]⟩

/-- The corresponding enclosure of the natural logarithm of three. -/
lemma log_three_bounds :
    (1.09861228866810969139 : ℝ) < Real.log 3 ∧
    Real.log 3 < 1.09861228866810969140 := by
  have h := Real.sum_range_sub_log_div_le
    (x := (1 / 2 : ℝ)) (by norm_num) 36
  have ha : (1 + (1 / 2 : ℝ)) / (1 - 1 / 2) = 3 := by norm_num
  rw [ha, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h
  have hlo := (abs_le.mp h).1
  have hhi := (abs_le.mp h).2
  norm_num [Finset.sum_range_succ] at hlo hhi
  exact ⟨by linarith only [hlo], by linarith only [hhi]⟩

/-- Logarithmic excess of the dyadic denominator over the ternary numerator. -/
noncomputable def excess (H p : ℕ) : ℝ :=
  (H : ℝ) * Real.log 2 - (p : ℝ) * Real.log 3

/-- Two adjacent fractions of determinant one bound all positive excesses below
the sum of their denominators. -/
lemma excess_lower_of_neighbors (a b c d H p : ℕ)
    (hb : 0 < b) (hc : c * b = a * d + 1)
    (ha : excess a b < 0) (hd : 0 < excess c d)
    (hp : p < b + d) (hpos : 0 < excess H p) :
    excess c d ≤ excess H p := by
  let A : ℤ := (H : ℤ) * b - (a : ℤ) * p
  let B : ℤ := (c : ℤ) * p - (d : ℤ) * H
  have hdetZ : (c : ℤ) * b = (a : ℤ) * d + 1 := by exact_mod_cast hc
  have hu : (c : ℤ) * b - (a : ℤ) * d = 1 := by linarith only [hdetZ]
  have hj : (p : ℤ) = B * b + A * d := by
    calc
      (p : ℤ) = (p : ℤ) * ((c : ℤ) * b - (a : ℤ) * d) := by rw [hu, mul_one]
      _ = _ := by dsimp [A, B]; ring
  have hi : (H : ℤ) = B * a + A * c := by
    calc
      (H : ℤ) = (H : ℤ) * ((c : ℤ) * b - (a : ℤ) * d) := by rw [hu, mul_one]
      _ = _ := by dsimp [A, B]; ring
  have hAR : (A : ℝ) = (H : ℝ) * b - (a : ℝ) * p := by
    dsimp [A]
    push_cast
    rfl
  have hArewrite : (A : ℝ) * Real.log 2 =
      (b : ℝ) * excess H p + (p : ℝ) * (-excess a b) := by
    rw [hAR]
    unfold excess
    ring
  have habR : (0 : ℝ) < b := by exact_mod_cast hb
  have hppR : (0 : ℝ) ≤ p := by positivity
  have hlg : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hAr_pos : (0 : ℝ) < A := by
    by_contra hn
    have hz := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hn) hlg.le
    rw [hArewrite] at hz
    exact (not_lt_of_ge hz)
      (add_pos_of_pos_of_nonneg (mul_pos habR hpos) (mul_nonneg hppR (neg_pos.mpr ha).le))
  have hApos : (0 : ℤ) < A := by exact_mod_cast hAr_pos
  have hAone : (1 : ℤ) ≤ A := by omega
  have hAd : (d : ℤ) ≤ A * d := by
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hAone (show (0 : ℤ) ≤ d by positivity)
  have hBnonpos : B ≤ 0 := by
    by_contra hn
    have hBpos : 0 < B := lt_of_not_ge hn
    have hBone : (1 : ℤ) ≤ B := by omega
    have hBb : (b : ℤ) ≤ B * b := by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hBone (show (0 : ℤ) ≤ b by positivity)
    have hq := add_le_add hBb hAd
    rw [← hj] at hq
    have hpr : (p : ℤ) < (b : ℤ) + d := by exact_mod_cast hp
    exact (not_lt_of_ge hq) hpr
  have hjR : (p : ℝ) = (B : ℝ) * b + (A : ℝ) * d := by exact_mod_cast hj
  have hiR : (H : ℝ) = (B : ℝ) * a + (A : ℝ) * c := by exact_mod_cast hi
  have hform : excess H p =
      (A : ℝ) * excess c d + (B : ℝ) * excess a b := by
    unfold excess
    rw [hjR, hiR]
    ring
  have hAoneR : (1 : ℝ) ≤ A := by exact_mod_cast hAone
  have hBnonposR : (B : ℝ) ≤ 0 := by exact_mod_cast hBnonpos
  have hfirst : excess c d ≤ (A : ℝ) * excess c d := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hAoneR hd.le
  have hBterm := mul_nonneg_of_nonpos_of_nonpos hBnonposR ha.le
  rw [hform]
  exact hfirst.trans (le_add_of_nonneg_right hBterm)

/-- A period below the stated threshold has an explicit lower bound on its excess.
The two integer vectors need only straddle the logarithmic slope. -/
lemma excess_above {H p : ℕ} (hpos : 0 < excess H p)
    (a b c d : ℕ) (hb : 0 < b) (hc : c * b = a * d + 1)
    (hp : p < b + d) (t : ℝ) (ht : 0 < t)
    (ha : (a : ℝ) * 0.69314718055994530942 < (b : ℝ) * 1.09861228866810969139)
    (hd : t < (c : ℝ) * 0.69314718055994530941 - (d : ℝ) * 1.09861228866810969140) :
    t < excess H p := by
  obtain ⟨l, u⟩ := log_two_bounds
  obtain ⟨m, v⟩ := log_three_bounds
  have ha' : excess a b < 0 := by
    unfold excess
    exact sub_neg.mpr ((mul_le_mul_of_nonneg_left u.le (Nat.cast_nonneg _)).trans_lt
      (ha.trans_le (mul_le_mul_of_nonneg_left m.le (Nat.cast_nonneg _))))
  have hd' : t < excess c d :=
    hd.trans_le (sub_le_sub (mul_le_mul_of_nonneg_left l.le (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_left v.le (Nat.cast_nonneg _)))
  exact hd'.trans_le (excess_lower_of_neighbors a b c d H p hb hc ha' (ht.trans hd') hp hpos)

/-- After the first refinement, even the smallest possible excess forces a low entry. -/
lemma excess_second {H p : ℕ} (hpos : 0 < excess H p) (hp : p < 10590737) :
    1 / 16000000 < excess H p := by
  exact excess_above hpos 16785921 10590737 301994 190537 (by decide) (by decide)
    (by omega) _ (by norm_num) (by norm_num) (by norm_num)

/-- Below period 190537 the accumulated reciprocals must support several low entries. -/
lemma excess_short {H p : ℕ} (hpos : 0 < excess H p) (hp : p < 190537) :
    1 / 280000 < excess H p := by
  exact excess_above hpos 176251 111202 125743 79335 (by decide) (by decide)
    (by omega) _ (by norm_num) (by norm_num) (by norm_num)

/-- Even 25 entries at the baseline cannot supply this much excess. -/
lemma excess_small {H p : ℕ} (hpos : 0 < excess H p) (hp : p < 79335) :
    25 / 2310000 < excess H p := by
  exact excess_above hpos 50508 31867 75235 47468 (by decide) (by decide)
    (by omega) _ (by norm_num) (by norm_num) (by norm_num)

/-- Below the previous convergent even thirty baseline reciprocals are insufficient. -/
lemma excess_tiny {H p : ℕ} (hpos : 0 < excess H p) (hp : p < 47468) :
    30 / 2310000 < excess H p := by
  exact excess_above hpos 50508 31867 24727 15601 (by decide) (by decide)
    (by omega) _ (by norm_num) (by norm_num) (by norm_num)

end SyracuseCapacity

/-!
# Logarithmic excess at larger period scales

Two ratios close to one give short Taylor enclosures with narrow error bounds.
The enclosing pairs of rational slopes then bound positive excess at each scale.
-/

set_option autoImplicit false

namespace SyracuseCapacity

/-- A rational enclosure of the logarithm of `256/243`. -/
private theorem log_ratio_two_three :
    (0.052116001139014018361630787052784021366548285768294774291968407759677509664512890478827841902689 : ℝ) <
      Real.log (256 / 243) ∧
    Real.log (256 / 243) < 0.052116001139014018361630787052784021366548285768294774291968407759677509664512890478827841902690 := by
  have h := Real.sum_range_sub_log_div_le (x := (13 / 499 : ℝ)) (by norm_num) 31
  have harg : (1 + (13 / 499 : ℝ)) / (1 - 13 / 499) = 256 / 243 := by norm_num
  rw [harg, abs_of_pos (by norm_num : (0 : ℝ) < 13 / 499)] at h
  norm_num [Finset.sum_range_succ] at h
  obtain ⟨hlo, hhi⟩ := abs_le.mp h
  exact ⟨by linarith only [hlo], by linarith only [hhi]⟩

/-- A rational enclosure of the logarithm of `531441/524288`. -/
private theorem log_ratio_three_two :
    (0.013551033378355417815532535364953662335384141028143592523411823275452701199108005971985844832830 : ℝ) <
      Real.log (531441 / 524288) ∧
    Real.log (531441 / 524288) < 0.013551033378355417815532535364953662335384141028143592523411823275452701199108005971985844832831 := by
  have h := Real.sum_range_sub_log_div_le (x := (7153 / 1055729 : ℝ)) (by norm_num) 23
  have harg : (1 + (7153 / 1055729 : ℝ)) / (1 - 7153 / 1055729) = 531441 / 524288 := by norm_num
  rw [harg, abs_of_pos (by norm_num : (0 : ℝ) < 7153 / 1055729)] at h
  norm_num [Finset.sum_range_succ] at h
  obtain ⟨hlo, hhi⟩ := abs_le.mp h
  exact ⟨by linarith only [hlo], by linarith only [hhi]⟩

/-- Combine two logarithms of ratios to enclose the logarithms of two and three. -/
private theorem log_bounds_refined :
    ((0.693147180559945309417232121458176568075500134360255254120680009493393621969694715605863326996 : ℝ) < Real.log 2 ∧
      Real.log 2 < 0.693147180559945309417232121458176568075500134360255254120680009493393621969694715605863326997) ∧
    ((1.098612288668109691395245236922525704647490557822749451734694333637494293218608966873615754813 : ℝ) < Real.log 3 ∧
      Real.log 3 < 1.098612288668109691395245236922525704647490557822749451734694333637494293218608966873615754814) := by
  have hB : Real.log (256 / 243) = 8 * Real.log 2 - 5 * Real.log 3 := by
    rw [show (256 : ℝ) / 243 = (2 : ℝ)^8 / 3^5 by norm_num,
      Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    norm_num
  have hC : Real.log (531441 / 524288) = 12 * Real.log 3 - 19 * Real.log 2 := by
    rw [show (531441 : ℝ) / 524288 = (3 : ℝ)^12 / 2^19 by norm_num,
      Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    norm_num
  obtain ⟨hBlo, hBhi⟩ := log_ratio_two_three
  obtain ⟨hClo, hChi⟩ := log_ratio_three_two
  constructor
  · exact ⟨by linarith only [hB, hC, hBlo, hClo], by linarith only [hB, hC, hBhi, hChi]⟩
  · exact ⟨by linarith only [hB, hC, hBlo, hClo], by linarith only [hB, hC, hBhi, hChi]⟩

/-- An adjacent pair of slopes gives a uniform lower bound using the refined logarithm intervals. -/
private theorem excess_above_refined {H p : ℕ} (hpos : 0 < excess H p)
    (a b c d : ℕ) (hb : 0 < b) (hdet : c * b = a * d + 1)
    (hp : p < b + d) (bound : ℝ) (hbound : 0 < bound)
    (ha : (a : ℝ) * 0.693147180559945309417232121458176568075500134360255254120680009493393621969694715605863326997 <
      (b : ℝ) * 1.098612288668109691395245236922525704647490557822749451734694333637494293218608966873615754813)
    (hd : bound < (c : ℝ) * 0.693147180559945309417232121458176568075500134360255254120680009493393621969694715605863326996 -
      (d : ℝ) * 1.098612288668109691395245236922525704647490557822749451734694333637494293218608966873615754814) :
    bound < excess H p := by
  obtain ⟨⟨l₂, u₂⟩, ⟨l₃, u₃⟩⟩ := log_bounds_refined
  have hneg : excess a b < 0 := by
    unfold excess
    exact sub_neg.mpr ((mul_le_mul_of_nonneg_left u₂.le (Nat.cast_nonneg _)).trans_lt
      (ha.trans_le (mul_le_mul_of_nonneg_left l₃.le (Nat.cast_nonneg _))))
  have hlarge : bound < excess c d :=
    hd.trans_le (sub_le_sub (mul_le_mul_of_nonneg_left l₂.le (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_left u₃.le (Nat.cast_nonneg _)))
  exact hlarge.trans_le (excess_lower_of_neighbors a b c d H p hb hdet hneg
    (hbound.trans hlarge) hp hpos)

/-- Positive excess for periods below `2^147` is greater than `2⁻¹⁵⁰`. -/
theorem excess_wide {H p : ℕ} (hpos : 0 < excess H p) (hp : p < 2 ^ 147) :
    (1 : ℝ) / 2 ^ 150 < excess H p := by
  exact excess_above_refined hpos 400150092122719341414742538102872703744992097
    252466599014583305866715048411999465710443694 49640751450516424688384944890954638315952916
    31319827079776296150692564373472726097745399 (by decide) (by decide)
    (hp.trans_le (by decide)) _ (by positivity) (by norm_num) (by norm_num)

/-- Positive excess for periods below `2^69` is greater than `2⁻⁷⁵`. -/
theorem excess_medium {H p : ℕ} (hpos : 0 < excess H p) (hp : p < 2 ^ 69) :
    (1 : ℝ) / 2 ^ 75 < excess H p := by
  exact excess_above_refined hpos 12261796429850908150604 7736332199829210068325
    325919355854421968365 205632218873398596256 (by decide) (by decide)
    (hp.trans_le (by decide)) _ (by positivity) (by norm_num) (by norm_num)

/-- Positive excess for periods below `2^39` is greater than `2⁻⁴¹`. -/
theorem excess_close {H p : ℕ} (hpos : 0 < excess H p) (hp : p < 2 ^ 39) :
    (1 : ℝ) / 2 ^ 41 < excess H p := by
  exact excess_above_refined hpos 1193652440098 753110839881 217976794617 137528045312
    (by decide) (by decide) (hp.trans_le (by decide)) _ (by positivity) (by norm_num) (by norm_num)

end SyracuseCapacity

/-!
# Bounds on the dyadic gap

A lower bound on the logarithmic excess bounds the ratio of the dyadic
denominator to the gap between the dyadic and ternary powers.
-/

namespace SyracuseFactors

/-- An excess above `1 / M` bounds the dyadic power by `M + 1` times the gap. -/
private theorem power_le_of_excess (H p M : ℕ) (hg : 3 ^ p < 2 ^ H) (hM : 0 < M)
    (hsep : (1 : ℝ) / (M : ℝ) < SyracuseCapacity.excess H p) :
    2 ^ H ≤ (M + 1) * (2 ^ H - 3 ^ p) := by
  have htwo : (0 : ℝ) < 2 ^ H := by positivity
  have hthree : (0 : ℝ) < 3 ^ p := by positivity
  have hMReal : (0 : ℝ) < M := by exact_mod_cast hM
  have hlog : Real.log ((2 : ℝ) ^ H / 3 ^ p) = SyracuseCapacity.excess H p := by
    rw [SyracuseCapacity.excess, Real.log_div htwo.ne' hthree.ne', Real.log_pow, Real.log_pow]
  have hle := Real.log_le_sub_one_of_pos (div_pos htwo hthree)
  rw [hlog] at hle
  have hratio : (1 : ℝ) / M < ((2 : ℝ) ^ H - 3 ^ p) / 3 ^ p := by
    rw [sub_div, div_self hthree.ne']
    exact hsep.trans_le hle
  have hreal : (3 : ℝ) ^ p < ((2 : ℝ) ^ H - 3 ^ p) * (M : ℝ) := by
    simpa only [one_mul] using (div_lt_div_iff₀ hMReal hthree).mp hratio
  have hcast : ((3 ^ p : ℕ) : ℝ) ≤ ((M * (2 ^ H - 3 ^ p) : ℕ) : ℝ) := by
    simpa only [Nat.cast_mul, Nat.cast_sub hg.le, Nat.cast_pow, Nat.cast_ofNat, mul_comm] using
      hreal.le
  have hnat : 3 ^ p ≤ M * (2 ^ H - 3 ^ p) := by exact_mod_cast hcast
  calc
    2 ^ H = (2 ^ H - 3 ^ p) + 3 ^ p := (Nat.sub_add_cancel hg.le).symm
    _ ≤ (2 ^ H - 3 ^ p) + M * (2 ^ H - 3 ^ p) := Nat.add_le_add_left hnat _
    _ = (M + 1) * (2 ^ H - 3 ^ p) := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

/-- Bound the dyadic power in terms of the gap, using sharper bounds at small periods. -/
theorem dyadic_gap (H p : ℕ) (hp : 0 < p) (hg : 3 ^ p < 2 ^ H)
    (hsep : 1 / ((2 : ℝ) ^ 100 * (p : ℝ) ^ 75) < SyracuseCapacity.excess H p) :
    (p < 2 ^ 23 → 2 ^ H ≤ 2 ^ 24 * (2 ^ H - 3 ^ p)) ∧
    (p < 2 ^ 39 → 2 ^ H ≤ 2 ^ 42 * (2 ^ H - 3 ^ p)) ∧
    2 ^ H ≤ (2 ^ 101 * p ^ 75) * (2 ^ H - 3 ^ p) := by
  have hpReal : (0 : ℝ) < p := by exact_mod_cast hp
  have hpos : 0 < SyracuseCapacity.excess H p :=
    (by positivity : 0 < 1 / ((2 : ℝ) ^ 100 * (p : ℝ) ^ 75)).trans hsep
  refine ⟨?_, ?_, ?_⟩
  · intro hsmall
    have hsep' := SyracuseCapacity.excess_second hpos (hsmall.trans_le (by decide))
    have h := power_le_of_excess H p 16000000 hg (by decide)
      (by simpa only [Nat.cast_ofNat] using hsep')
    exact h.trans (Nat.mul_le_mul_right _ (by decide : 16000000 + 1 ≤ 2 ^ 24))
  · intro hsmall
    have hsep' := SyracuseCapacity.excess_close hpos hsmall
    have h := power_le_of_excess H p (2 ^ 41) hg (by positivity)
      (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hsep')
    exact h.trans (Nat.mul_le_mul_right _ (by decide : 2 ^ 41 + 1 ≤ 2 ^ 42))
  · have hM : 0 < (2 : ℕ) ^ 100 * p ^ 75 := by positivity
    have h := power_le_of_excess H p (2 ^ 100 * p ^ 75) hg hM
      (by simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hsep)
    have hfactor : 2 ^ 100 * p ^ 75 + 1 ≤ 2 ^ 101 * p ^ 75 := by
      calc
        _ ≤ (2 : ℕ) ^ 100 * p ^ 75 + 2 ^ 100 * p ^ 75 := Nat.add_le_add_left hM _
        _ = _ := by rw [show (2 : ℕ) ^ 101 = 2 ^ 100 + 2 ^ 100 by rw [pow_succ, mul_two],
          Nat.add_mul]
    exact h.trans (Nat.mul_le_mul_right _ hfactor)

end SyracuseFactors

/-!
# Binary scale at a low cut of the affine word

The scale is logarithmic in the period. At small periods the two sharper
approximations avoid paying the general logarithm bound.
-/

set_option autoImplicit false

namespace SyracuseLag

/-- The number of bits charged for the period and the normalized power gap. -/
def origin_bits (p : ℕ) : ℕ :=
  let q := Nat.log 2 p
  if p < 2^23 then q + 25 else if p < 2^39 then q + 43 else 177 + 76*q

/-- A linear function of the binary logarithm stays below the stated fraction of the period. -/
private lemma wide_bits (q : ℕ) (hq : 39 ≤ q) :
    100 * (177 + 76*q) ≤ 2^q := by
  induction q, hq using Nat.le_induction with
  | base => decide
  | succ q hq ih =>
    rw [pow_succ]
    omega

/-- The base charge is small as soon as the period reaches the first candidate. -/
theorem origin_small (p : ℕ) (hp : 190537 ≤ p) : 100 * origin_bits p ≤ p := by
  have hp0 : p ≠ 0 := by omega
  unfold origin_bits
  dsimp only
  split
  · rename_i h
    have hq := Nat.log_lt_of_lt_pow hp0 h
    omega
  · split
    · rename_i h
      have hq := Nat.log_lt_of_lt_pow hp0 h
      omega
    · rename_i h
      have hq := Nat.le_log_of_pow_le (by decide : 1 < 2) (le_of_not_gt h)
      exact (wide_bits _ hq).trans (Nat.pow_log_le_self _ hp0)

/-- At all scales the base charge alone exceeds two. -/
theorem origin_three (p : ℕ) : 3 ≤ origin_bits p := by
  unfold origin_bits
  dsimp only
  split_ifs <;> omega

/-- The power ratio and the period together fit into the base charge. -/
theorem power_cap (H p : ℕ) (hp : 0 < p) (hg : 3^p < 2^H)
    (hsep : 1 / ((2 : ℝ) ^ 100 * (p : ℝ) ^ 75) < SyracuseCapacity.excess H p) :
    ∃ T : ℕ, 2 ^ H ≤ T * (2 ^ H - 3 ^ p) ∧ p * T < 2 ^ origin_bits p := by
  obtain ⟨h₁, h₂, h₃⟩ := SyracuseFactors.dyadic_gap H p hp hg hsep
  let q := Nat.log 2 p
  have hq : p < 2 ^ (q+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
  unfold origin_bits
  dsimp only
  split
  · rename_i h
    refine ⟨2^24, h₁ h, ?_⟩
    have hh := Nat.mul_lt_mul_of_pos_right hq (by positivity : 0 < 2^24)
    rw [← pow_add] at hh
    exact hh
  · split
    · rename_i h
      refine ⟨2^42, h₂ h, ?_⟩
      have hh := Nat.mul_lt_mul_of_pos_right hq (by positivity : 0 < 2^42)
      rw [← pow_add] at hh
      exact hh
    · refine ⟨2^101 * p^75, h₃, ?_⟩
      calc
        p * (2^101 * p^75) = 2^101 * p^76 := by
          rw [show (76:ℕ) = 75+1 by rfl, pow_succ p 75]
          rw [← Nat.mul_assoc, Nat.mul_comm p, Nat.mul_assoc, Nat.mul_comm p]
        _ < 2^101 * (2^(q+1))^76 := Nat.mul_lt_mul_of_pos_left
          (Nat.pow_lt_pow_left hq (by decide : (76:ℕ) ≠ 0)) (by positivity)
        _ = 2^(177+76*q) := by
          rw [← pow_mul, ← pow_add, show 101+(q+1)*76 = 177+76*q by omega]

end SyracuseLag

/-!
# Absorbing a logarithmic period charge

A uniform linear lower bound on the combined bit budget implies an
exponential denominator bound beyond a uniform period threshold.
-/

set_option autoImplicit false

namespace SyracuseRotation

open SyracuseLag

/-- The binary exponential dominates the square from four on. -/
private theorem square_le_binary (n : ℕ) (hn : 4 ≤ n) : n*n ≤ 2^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ]
    nlinarith only [ih, Nat.mul_le_mul_right n hn, hn]

/-- Any fixed multiple of the period charge and one extra bit fits in a long lap. -/
theorem charge_sublinear (m : ℕ) :
    ∃ p₀ : ℕ, 0 < p₀ ∧ ∀ p : ℕ, p₀ ≤ p → m*(origin_bits p+1) ≤ p := by
  let z := 4 + 254*m
  refine ⟨2^z, by positivity, ?_⟩
  intro p hp
  let q := Nat.log 2 p
  have hq : z ≤ q := Nat.le_log_of_pow_le (by decide : 1 < 2) hp
  have h₄ : 4 ≤ q := (Nat.le_add_right _ _).trans hq
  have hx : 254*m ≤ q := (Nat.le_add_left _ _).trans hq
  have hb : origin_bits p+1 ≤ 254*q := by
    unfold origin_bits
    dsimp only
    change 4 ≤ Nat.log 2 p at h₄
    unfold q
    split_ifs <;> omega
  have hp0 : p ≠ 0 := (lt_of_lt_of_le (by positivity) hp).ne'
  calc
    m*(origin_bits p+1) ≤ m*(254*q) := Nat.mul_le_mul_left _ hb
    _ = 254*m*q := by ring
    _ ≤ q*q := Nat.mul_le_mul_right _ hx
    _ ≤ 2^q := square_le_binary q h₄
    _ ≤ p := Nat.pow_log_le_self _ hp0

/-- Recover an exponential lower bound for the denominator from a combined bit charge. -/
theorem charge_power (R : ℕ) (hR : 0 < R) :
    ∃ m p₀ : ℕ, 0 < m ∧ 0 < p₀ ∧ ∀ p K : ℕ, p₀ ≤ p → 0 < K →
      p < R*(Nat.clog 2 K + origin_bits p) → 2^p < K^m := by
  obtain ⟨p₀, h₀, hp⟩ := charge_sublinear (2*R)
  refine ⟨2*R, p₀, by positivity, h₀, ?_⟩
  intro p K h₁ hk hl
  have hc : Nat.clog 2 K ≤ Nat.log 2 K + 1 :=
    Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by decide : 1 < 2) K).le
  have hr := hl.trans_le (Nat.mul_le_mul_left R (Nat.add_le_add_right hc (origin_bits p)))
  have h : p < Nat.log 2 K * (2*R) := by
    nlinarith only [hr, hp p h₁]
  calc
    2^p < (2 : ℕ)^(Nat.log 2 K * (2*R)) :=
      Nat.pow_lt_pow_right (by decide) h
    _ = (2^Nat.log 2 K)^(2*R) := pow_mul _ _ _
    _ ≤ K^(2*R) := Nat.pow_le_pow_left (Nat.pow_log_le_self _ hk.ne') _

end SyracuseRotation

/-!
# Capped clock transport

Counts over a full lap are invariant under a shift of the starting cut.
Capping the letters bounds the loss under each block translation.
-/

set_option autoImplicit false

namespace SyracuseRotation.Cycle

/-- A periodic summand has the same sum over a lap starting at any cut. -/
private theorem periodic_sum (p a : ℕ) (f : ℕ → ℕ) (hf : ∀ i, f (i + p) = f i) :
    (∑ i ∈ Finset.range p, f (a + i)) = ∑ i ∈ Finset.range p, f i := by
  have ha : (∑ i ∈ Finset.range (a + p), f i) =
      (∑ i ∈ Finset.range a, f i) + ∑ i ∈ Finset.range p, f (a + i) := by
    rw [Finset.sum_range_add]
  have hp : (∑ i ∈ Finset.range (p + a), f i) =
      (∑ i ∈ Finset.range p, f i) + ∑ i ∈ Finset.range a, f i := by
    rw [Finset.sum_range_add]
    simp only [Nat.add_comm p, hf]
  rw [Nat.add_comm p a, ha] at hp
  omega

/-- The number of changed letters over a lap is independent of the starting cut. -/
theorem shifted_count (C : Cycle) (t a : ℕ) :
    ((Finset.range C.p).filter (fun i => C.e (a+i) ≠ C.e (a+i+t))).card = C.d t := by
  unfold d changes
  simp only [Finset.card_filter]
  refine periodic_sum C.p a (fun i => if C.e i ≠ C.e (i + t) then 1 else 0) ?_
  intro i
  simp only [Nat.add_right_comm i C.p t, C.ep]

/-- The sum on a block after capping each letter by the same bound. -/
private def cappedClock (C : Cycle) (a L M : ℕ) : ℕ :=
  ∑ i ∈ Finset.range L, min (C.e (a + i)) M

/-- One block translation loses at most the cap times the lap disagreement count. -/
private theorem capped_step (C : Cycle) (a L M : ℕ) (hl : L ≤ C.p) :
    cappedClock C a L M ≤ cappedClock C (a + L) L M + C.d L * M := by
  let cost (i : ℕ) := if C.e (a + i) ≠ C.e (a + i + L) then M else 0
  have hcost : (∑ i ∈ Finset.range C.p, cost i) = C.d L * M := by
    change (∑ i ∈ Finset.range C.p,
      if C.e (a + i) ≠ C.e (a + i + L) then M else 0) = C.d L * M
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul, shifted_count, Nat.cast_id]
  calc
    cappedClock C a L M ≤ ∑ i ∈ Finset.range L,
        (min (C.e (a + L + i)) M + cost i) := by
      apply Finset.sum_le_sum
      intro i _
      rw [Nat.add_right_comm a L i]
      by_cases h : C.e (a + i) = C.e (a + i + L)
      · simp [cost, h]
      · simp only [cost, if_pos h]
        exact (min_le_right _ _).trans (Nat.le_add_left _ _)
    _ = cappedClock C (a + L) L M + ∑ i ∈ Finset.range L, cost i := by
      rw [Finset.sum_add_distrib, cappedClock]
    _ ≤ cappedClock C (a + L) L M + C.d L * M := by
      rw [← hcost]
      exact Nat.add_le_add_left (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono hl) (fun _ _ _ => Nat.zero_le _)) _

/-- Capping permits transport from the terminal block to any of the first blocks. -/
theorem capped_transport (C : Cycle) (L N M : ℕ) (hl : L ≤ C.p)
    (hm : ∀ i < L, C.e (C.p-L+i) ≤ M) (j : ℕ) (hj : j < N) :
    C.clock (C.p-L) L ≤ C.clock (j*L) L + N * C.d L * M := by
  have hperiod (a : ℕ) : cappedClock C (a + C.p) L M = cappedClock C a L M := by
    simp only [cappedClock, Nat.add_right_comm a C.p, C.ep]
  have href : C.clock (C.p - L) L = cappedClock C (C.p - L) L M := by
    apply Finset.sum_congr rfl
    intro i hi
    exact (min_eq_left (hm i (Finset.mem_range.mp hi))).symm
  have hiter (k : ℕ) :
      cappedClock C (C.p - L) L M ≤
        cappedClock C (C.p - L + k * L) L M + k * (C.d L * M) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep := capped_step C (C.p - L + k * L) L M hl
      rw [Nat.succ_mul, ← Nat.add_assoc, Nat.succ_mul]
      omega
  have hcut : C.p - L + (j + 1) * L = j * L + C.p := by
    rw [Nat.succ_mul]
    omega
  have hc : cappedClock C (j * L) L M ≤ C.clock (j * L) L :=
    Finset.sum_le_sum (fun i _ => min_le_left (C.e (j * L + i)) M)
  have hcoef : (j + 1) * (C.d L * M) ≤ N * (C.d L * M) :=
    Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hj)
  have h := hiter (j + 1)
  rw [hcut, hperiod, ← href] at h
  exact h.trans (by simpa only [Nat.mul_assoc] using Nat.add_le_add hc hcoef)

end SyracuseRotation.Cycle

/-!
# Cyclic translations

Periodic indices descend to residues. Disagreement counts satisfy the
triangle inequality, and consecutive translates are distinct up to the
order of the lag.
-/

set_option autoImplicit false

namespace SyracuseRotation.Cycle

/-- Reduction modulo the period preserves any periodically extended value. -/
private theorem periodic_mod (f : ℕ → ℕ) (p : ℕ)
    (hp : ∀ i, f (i + p) = f i) (i : ℕ) : f (i % p) = f i := by
  have h (q : ℕ) : f (i % p + q * p) = f (i % p) := by
    induction q with
    | zero => simp
    | succ q ih => simp only [Nat.succ_mul, ← Nat.add_assoc, hp, ih]
  have hq := h (i / p)
  rw [Nat.mul_comm (i / p), Nat.mod_add_div] at hq
  exact hq.symm

/-- Reducing a cut modulo the period preserves its letter. -/
theorem letter_mod (C : Cycle) (i : ℕ) : C.e (i % C.p) = C.e i :=
  periodic_mod C.e C.p C.ep i

/-- Reducing a cut modulo the period preserves its state. -/
theorem state_mod (C : Cycle) (i : ℕ) : C.X (i % C.p) = C.X i :=
  periodic_mod C.X C.p C.xp i

/-- Disagreements across a composite shift are covered by the two shift counts. -/
theorem distance_sum (C : Cycle) (t u : ℕ) : C.d (t+u) ≤ C.d t + C.d u := by
  let B := (Finset.range C.p).filter (fun i => C.e (t + i) ≠ C.e (t + i + u))
  have hB : B.card = C.d u := shifted_count C u t
  have hs : C.changes (t + u) ⊆ C.changes t ∪ B := by
    intro i hi
    obtain ⟨hr, hn⟩ := Finset.mem_filter.mp hi
    by_cases h : C.e i = C.e (i + t)
    · apply Finset.mem_union_right
      refine Finset.mem_filter.mpr ⟨hr, ?_⟩
      rw [Nat.add_comm t i]
      intro he
      apply hn
      rw [← Nat.add_assoc, h, he]
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hr, h⟩)
  rw [← hB]
  exact (Finset.card_le_card hs).trans (Finset.card_union_le _ _)

/-- A lag and its reduction modulo the period have the same disagreements. -/
private theorem distance_mod (C : Cycle) (t : ℕ) : C.d (t % C.p) = C.d t := by
  have h (i : ℕ) : C.e (i + t % C.p) = C.e (i + t) := by
    rw [← C.letter_mod (i + t % C.p), ← C.letter_mod (i + t)]
    rw [Nat.add_mod i (t % C.p), Nat.mod_mod, ← Nat.add_mod]
  simp only [d, changes, h]

/-- Repeated translation costs at most the number of steps times the lag count. -/
theorem distance_mul (C : Cycle) (t k : ℕ) : C.d ((k*t)%C.p) ≤ k*C.d t := by
  rw [distance_mod]
  induction k with
  | zero => simp [d, changes]
  | succ k ih =>
    rw [Nat.succ_mul, Nat.succ_mul]
    exact (distance_sum C (k*t) t).trans (Nat.add_le_add_right ih _)

/-- Reversing a cyclic translation preserves the number of disagreements. -/
theorem distance_reverse (C : Cycle) (t : ℕ) (ht : t ≤ C.p) : C.d (C.p-t) = C.d t := by
  rw [← shifted_count C (C.p - t) t]
  have h (i : ℕ) : t + i + (C.p - t) = i + C.p := by omega
  congr 1
  ext i
  simp only [changes, Finset.mem_filter, h, C.ep, Nat.add_comm t i, ne_comm]

/-- Any step count returning to the starting residue is divisible by the order. -/
private theorem order_dvd (C : Cycle) (t k : ℕ) (hk : C.p ∣ k * t) : C.order t ∣ k := by
  let g := Nat.gcd t C.p
  have hg : 0 < g := Nat.gcd_pos_of_pos_right t C.hp
  have ht : t / g * g = t := Nat.div_mul_cancel (Nat.gcd_dvd_left t C.p)
  have hp : C.p / g * g = C.p := Nat.div_mul_cancel (Nat.gcd_dvd_right t C.p)
  have hcop : Nat.Coprime (C.p / g) (t / g) :=
    (Nat.coprime_div_gcd_div_gcd hg).symm
  obtain ⟨c, hc⟩ := hk
  have hh : C.p / g * c = t / g * k := by
    apply Nat.eq_of_mul_eq_mul_right hg
    calc
      _ = (C.p / g * g) * c := by ac_rfl
      _ = (t / g * g) * k := by rw [hp, ht, ← hc, Nat.mul_comm]
      _ = _ := by ac_rfl
  exact hcop.dvd_of_dvd_mul_left ⟨c, hh.symm⟩

/-- A positive number of steps below the order gives a nonzero residue. -/
theorem short_multiple (C : Cycle) (t k : ℕ) (hk : 0 < k) (hko : k < C.order t) :
    0 < (k*t)%C.p := by
  by_contra! h
  have hz : (k*t)%C.p = 0 := Nat.eq_zero_of_le_zero h
  exact (not_le_of_gt hko) (Nat.le_of_dvd hk (order_dvd C t k (Nat.dvd_of_mod_eq_zero hz)))

/-- Translates from the same cut at step counts below the order are distinct. -/
theorem translation_inj (C : Cycle) (t z i j : ℕ) (hi : i < C.order t) (hj : j < C.order t)
    (he : (z+i*t)%C.p = (z+j*t)%C.p) : i = j := by
  wlog hij : i ≤ j generalizing i j
  · exact (this j i hj hi he.symm (by omega)).symm
  by_contra hn
  have hshift : j*t = i*t+(j-i)*t := by
    rw [← Nat.add_mul, Nat.add_sub_of_le hij]
  have hmod : Nat.ModEq C.p (0+(z+i*t)) ((j-i)*t+(z+i*t)) := by
    rw [Nat.zero_add, show (j-i)*t+(z+i*t) = z+j*t by rw [hshift]; omega]
    exact he
  have hz := (Nat.ModEq.add_right_cancel' (z+i*t) hmod).symm
  change ((j-i)*t)%C.p = 0%C.p at hz
  rw [Nat.zero_mod] at hz
  exact (short_multiple C t (j-i) (by omega) (by omega)).ne' hz

end SyracuseRotation.Cycle

/-!
# Cyclic differences of words

The number of disagreements and the sum of positive letter differences are
independent of the starting cut and symmetric under reversal of the lag.
The positive differences control the gain of every shifted prefix within a lap.
-/

set_option autoImplicit false

namespace SyracuseLag

/-- The letter at a periodically extended index, with default zero for the empty word. -/
def letter (w : List ℕ) (i : ℕ) : ℕ := w.getD (i % w.length) 0

/-- Whether the letters at an index and its translate by the lag differ. -/
def differs (w : List ℕ) (t i : ℕ) : Bool := decide (letter w i ≠ letter w (i+t))

/-- The number of disagreements between the word and its translate by the lag. -/
def distance (w : List ℕ) (t : ℕ) : ℕ :=
  ((Finset.range w.length).filter (fun i => differs w t i)).card

/-- The sum over one lap of the positive differences from shifting by the lag. -/
def mass (w : List ℕ) (t : ℕ) : ℕ :=
  ∑ i ∈ Finset.range w.length, (letter w (i+t) - letter w i)

private theorem letter_period (w : List ℕ) (i : ℕ) :
    letter w (i + w.length) = letter w i := by
  simp only [letter, Nat.add_mod_right]

private theorem sum_period (p a : ℕ) (f : ℕ → ℕ) (hf : ∀ i, f (i + p) = f i) :
    (∑ i ∈ Finset.range p, f (a + i)) = ∑ i ∈ Finset.range p, f i := by
  have ha : (∑ i ∈ Finset.range (a + p), f i) =
      (∑ i ∈ Finset.range a, f i) + ∑ i ∈ Finset.range p, f (a + i) := by
    rw [Finset.sum_range_add]
  have hp : (∑ i ∈ Finset.range (p + a), f i) =
      (∑ i ∈ Finset.range p, f i) + ∑ i ∈ Finset.range a, f i := by
    rw [Finset.sum_range_add]
    simp only [Nat.add_comm p, hf]
  rw [Nat.add_comm p a, ha] at hp
  omega

/-- The disagreement count over a lap is independent of its starting cut. -/
theorem distance_translate (w : List ℕ) (t a : ℕ) :
    ((Finset.range w.length).filter (fun i => differs w t (a+i))).card = distance w t := by
  unfold distance
  simp only [Finset.card_filter]
  refine sum_period w.length a (fun i => if differs w t i then 1 else 0) ?_
  intro i
  have h : differs w t (i + w.length) = differs w t i := by
    unfold differs
    rw [Nat.add_right_comm i w.length t, letter_period, letter_period]
  exact congrArg (fun b : Bool => if b then 1 else 0) h

/-- The positive difference sum over a lap is independent of its starting cut. -/
theorem mass_translate (w : List ℕ) (t a : ℕ) :
    (∑ i ∈ Finset.range w.length, (letter w (a+i+t) - letter w (a+i))) = mass w t := by
  unfold mass
  refine sum_period w.length a (fun i => letter w (i + t) - letter w i) ?_
  intro i
  simp only [Nat.add_right_comm i w.length t, letter_period]

/-- Complementary lags have the same disagreement count. -/
theorem distance_complement (w : List ℕ) (t : ℕ) (ht : t ≤ w.length) :
    distance w (w.length-t) = distance w t := by
  have hdiff (i : ℕ) : differs w (w.length - t) (t + i) = differs w t i := by
    have hend : t + i + (w.length - t) = i + w.length := by omega
    unfold differs
    rw [hend, letter_period, Nat.add_comm t i]
    by_cases h : letter w i = letter w (i + t)
    · rw [h]
    · simp only [decide_eq_true h, decide_eq_true (Ne.symm h)]
  calc
    _ = ((Finset.range w.length).filter (fun i => differs w (w.length - t) (t + i))).card :=
      (distance_translate w (w.length - t) t).symm
    _ = _ := by simp only [hdiff, distance]

private theorem reverse_mass_eq (w : List ℕ) (t : ℕ) :
    (∑ i ∈ Finset.range w.length, (letter w i - letter w (i + t))) = mass w t := by
  have hsum : (∑ i ∈ Finset.range w.length, letter w (i + t)) =
      ∑ i ∈ Finset.range w.length, letter w i := by
    simpa only [Nat.add_comm t] using sum_period w.length t (letter w) (letter_period w)
  have hbalance : (∑ i ∈ Finset.range w.length,
      (letter w (i + t) + (letter w i - letter w (i + t)))) =
      ∑ i ∈ Finset.range w.length, (letter w i + (letter w (i + t) - letter w i)) := by
    apply Finset.sum_congr rfl
    intro i _
    omega
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsum] at hbalance
  exact Nat.add_left_cancel hbalance

/-- Complementary lags have the same positive difference sum. -/
theorem mass_complement (w : List ℕ) (t : ℕ) (ht : t ≤ w.length) :
    mass w (w.length-t) = mass w t := by
  calc
    _ = ∑ i ∈ Finset.range w.length, (letter w (t + i + (w.length - t)) - letter w (t + i)) :=
      (mass_translate w (w.length - t) t).symm
    _ = ∑ i ∈ Finset.range w.length, (letter w i - letter w (i + t)) := by
      apply Finset.sum_congr rfl
      intro i _
      have hend : t + i + (w.length - t) = i + w.length := by omega
      rw [hend, letter_period, Nat.add_comm t i]
    _ = _ := reverse_mass_eq w t

/-- Every disagreement contributes at least one to the sum of absolute differences. -/
theorem twice_mass (w : List ℕ) (t : ℕ) : distance w t ≤ 2 * mass w t := by
  calc
    distance w t ≤ ∑ i ∈ Finset.range w.length,
        ((letter w (i + t) - letter w i) + (letter w i - letter w (i + t))) := by
      unfold distance
      rw [Finset.card_filter]
      apply Finset.sum_le_sum
      intro i _
      by_cases h : letter w i = letter w (i + t)
      · simp [differs, h]
      · simp only [differs, decide_eq_true_eq, if_pos h]
        omega
    _ = 2 * mass w t := by
      rw [Finset.sum_add_distrib, reverse_mass_eq, ← mass, two_mul]

private theorem list_sum_eq_index_sum (v : List ℕ) :
    v.sum = ∑ j ∈ Finset.range v.length, v.getD j 0 := by
  induction v with
  | nil => simp
  | cons a v ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.sum_cons, List.getD_cons_zero, List.getD_cons_succ, ih, add_comm]

private theorem sum_rotate_take {w : List ℕ} (hp : 0 < w.length) (a : ℕ) {k : ℕ}
    (hk : k ≤ w.length) : ((w.rotate a).take k).sum = ∑ i ∈ Finset.range k, letter w (a + i) := by
  have hlen : ((w.rotate a).take k).length = k := by
    rw [List.length_take, List.length_rotate, min_eq_left hk]
  rw [list_sum_eq_index_sum, hlen]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i < ((w.rotate a).take k).length := by rw [hlen]; exact Finset.mem_range.mp hi
  rw [List.getD_eq_getElem _ 0 hi', List.getElem_take]
  simp only [letter, List.getElem_rotate, Nat.add_comm i a,
    List.getD_eq_getElem _ 0 (Nat.mod_lt _ hp)]

/-- Shifting a prefix of length at most one lap increases its sum by at most the positive mass. -/
theorem shifted_prefix (w : List ℕ) (a t k : ℕ) (hk : k ≤ w.length) :
    ((w.rotate (a+t)).take k).sum ≤ ((w.rotate a).take k).sum + mass w t := by
  by_cases hp : 0 < w.length
  · rw [sum_rotate_take hp (a + t) hk, sum_rotate_take hp a hk]
    calc
      _ ≤ ∑ i ∈ Finset.range k,
          (letter w (a + i) + (letter w (a + i + t) - letter w (a + i))) := by
        apply Finset.sum_le_sum
        intro i _
        rw [Nat.add_right_comm a t i]
        omega
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, ← mass_translate w t a]
        apply Nat.add_le_add_left
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk)
          (fun _ _ _ => Nat.zero_le _)
  · have hk0 : k = 0 := by omega
    subst k
    simp

end SyracuseLag

/-!
# Prime valuations of a paired state difference

At every cut the distance between distinct odd states is a positive even
integer. A matched row divides its distance by a power of two and multiplies
it by three, giving exact changes in the two prime valuations.
-/

set_option autoImplicit false

namespace SyracuseLag

/-- The dyadic and ternary valuations of the paired distances bound a common
divisor of the distance and follow exact transport when the row offsets agree. -/
theorem valuation_tracks_add (K : ℕ) (p : ℕ) (x y : ℕ → ℕ) (bad : ℕ → Bool)
    (hx : ∀ i, x (i+p) = x i) (hy : ∀ i, y (i+p) = y i)
    (hodd : ∀ i, x i % 2 ≠ 0 ∧ y i % 2 ≠ 0)
    (hneq : ∀ i, x i ≠ y i)
    (hrow : ∀ i, bad i = false → ∃ e : ℕ, 0 < e ∧
      2^e * x (i+1) = 3*x i + K ∧ 2^e * y (i+1) = 3*y i + K) :
    ∃ u v : ℕ → ℕ, (∀ i, 1 ≤ u i) ∧ (∀ i, v (i+p) = v i) ∧
      (∀ i, 2 ^ u i * 3 ^ v i ≤ max (x i) (y i)) ∧
      (∀ i, bad i = false → u (i+1) + 1 ≤ u i ∧ v (i+1) = v i + 1) := by
  let z (i : ℕ) := Nat.dist (x i) (y i)
  let u (i : ℕ) := (z i).factorization 2
  let v (i : ℕ) := (z i).factorization 3
  have hz (i : ℕ) : 0 < z i := Nat.dist_pos_of_ne (hneq i)
  refine ⟨u, v, ?_, ?_, ?_, ?_⟩
  · intro i
    apply (Nat.prime_two.dvd_iff_one_le_factorization (hz i).ne').mp
    apply Nat.dvd_of_mod_eq_zero
    change Nat.dist (x i) (y i) % 2 = 0
    obtain ⟨hxo, hyo⟩ := hodd i
    rcases le_total (x i) (y i) with h | h
    · rw [Nat.dist_eq_sub_of_le h]
      omega
    · rw [Nat.dist_eq_sub_of_le_right h]
      omega
  · intro i
    dsimp only [v, z]
    rw [hx, hy]
  · intro i
    have hc : Nat.Coprime (2 ^ u i) (3 ^ v i) :=
      ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
    have hd : 2 ^ u i * 3 ^ v i ∣ z i :=
      hc.mul_dvd_of_dvd_of_dvd (Nat.ordProj_dvd (z i) 2) (Nat.ordProj_dvd (z i) 3)
    refine (Nat.le_of_dvd (hz i) hd).trans ?_
    change Nat.dist (x i) (y i) ≤ max (x i) (y i)
    rw [Nat.dist_eq_max_sub_min]
    exact Nat.sub_le _ _
  · intro i hi
    obtain ⟨e, he, hxe, hye⟩ := hrow i hi
    have htransport : 2 ^ e * z (i+1) = 3 * z i := by
      dsimp only [z]
      rw [← Nat.dist_mul_left, hxe, hye, Nat.dist_add_add_right, Nat.dist_mul_left]
    have hfac := congrArg Nat.factorization htransport
    have hpow : (2 : ℕ) ^ e ≠ 0 := by positivity
    rw [Nat.factorization_mul hpow (hz (i+1)).ne',
      Nat.factorization_mul (by decide : (3 : ℕ) ≠ 0) (hz i).ne',
      Nat.prime_two.factorization_pow, Nat.prime_three.factorization] at hfac
    have hu : e + u (i+1) = u i := by
      simpa only [u, Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (2 : ℕ) ≠ 3), zero_add] using
        congrArg (fun f : ℕ →₀ ℕ => f 2) hfac
    have hv : v (i+1) = 1 + v i := by
      simpa only [v, Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (3 : ℕ) ≠ 2), zero_add] using
        congrArg (fun f : ℕ →₀ ℕ => f 3) hfac
    exact ⟨by omega, hv.trans (Nat.add_comm 1 _)⟩

/-- The paired valuation bounds for matched Syracuse rows with unit offset. -/
theorem valuation_tracks (p : ℕ) (x y : ℕ → ℕ) (bad : ℕ → Bool)
    (hx : ∀ i, x (i+p) = x i) (hy : ∀ i, y (i+p) = y i)
    (hodd : ∀ i, x i % 2 ≠ 0 ∧ y i % 2 ≠ 0)
    (hneq : ∀ i, x i ≠ y i)
    (hrow : ∀ i, bad i = false → ∃ e : ℕ, 0 < e ∧
      2^e * x (i+1) = 3*x i + 1 ∧ 2^e * y (i+1) = 3*y i + 1) :
    ∃ u v : ℕ → ℕ, (∀ i, 1 ≤ u i) ∧ (∀ i, v (i+p) = v i) ∧
      (∀ i, 2 ^ u i * 3 ^ v i ≤ max (x i) (y i)) ∧
      (∀ i, bad i = false → u (i+1) + 1 ≤ u i ∧ v (i+1) = v i + 1) :=
  valuation_tracks_add 1 p x y bad hx hy hodd hneq hrow

end SyracuseLag

/-!
# Common columns and spacing of states

Primitivity gives at least one exceptional column. A common stretch of
columns makes the ternary valuation of the difference grow along any
two representatives, including when the stretch crosses the cut.
-/

set_option autoImplicit false

namespace SyracuseColumns

open SyracuseLag

/-- The columns with a representative whose letter differs from the first one. -/
def marks (w : List ℕ) (a g : ℕ) : Finset ℕ :=
  (Finset.range g).filter fun i =>
    ∃ k ∈ Finset.range w.length, i+k*g < w.length ∧
      letter w (a+(i+k*g)) ≠ letter w (a+i)

/-- Taking the residue of the offset from a cut leaves its letter unchanged. -/
private theorem spacing_letter_mod (w : List ℕ) (a x : ℕ) :
    letter w (a + x % w.length) = letter w (a + x) := by
  simp only [letter, Nat.add_mod_mod]

/-- A common column has the same letter at every representative. -/
private theorem common_column_letter (w : List ℕ) (a g x : ℕ) (hg : 0 < g)
    (hp : 0 < w.length) (hd : g ∣ w.length) (h : x % g ∉ marks w a g) :
    letter w (a + x) = letter w (a + x % g) := by
  let y := x % w.length
  let k := y / g
  have hy : y < w.length := Nat.mod_lt _ hp
  have hmod : y % g = x % g := Nat.mod_mod_of_dvd _ hd
  have hdecomp : x % g + k * g = y := by
    rw [← hmod, Nat.mul_comm k g]
    exact Nat.mod_add_div y g
  have hk : k < w.length := (Nat.div_le_self _ _).trans_lt hy
  by_contra hletter
  apply h
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hg),
    k, Finset.mem_range.mpr hk, ?_, ?_⟩
  · rw [hdecomp]
    exact hy
  · rw [hdecomp, spacing_letter_mod]
    exact hletter

/-- A proper positive divisor of a primitive word has an exceptional column. -/
theorem marks_nonempty (w : List ℕ) (a g : ℕ) (hg : 0 < g) (hlt : g < w.length)
    (hd : g ∣ w.length)
    (hprim : ∀ t : ℕ, 0 < t → t < w.length → w.rotate t ≠ w) :
    (marks w a g).Nonempty := by
  have hp := hg.trans hlt
  by_contra hempty
  have hclear (j : ℕ) : j % g ∉ marks w a g := fun hj => hempty ⟨_, hj⟩
  have hshift (j : ℕ) : letter w (a + (j + g)) = letter w (a + j) := by
    rw [common_column_letter w a g (j + g) hg hp hd (hclear _),
      common_column_letter w a g j hg hp hd (hclear _), Nat.add_mod_right]
  have hrot : w.rotate (a + g) = w.rotate a := by
    apply List.ext_getElem (by simp only [List.length_rotate])
    intro j _ _
    have h := hshift j
    simp only [letter, List.getD_eq_getElem w 0 (Nat.mod_lt _ hp)] at h
    simpa only [List.getElem_rotate, show j + (a + g) = a + (j + g) by omega,
      Nat.add_comm j a] using h
  apply hprim g hg hlt
  apply List.rotate_injective a
  change (w.rotate g).rotate a = w.rotate a
  rw [List.rotate_rotate, Nat.add_comm g a]
  exact hrot

/-- The rows leading to the chosen cut have the same column in every copy. -/
private theorem preceding_column_residue {p g i n : ℕ} (hg : g ≤ p) (hd : g ∣ p)
    (hn : n ≤ g) (k j : ℕ) :
    (i + k * g + (p - n) + j) % g = (i + g - n + j) % g := by
  obtain ⟨q, hq⟩ := Nat.dvd_sub hd (dvd_refl g)
  have hindex : i + k * g + (p - n) + j = (i + g - n + j) + g * (k + q) := by
    rw [Nat.mul_add, Nat.mul_comm g k, ← hq]
    omega
  rw [hindex, Nat.add_mul_mod_self_left]

/-- Two different states after `n` common columns require one state at least `2 * 3^n`. -/
theorem spacing (w : List ℕ) (a g K : ℕ) (X : ℕ → ℕ)
    (hg : 0 < g) (hlt : g < w.length) (hd : g ∣ w.length)
    (hpos : ∀ e ∈ w, 0 < e)
    (hper : ∀ j, X (j+w.length) = X j)
    (hodd : ∀ j, X j % 2 ≠ 0)
    (hrow : ∀ j, 2^(letter w j) * X (j+1) = 3*X j + K)
    (hneq : ∀ j t, 0 < t → t < w.length → X j ≠ X (j+t))
    (i n k l : ℕ) (hi : i < g) (hn : n ≤ g)
    (hk : i+k*g < w.length) (hl : i+l*g < w.length) (hkl : k ≠ l)
    (hclear : ∀ j < n, (i+g-n+j)%g ∉ marks w a g) :
    2 * 3^n ≤ max (X (a+(i+k*g))) (X (a+(i+l*g))) := by
  have hp : 0 < w.length := (Nat.zero_le i).trans_lt (hi.trans hlt)
  let start (m : ℕ) := i + m * g + (w.length - n)
  let x (j : ℕ) := X (a + (start k + j))
  let y (j : ℕ) := X (a + (start l + j))
  let bad (j : ℕ) := decide (letter w (a + (start k + j)) ≠ letter w (a + (start l + j)))
  have hperiod (m j : ℕ) : X (a + (start m + (j + w.length))) = X (a + (start m + j)) := by
    rw [show a + (start m + (j + w.length)) = (a + (start m + j)) + w.length by omega, hper]
  have hxy (j : ℕ) : x j ≠ y j := by
    let base := a + i + (w.length - n) + j
    have hindex (m : ℕ) : a + (start m + j) = base + m * g := by
      dsimp only [start, base]
      omega
    have hordered {d e : ℕ} (hde : d < e) (he : e < w.length) : X (base + d) ≠ X (base + e) := by
      rw [show base + e = (base + d) + (e - d) by omega]
      exact hneq _ _ (by omega) (by omega)
    change X (a + (start k + j)) ≠ X (a + (start l + j))
    rw [hindex k, hindex l]
    rcases lt_or_gt_of_ne hkl with hlt' | hgt'
    · exact hordered (Nat.mul_lt_mul_of_pos_right hlt' hg) (by omega)
    · exact (hordered (Nat.mul_lt_mul_of_pos_right hgt' hg) (by omega)).symm
  have he (j : ℕ) : 0 < letter w j := by
    rw [letter, List.getD_eq_getElem _ 0 (Nat.mod_lt _ hp)]
    exact hpos _ (List.getElem_mem _)
  have hrows (j : ℕ) (hb : bad j = false) : ∃ e : ℕ, 0 < e ∧
      2^e * x (j+1) = 3*x j + K ∧ 2^e * y (j+1) = 3*y j + K := by
    have hsame : letter w (a + (start k + j)) = letter w (a + (start l + j)) := by
      simpa only [bad, decide_eq_false_iff_not, not_not] using hb
    refine ⟨_, he (a + (start k + j)), ?_, ?_⟩
    · simpa only [x, Nat.add_assoc] using hrow (a + (start k + j))
    · rw [hsame]
      simpa only [y, Nat.add_assoc] using hrow (a + (start l + j))
  obtain ⟨u, v, hu, _, hprod, hstep⟩ := valuation_tracks_add K w.length x y bad
    (hperiod k) (hperiod l) (fun j => ⟨hodd _, hodd _⟩) hxy hrows
  have hmatch (j : ℕ) (hj : j < n) : bad j = false := by
    have hboth (m : ℕ) : letter w (a + (start m + j)) = letter w (a + (i+g-n+j)%g) := by
      have hc : (start m + j) % g = (i+g-n+j)%g := preceding_column_residue hlt.le hd hn m j
      rw [← hc]
      exact common_column_letter w a g (start m + j) hg hp hd (by rw [hc]; exact hclear j hj)
    simpa only [bad, decide_eq_false_iff_not, not_not] using (hboth k).trans (hboth l).symm
  have hv (j : ℕ) (hj : j ≤ n) : j ≤ v j := by
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      have h := (hstep j (hmatch j (by omega))).2
      have hprev := ih (by omega)
      omega
  have hfinish (m : ℕ) : X (a + (start m + n)) = X (a + (i + m * g)) := by
    have heq : a + (start m + n) = (a + (i + m * g)) + w.length := by
      dsimp only [start]
      omega
    rw [heq, hper]
  calc
    2 * 3^n ≤ 2^(u n) * 3^(v n) := by
      have htwo : (2 : ℕ)^1 ≤ 2^(u n) := Nat.pow_le_pow_right (by decide) (hu n)
      rw [pow_one] at htwo
      exact Nat.mul_le_mul htwo (Nat.pow_le_pow_right (by decide) (hv n le_rfl))
    _ ≤ max (x n) (y n) := hprod n
    _ = _ := congrArg₂ max (hfinish k) (hfinish l)

end SyracuseColumns

/-!
# Disagreements along translation tracks

The lag visits every representative of a column modulo its gcd with the
period. A nonconstant column has a departure from each of two different
letter values, and distinct columns contribute disjoint sets of departures.
-/

set_option autoImplicit false

namespace SyracuseColumns

open SyracuseLag

/-- A multiple of the gcd is reached in fewer than `p` steps of lag `t` modulo `p`. -/
theorem reach_column {p t g : ℕ} (hp : 0 < p) (hd : Nat.gcd t p = g) (i k : ℕ) :
    ∃ m < p, Nat.ModEq p (i + m*t) (i + k*g) := by
  let u : ℤ := (k : ℤ) * Nat.gcdA t p
  let m : ℕ := (u % (p : ℤ)).toNat
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp
  have hm : (m : ℤ) = u % (p : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hp'.ne')
  have hlt : (m : ℤ) < p := hm ▸ Int.emod_lt_of_pos u hp'
  have hbez : (g : ℤ) = (t : ℤ) * Nat.gcdA t p + (p : ℤ) * Nat.gcdB t p := by
    rw [← hd]
    exact Nat.gcd_eq_gcd_ab t p
  have hu : u % (p : ℤ) + (p : ℤ) * (u / (p : ℤ)) = u := by
    simpa only [mul_comm] using Int.emod_add_ediv_mul u (p : ℤ)
  have hclock : (k : ℤ)*g = (m : ℤ)*t + (p : ℤ)*(u / (p : ℤ)*t + (k : ℤ)*Nat.gcdB t p) := by
    calc
      _ = u*t + (p : ℤ)*((k : ℤ)*Nat.gcdB t p) := by rw [hbez]; dsimp only [u]; ring
      _ = _ := by
        rw [hm]
        conv_lhs => rw [← hu]
        ring
  refine ⟨m, by exact_mod_cast hlt, Nat.modEq_iff_dvd.mpr
    ⟨u / (p : ℤ)*t + (k : ℤ)*Nat.gcdB t p, ?_⟩⟩
  push_cast
  rw [hclock]
  ring

/-- A path whose endpoint differs from its start has an edge leaving the starting value. -/
private theorem first_letter_exit (f : ℕ → ℕ) (n : ℕ) (h : f 0 ≠ f n) :
    ∃ j < n, f j = f 0 ∧ f j ≠ f (j+1) := by
  induction n with
  | zero => exact (h rfl).elim
  | succ n ih =>
    by_cases hstart : f 0 = f n
    · exact ⟨n, Nat.lt_succ_self n, hstart.symm, fun he => h (hstart.trans he)⟩
    · obtain ⟨j, hj, hvalue, hchange⟩ := ih hstart
      exact ⟨j, hj.trans (Nat.lt_succ_self n), hvalue, hchange⟩

/-- Congruent offsets from a cut have the same letter in the periodic word. -/
private theorem changes_letter_congr (w : List ℕ) (a : ℕ) {x y : ℕ}
    (h : Nat.ModEq w.length x y) : letter w (a+x) = letter w (a+y) := by
  exact congrArg (fun r => w.getD r 0) (h.add_left a)

/-- Each exceptional column contributes at least two disagreements at lag `t`. -/
theorem twice_marks (w : List ℕ) (a g t : ℕ) (hg : 0 < g) (ht : t < w.length)
    (hd : Nat.gcd t w.length = g) :
    2 * (marks w a g).card ≤ distance w t := by
  have hdivp : g ∣ w.length := hd ▸ Nat.gcd_dvd_right t w.length
  have hdivt : g ∣ t := hd ▸ Nat.gcd_dvd_left t w.length
  have hp := hg.trans_le (Nat.le_of_dvd ((Nat.zero_le t).trans_lt ht) hdivp)
  let D := (Finset.range w.length).filter (fun u => differs w t (a+u))
  let F (i : ℕ) := D.filter (fun u => u % g = i)
  have hcards : ∀ i ∈ marks w a g, 2 ≤ (F i).card := by
    intro i hmark
    obtain ⟨hi, k, _, _, hmark'⟩ := Finset.mem_filter.mp hmark
    have hil : i < g := Finset.mem_range.mp hi
    obtain ⟨m, hm, hreach⟩ := reach_column hp hd i k
    let f (j : ℕ) := letter w (a + (i+j*t))
    let r (j : ℕ) := (i+j*t) % w.length
    have hadd (j : ℕ) : Nat.ModEq w.length (i+j*t) (r j) := by
      change (i+j*t) % w.length = (r j) % w.length
      simp only [r, Nat.mod_mod]
    have hvalue (j : ℕ) : f j = letter w (a+r j) := changes_letter_congr w a (hadd j)
    have hstarts : f 0 = letter w (a+i) := by simp only [f, Nat.zero_mul, Nat.add_zero]
    have hends : f 0 ≠ f m := by
      rw [hstarts, show f m = letter w (a+(i+k*g)) from changes_letter_congr w a hreach]
      exact hmark'.symm
    have hloop : f w.length = f 0 := by
      rw [hstarts]
      have hz : Nat.ModEq w.length (w.length*t) 0 := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
      exact changes_letter_congr w a (by simpa only [Nat.add_zero] using hz.add_left i)
    have hback : f (m+0) ≠ f (m+(w.length-m)) := by
      rw [Nat.add_zero, Nat.add_sub_of_le hm.le, hloop]
      exact hends.symm
    obtain ⟨j, _, hj, hjchange⟩ := first_letter_exit f m hends
    obtain ⟨l, _, hl, hlchange⟩ := first_letter_exit (fun j => f (m+j)) (w.length-m) hback
    have hl' : f (m+l) = f m := by simpa only [Nat.add_zero] using hl
    have hlchange' : f (m+l) ≠ f (m+l+1) := by simpa only [Nat.add_assoc] using hlchange
    have hmem (z : ℕ) (hz : f z ≠ f (z+1)) : r z ∈ F i := by
      have hcolumn : r z % g = i := by
        have hmul : g ∣ z*t := dvd_mul_of_dvd_right hdivt z
        dsimp only [r]
        rw [Nat.mod_mod_of_dvd _ hdivp, Nat.add_mod, Nat.mod_eq_zero_of_dvd hmul,
          Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hil]
      have hnext : f (z+1) = letter w (a+r z+t) := by
        simpa only [f, Nat.add_mul, Nat.one_mul, Nat.add_assoc] using
          changes_letter_congr w a ((hadd z).add_right t)
      have hchange : letter w (a+r z) ≠ letter w (a+r z+t) := by
        rw [← hvalue z, ← hnext]
        exact hz
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hp), decide_eq_true hchange⟩,
          hcolumn⟩
    have hdistinct : r j ≠ r (m+l) := by
      intro hr
      apply hends
      rw [← hj, ← hl', hvalue j, hvalue (m+l), hr]
    have hsubset : ({r j, r (m+l)} : Finset ℕ) ⊆ F i := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hmem j hjchange
      · exact hmem (m+l) hlchange'
    simpa [hdistinct] using Finset.card_le_card hsubset
  have hdisjoint : (↑(marks w a g) : Set ℕ).PairwiseDisjoint F := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro u hui huj
    exact hij ((Finset.mem_filter.mp hui).2.symm.trans (Finset.mem_filter.mp huj).2)
  have hsubset : (marks w a g).biUnion F ⊆ D := by
    intro u hu
    obtain ⟨i, _, hui⟩ := Finset.mem_biUnion.mp hu
    exact (Finset.mem_filter.mp hui).1
  calc
    2 * (marks w a g).card = ∑ _i ∈ marks w a g, 2 := by simp [Nat.mul_comm]
    _ ≤ ∑ i ∈ marks w a g, (F i).card := Finset.sum_le_sum hcards
    _ = ((marks w a g).biUnion F).card := (Finset.card_biUnion hdisjoint).symm
    _ ≤ D.card := Finset.card_le_card hsubset
    _ = distance w t := distance_translate w t a

end SyracuseColumns

/-!
# Counting departures in exceptional columns

Each letter occurring in a nonconstant column has a changed source in
that column. Counting these sources gives an extra departure whenever a
column contains three distinct letters.
-/

set_option autoImplicit false

namespace SyracuseRotation.Cycle

/-- The residues of changed sources modulo the column width. -/
def exceptions (C : Cycle) (t g : ℕ) : Finset ℕ :=
  (C.changes t).image (fun z => z % g)

/-- Changed sources in a specified column. -/
private def departures (C : Cycle) (t g i : ℕ) : Finset ℕ :=
  (C.changes t).filter (fun z => z % g = i)

/-- Congruent cuts modulo the period have equal letters. -/
private theorem periodic_letter_eq (C : Cycle) {x y : ℕ} (h : Nat.ModEq C.p x y) :
    C.e x = C.e y := by
  rw [← C.letter_mod x, ← C.letter_mod y, show x%C.p = y%C.p from h]

/-- From any cut, positive-lag steps reach the letter at any cut in the same column. -/
private theorem column_reaches (C : Cycle) (t g x y : ℕ)
    (hd : Nat.gcd t C.p = g) (hxy : Nat.ModEq g x y) :
    ∃ k : ℕ, C.e (x+k*t) = C.e y := by
  have hgp : g ∣ C.p := hd ▸ Nat.gcd_dvd_right t C.p
  let u := y+x*C.p
  have hxu : x ≤ u := by
    have hh := Nat.mul_le_mul_left x (show 1 ≤ C.p from C.hp)
    rw [mul_one] at hh
    exact hh.trans (Nat.le_add_left _ _)
  have hup : Nat.ModEq C.p u y := by
    have hh : Nat.ModEq C.p (x*C.p) 0 := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)
    simpa only [u, Nat.add_zero] using hh.add_left y
  have hxu' : Nat.ModEq g x u := hxy.trans (hup.of_dvd hgp).symm
  obtain ⟨l, hl⟩ := (Nat.modEq_iff_dvd' hxu).mp hxu'
  have hu : x+l*g = u := by
    rw [Nat.mul_comm l g, ← hl, Nat.add_sub_of_le hxu]
  obtain ⟨k, _, hk⟩ := SyracuseColumns.reach_column C.hp hd x l
  exact ⟨k, C.periodic_letter_eq ((hu ▸ hk).trans hup)⟩

/-- A walk ending at a different letter has a departure from its initial letter. -/
private theorem walk_departure (f : ℕ → ℕ) (m : ℕ) (h : f 0 ≠ f m) :
    ∃ i < m, f i = f 0 ∧ f i ≠ f (i+1) := by
  induction m with
  | zero => exact (h rfl).elim
  | succ m ih =>
    by_cases he : f 0 = f m
    · exact ⟨m, Nat.lt_succ_self m, he.symm, fun hh => h (he.trans hh)⟩
    · obtain ⟨i, hi, hv, hd⟩ := ih he
      exact ⟨i, by omega, hv, hd⟩

/-- Adding the lag stays in the same column. -/
private theorem lag_column (C : Cycle) (t g x : ℕ) (hd : Nat.gcd t C.p = g) :
    (x+t)%g = x%g := by
  have hgt : g ∣ t := hd ▸ Nat.gcd_dvd_left t C.p
  have he := (Nat.modEq_zero_iff_dvd.mpr hgt).add_left x
  simpa only [Nat.ModEq, Nat.add_zero] using he

/-- A letter in a nonconstant column has a departure representative in one lap. -/
private theorem letter_departure (C : Cycle) (t g x y : ℕ)
    (hd : Nat.gcd t C.p = g) (hxy : x%g = y%g) (hne : C.e x ≠ C.e y) :
    ∃ w ∈ C.departures t g (x%g), C.e w = C.e x := by
  obtain ⟨m, hm⟩ := C.column_reaches t g x y hd hxy
  let f (i : ℕ) := C.e (x+i*t)
  have hstart : f 0 = C.e x := by simp [f]
  have hend : f 0 ≠ f m := by
    change f 0 ≠ C.e (x+m*t)
    rwa [hstart, hm]
  obtain ⟨j, _, hj, hchange⟩ := walk_departure f m hend
  let w := (x+j*t)%C.p
  have hw : Nat.ModEq C.p (x+j*t) w := by simp [Nat.ModEq, w]
  have hval : f j = C.e w := C.periodic_letter_eq hw
  have hnext : f (j+1) = C.e (w+t) := by
    simpa only [f, Nat.succ_mul, ← Nat.add_assoc] using C.periodic_letter_eq (hw.add_right t)
  have hbranch : C.e w ≠ C.e (w+t) := by
    rwa [hval, hnext] at hchange
  have hcol : w%g = x%g := by
    have hgp : g ∣ C.p := hd ▸ Nat.gcd_dvd_right t C.p
    have hgt : g ∣ t := hd ▸ Nat.gcd_dvd_left t C.p
    have ht := (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hgt j)).add_left x
    exact (hw.of_dvd hgp).symm.trans (by simpa only [Nat.add_zero] using ht)
  refine ⟨w, Finset.mem_filter.mpr ⟨?_, hcol⟩, hval.symm.trans (hj.trans hstart)⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ C.hp), hbranch⟩

/-- An exceptional column has at least two changed sources. -/
private theorem two_departures (C : Cycle) (t g i : ℕ) (hd : Nat.gcd t C.p = g)
    (hi : i ∈ C.exceptions t g) : 2 ≤ (C.departures t g i).card := by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
  have hne : C.e x ≠ C.e (x+t) := (Finset.mem_filter.mp hx).2
  have hcol := C.lag_column t g x hd
  obtain ⟨y, hy, hval⟩ := C.letter_departure t g (x+t) x hd hcol hne.symm
  rw [hcol] at hy
  have hxy : x ≠ y := by
    intro he
    exact hne ((congrArg C.e he).trans hval)
  have hsub : ({x, y} : Finset ℕ) ⊆ C.departures t g (x%g) := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨hx, rfl⟩
    · exact hy
  simpa [hxy] using Finset.card_le_card hsub

/-- A column with three letter values has at least three changed sources. -/
private theorem three_departures (C : Cycle) (t g x y z : ℕ) (hd : Nat.gcd t C.p = g)
    (hxy : x%g = y%g) (hxz : x%g = z%g)
    (hexy : C.e x ≠ C.e y) (hexz : C.e x ≠ C.e z) (heyz : C.e y ≠ C.e z) :
    (x%g ∈ C.exceptions t g) ∧ 3 ≤ (C.departures t g (x%g)).card := by
  obtain ⟨u, hu, heu⟩ := C.letter_departure t g x y hd hxy hexy
  obtain ⟨v, hv, hev⟩ := C.letter_departure t g y x hd hxy.symm hexy.symm
  obtain ⟨w, hw, hew⟩ := C.letter_departure t g z x hd hxz.symm hexz.symm
  rw [← hxy] at hv
  rw [← hxz] at hw
  have huv : u ≠ v := by
    intro h
    apply hexy
    rw [← heu, ← hev, h]
  have huw : u ≠ w := by
    intro h
    apply hexz
    rw [← heu, ← hew, h]
  have hvw : v ≠ w := by
    intro h
    apply heyz
    rw [← hev, ← hew, h]
  have hsub : ({u, v, w} : Finset ℕ) ⊆ C.departures t g (x%g) := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · exact hu
    · exact hv
    · exact hw
  refine ⟨Finset.mem_image.mpr ⟨u, (Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hu).2⟩, ?_⟩
  have hc : ({u, v, w} : Finset ℕ).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [huv, huw])]
    simp [hvw]
  simpa only [hc] using Finset.card_le_card hsub

/-- The exceptional columns partition the changed sources into their departure sets. -/
private theorem sum_departures (C : Cycle) (t g : ℕ) :
    (∑ i ∈ C.exceptions t g, (C.departures t g i).card) = C.d t := by
  symm
  apply Finset.card_eq_sum_card_fiberwise
  intro u hu
  change u%g ∈ C.exceptions t g
  exact Finset.mem_image.mpr ⟨u, hu, rfl⟩

/-- Constant columns and lower bounds on departures from exceptional columns. -/
theorem columns_spec (C : Cycle) (t g : ℕ) (hg : 0 < g) (hd : Nat.gcd t C.p = g) :
    (∀ i ∈ C.exceptions t g, i < g) ∧ 2*(C.exceptions t g).card ≤ C.d t ∧
      (∀ x y, x%g = y%g → x%g ∉ C.exceptions t g → C.e x = C.e y) ∧
      (∀ x y z, x%g = y%g → x%g = z%g → C.e x ≠ C.e y → C.e x ≠ C.e z →
        C.e y ≠ C.e z → 2*(C.exceptions t g).card+1 ≤ C.d t) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hi
    exact Nat.mod_lt _ hg
  · calc
      2*(C.exceptions t g).card = ∑ _i ∈ C.exceptions t g, (2 : ℕ) := by simp [Nat.mul_comm]
      _ ≤ ∑ i ∈ C.exceptions t g, (C.departures t g i).card :=
        Finset.sum_le_sum (fun i hi => C.two_departures t g i hd hi)
      _ = C.d t := C.sum_departures t g
  · intro x y hxy hnot
    by_contra! hne
    obtain ⟨w, hw, _⟩ := C.letter_departure t g x y hd hxy hne
    exact hnot (Finset.mem_image.mpr ⟨w, (Finset.mem_filter.mp hw).1, (Finset.mem_filter.mp hw).2⟩)
  · intro x y z hxy hxz hexy hexz heyz
    obtain ⟨hmark, hthree⟩ := C.three_departures t g x y z hd hxy hxz hexy hexz heyz
    calc
      2*(C.exceptions t g).card+1 =
          ∑ i ∈ C.exceptions t g, ((2 : ℕ) + if i = x%g then 1 else 0) := by
        simp [Finset.sum_add_distrib, hmark, Nat.mul_comm]
      _ ≤ ∑ i ∈ C.exceptions t g, (C.departures t g i).card := by
        apply Finset.sum_le_sum
        intro i hi
        by_cases he : i = x%g
        · simpa [he] using hthree
        · simpa [he] using C.two_departures t g i hd hi
      _ = C.d t := C.sum_departures t g

end SyracuseRotation.Cycle

/-!
# Integer numerators for an affine orbit

The gcd of the initial affine constant and the power gap divides every
rotated constant. Dividing by that gcd gives odd integer states with a
common additive term equal to the reduced denominator.
-/

set_option autoImplicit false

namespace SyracuseLag

/-- The affine constant of two successive words is obtained by composing their rows. -/
private theorem append_affine_constant (u v : List ℕ) :
    syracuseAffineConstant (u ++ v) =
      3 ^ v.length * syracuseAffineConstant u + 2 ^ u.sum * syracuseAffineConstant v := by
  induction u with
  | nil => simp [syracuseAffineConstant]
  | cons a u ih =>
    simp only [List.cons_append, syracuseAffineConstant, List.length_append, List.sum_cons]
    rw [ih, pow_add, pow_add]
    ring

/-- Moving the first letter to the end gives the exact row for the affine constants. -/
private theorem rotate_one_affine_constant (u : List ℕ) (hu : u ≠ [])
    (hg : 3 ^ u.length < 2 ^ u.sum) :
    2 ^ u.head! * syracuseAffineConstant (u.rotate 1) =
      3 * syracuseAffineConstant u + (2 ^ u.sum - 3 ^ u.length) := by
  cases u with
  | nil => contradiction
  | cons a v =>
    have hbalance :
        2 ^ a * syracuseAffineConstant ((a :: v).rotate 1) + 3 ^ (a :: v).length =
          3 * syracuseAffineConstant (a :: v) + 2 ^ (a :: v).sum := by
      simp only [List.rotate_cons_succ, List.rotate_zero, append_affine_constant,
        List.sum_cons, List.length_cons, syracuseAffineConstant,
        List.length_nil, pow_zero, mul_zero, add_zero]
      rw [pow_add, pow_succ]
      ring
    simp only [List.head!_cons]
    omega

/-- The letter at any cyclic cut is the head of its rotation. -/
private theorem head_cyclic_letter (w : List ℕ) (hp : 0 < w.length) (i : ℕ) :
    (w.rotate i).head! = letter w i := by
  have hi := Nat.mod_lt i hp
  rw [← List.rotate_mod w i, List.head!_eq_head?_getD, List.head?_rotate hi,
    List.getElem?_eq_getElem hi, letter, List.getD_eq_getElem w 0 hi]
  rfl

/-- The first affine term is odd and the later terms are even. -/
private theorem odd_affine_constant (u : List ℕ) (hu : u ≠ [])
    (hpos : ∀ a ∈ u, 0 < a) : Odd (syracuseAffineConstant u) := by
  cases u with
  | nil => contradiction
  | cons a v =>
    have ha := hpos a List.mem_cons_self
    change Odd (3 ^ v.length + 2 ^ a * syracuseAffineConstant v)
    exact ((by decide : Odd (3 : ℕ)).pow).add_even
      ((even_two.pow_of_ne_zero ha.ne').mul_right _)

/-- The positive power gap is odd. -/
private theorem odd_affine_gap (w : List ℕ) (hg : 3 ^ w.length < 2 ^ w.sum) :
    Odd (2 ^ w.sum - 3 ^ w.length) := by
  have hsum : w.sum ≠ 0 := by
    intro h
    rw [h, pow_zero] at hg
    have hthree : 0 < (3 : ℕ) ^ w.length := by positivity
    omega
  rw [Nat.odd_sub' hg.le]
  exact iff_of_true ((by decide : Odd (3 : ℕ)).pow) (even_two.pow_of_ne_zero hsum)

/-- An odd cofactor uniquely determines the exponent in a power-of-two factorization. -/
private theorem odd_cofactor_unique {a b x y : ℕ} (hx : ¬ 2 ∣ x) (hy : ¬ 2 ∣ y)
    (he : (2 : ℕ) ^ a * x = 2 ^ b * y) : a = b ∧ x = y := by
  have hx0 : x ≠ 0 := fun hz => hx (hz ▸ dvd_zero 2)
  have hy0 : y ≠ 0 := fun hz => hy (hz ▸ dvd_zero 2)
  have hf := congrArg (fun k : ℕ => k.factorization 2) he
  beta_reduce at hf
  rw [Nat.factorization_mul (by positivity) hx0, Nat.factorization_mul (by positivity) hy0,
    Finsupp.add_apply, Finsupp.add_apply, Nat.factorization_pow_self Nat.prime_two,
    Nat.factorization_pow_self Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd hx,
    Nat.factorization_eq_zero_of_not_dvd hy] at hf
  have hab : a = b := by simpa only [Nat.add_zero] using hf
  refine ⟨hab, Nat.eq_of_mul_eq_mul_left (show 0 < (2 : ℕ) ^ a by positivity) ?_⟩
  simpa only [hab] using he

/-- The reduced numerators of a primitive affine word are distinct odd periodic
states with a common additive term in the exact rows. -/
theorem scaled_orbit (w : List ℕ) (hpos : ∀ a ∈ w, 0 < a)
    (hprim : ∀ t : ℕ, 0 < t → t < w.length → w.rotate t ≠ w)
    (hg : 3^w.length < 2^w.sum) :
    let D := 2 ^ w.sum - 3 ^ w.length
    let g := Nat.gcd D (syracuseAffineConstant w)
    let K := D / g
    ∃ X : ℕ → ℕ, 0 < g ∧ 0 < K ∧ g * K = D ∧
      (∀ i, g * X i = syracuseAffineConstant (w.rotate i)) ∧
      (∀ i, X (i+w.length) = X i) ∧
      (∀ i, X i % 2 ≠ 0) ∧
      (∀ i, 2 ^ (letter w i) * X (i+1) = 3 * X i + K) ∧
      (∀ i t, 0 < t → t < w.length → X i ≠ X (i+t)) := by
  intro D g K
  have hw : w ≠ [] := by
    rintro rfl
    simp at hg
  have hp := List.length_pos_iff.mpr hw
  have hD : 0 < D := Nat.sub_pos_of_lt hg
  have hgd : g ∣ D := Nat.gcd_dvd_left _ _
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left _ hD
  have hfactorD : g * K = D := Nat.mul_div_cancel' hgd
  have hKpos : 0 < K := by
    apply Nat.pos_of_ne_zero
    intro hzero
    rw [hzero, mul_zero] at hfactorD
    omega
  have hgodd : Odd g :=
    (Nat.odd_mul.mp (show Odd (g * K) by rw [hfactorD]; exact odd_affine_gap w hg)).1
  have hconst (i : ℕ) :
      2 ^ letter w i * syracuseAffineConstant (w.rotate (i+1)) =
        3 * syracuseAffineConstant (w.rotate i) + D := by
    have hsum := (List.rotate_perm w i).sum_eq
    have hr := rotate_one_affine_constant (w.rotate i) (by simpa using hw)
      (by simpa only [List.length_rotate, hsum] using hg)
    simpa only [head_cyclic_letter w hp i, List.rotate_rotate, List.length_rotate, hsum] using hr
  have hdvd (i : ℕ) : g ∣ syracuseAffineConstant (w.rotate i) := by
    induction i with
    | zero => simpa only [List.rotate_zero] using Nat.gcd_dvd_right D (syracuseAffineConstant w)
    | succ i ih =>
      have h := dvd_add (dvd_mul_of_dvd_right ih 3) hgd
      rw [← hconst i] at h
      exact (hgodd.coprime_two_right.pow_right _).dvd_of_dvd_mul_left h
  let X (i : ℕ) := syracuseAffineConstant (w.rotate i) / g
  have hfactor (i : ℕ) : g * X i = syracuseAffineConstant (w.rotate i) :=
    Nat.mul_div_cancel' (hdvd i)
  have hperiod (i : ℕ) : X (i+w.length) = X i := by
    unfold X
    rw [← List.rotate_rotate, ← List.length_rotate w i, List.rotate_length]
  have hodd (i : ℕ) : X i % 2 ≠ 0 := by
    have h := odd_affine_constant (w.rotate i) (by simpa using hw)
      (fun a ha => hpos a (List.mem_rotate.mp ha))
    rw [← hfactor i] at h
    rw [Nat.odd_iff.mp (Nat.odd_mul.mp h).2]
    decide
  have hstep (i : ℕ) : 2 ^ letter w i * X (i+1) = 3 * X i + K := by
    apply Nat.eq_of_mul_eq_mul_left hgpos
    calc
      _ = 2 ^ letter w i * (g * X (i+1)) := by ring
      _ = 3 * (g * X i) + g * K := by rw [hfactor, hfactor, hfactorD]; exact hconst i
      _ = _ := by ring
  have hnext {i j : ℕ} (he : X i = X j) :
      letter w i = letter w j ∧ X (i+1) = X (j+1) := by
    apply odd_cofactor_unique
      (fun h => hodd (i+1) (Nat.mod_eq_zero_of_dvd h))
      (fun h => hodd (j+1) (Nat.mod_eq_zero_of_dvd h))
    rw [hstep i, hstep j, he]
  refine ⟨X, hgpos, hKpos, hfactorD, hfactor, hperiod, hodd, hstep, ?_⟩
  intro i t ht hlt he
  have hstates (k : ℕ) : X (i+k) = X (i+t+k) := by
    induction k with
    | zero => simpa only [Nat.add_zero] using he
    | succ k ih => simpa only [Nat.add_assoc] using (hnext ih).2
  have hrot : w.rotate i = w.rotate (i+t) := by
    apply List.ext_getElem (by simp only [List.length_rotate])
    intro k _ _
    have h := (hnext (hstates k)).1
    simp only [letter, List.getD_eq_getElem w 0 (Nat.mod_lt _ hp)] at h
    simpa only [List.getElem_rotate, Nat.add_comm k i, Nat.add_comm k (i+t)] using h
  apply hprim t ht hlt
  apply List.rotate_injective i
  change (w.rotate t).rotate i = w.rotate i
  rw [List.rotate_rotate, Nat.add_comm t i]
  exact hrot.symm

end SyracuseLag

/-!
# A height bound from the discrepancy of a cyclic word

Scale each term in the affine constant by three. The upper prefix
discrepancy then controls every scaled term by the same power of two.
All exponent comparisons use only natural numbers.
-/

set_option autoImplicit false

namespace SyracuseFactors

/-- Raising to the period converts a bound on prefix sums into a bound on powers. -/
lemma prefix_powers {p H k s L : ℕ} (hp : 0 < p) (hg : 3^p < 2^H)
    (hk : k ≤ p) (hs : p*s ≤ k*H + p*L) :
    2^s * 3^(p-k) ≤ 2^(H+L) := by
  have hcancel : H * (p-k) + k * H = H*p := by
    rw [mul_comm k H, ← mul_add, Nat.sub_add_cancel hk]
  have he : s*p + H*(p-k) ≤ (H+L)*p := by
    rw [mul_comm s p, add_mul, mul_comm L p]
    omega
  have hpow : (2^s * 3^(p-k))^p ≤ (2^(H+L))^p := by
    rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm (p-k) p, pow_mul 3]
    calc
      _ ≤ 2^(s*p) * (2^H)^(p-k) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hg.le _)
      _ = 2^(s*p + H*(p-k)) := by rw [pow_add, pow_mul 2 H]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) he
  by_contra! h
  exact (Nat.pow_lt_pow_left h hp.ne').not_ge hpow

/-- Multiply by an arbitrary initial dyadic scale to run the induction on suffixes. -/
private lemma scaled_constant (u : List ℕ) (z B : ℕ)
    (h : ∀ k < u.length, z * 2^(u.take k).sum * 3^(u.length-k) ≤ B) :
    3*z*syracuseAffineConstant u ≤ u.length * B := by
  induction u generalizing z with
  | nil => simp [syracuseAffineConstant]
  | cons a u ih =>
    have hh := h 0 (by simp)
    simp only [List.take_zero, List.sum_nil, pow_zero, mul_one, Nat.sub_zero,
      List.length_cons, pow_succ] at hh
    have htail := ih (z * 2^a) (by
      intro k hk
      have hk' := h (k+1) (by simpa only [List.length_cons, Nat.add_lt_add_iff_right] using hk)
      simpa only [List.take_succ_cons, List.sum_cons, List.length_cons,
        Nat.add_sub_add_right, pow_add, mul_assoc] using hk')
    rw [syracuseAffineConstant, List.length_cons]
    calc
      _ = z*(3^u.length*3) + 3*(z*2^a)*syracuseAffineConstant u := by ring
      _ ≤ B + u.length*B := Nat.add_le_add hh htail
      _ = _ := by ring

/-- Every prefix controlled by the same discrepancy gives a uniform affine bound. -/
theorem affine_cap (u : List ℕ) (L : ℕ)
    (hg : 3^u.length < 2^u.sum)
    (h : ∀ k < u.length, u.length * (u.take k).sum ≤ k * u.sum + u.length * L) :
    3 * syracuseAffineConstant u ≤ u.length * 2^(u.sum + L) := by
  have hp : 0 < u.length := List.length_pos_iff.mpr (by
    intro he
    simp [he] at hg)
  have hb := scaled_constant u 1 (2^(u.sum+L)) (by
    intro k hk
    rw [one_mul]
    exact prefix_powers hp hg hk.le (h k hk))
  rwa [mul_one] at hb

end SyracuseFactors

/-!
# Scores for factors of a mechanical word

Prefix sums in a factor differ from the zero-phase prefix sums by binary
carries. Each carry is monotone in the phase, so their sum distinguishes
the carry vectors and hence the factors.
-/

set_option autoImplicit false

namespace SyracuseFactors

/-- The lower mechanical word of slope `H / p`, indexed from zero. -/
def mechanicalLetter (p H i : ℕ) : ℕ := (i + 1) * H / p - i * H / p

/-- The extra unit in the prefix quotient at the given phase. -/
private def prefixCarry (p H phase s : ℕ) : ℕ := (phase + (s * H) % p) / p

/-- The number of prefixes of length at most `t` that carry at the start `i`. -/
def mechanicalScore (p H t i : ℕ) : ℕ :=
  ∑ k ∈ Finset.range t, prefixCarry p H ((i * H) % p) (k + 1)

/-- At a phase strictly below the denominator a prefix can carry at most once. -/
private theorem prefixCarry_le_one {p H phase s : ℕ} (hp : 0 < p) (hr : phase < p) :
    prefixCarry p H phase s ≤ 1 := by
  unfold prefixCarry
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul hp).mpr
  have hs := Nat.mod_lt (s * H) hp
  omega

/-- There are at most `t + 1` possible scores for length-`t` factors. -/
theorem mechanicalScore_le (p H t i : ℕ) (hp : 0 < p) : mechanicalScore p H t i ≤ t := by
  calc
    _ ≤ ∑ _k ∈ Finset.range t, (1 : ℕ) :=
      Finset.sum_le_sum (fun _ _ => prefixCarry_le_one hp (Nat.mod_lt _ hp))
    _ = _ := by simp

/-- The floor of a sum splits into the two floors and their carry. -/
private theorem prefix_quotient {p : ℕ} (hp : 0 < p) (H i s : ℕ) :
    (i + s) * H / p = i * H / p + s * H / p + prefixCarry p H ((i * H) % p) s := by
  have hsplit : (i + s) * H =
      (i * H % p + s * H % p) + p * (i * H / p + s * H / p) := by
    calc
      (i + s) * H = i * H + s * H := by ring
      _ = (i * H % p + p * (i * H / p)) + (s * H % p + p * (s * H / p)) :=
        congrArg₂ (· + ·) (Nat.mod_add_div (i * H) p).symm (Nat.mod_add_div (s * H) p).symm
      _ = _ := by ring
  rw [hsplit, Nat.add_mul_div_left _ _ hp]
  unfold prefixCarry
  ac_rfl

/-- Equal sums of pointwise ordered carries imply equality at every coordinate. -/
private theorem prefixCarry_eq_of_order {p H t r u : ℕ} (hphase : r ≤ u)
    (hscore : (∑ k ∈ Finset.range t, prefixCarry p H r (k + 1)) =
      ∑ k ∈ Finset.range t, prefixCarry p H u (k + 1)) {k : ℕ} (hk : k < t) :
    prefixCarry p H r (k + 1) = prefixCarry p H u (k + 1) := by
  have hle (a : ℕ) : prefixCarry p H r (a + 1) ≤ prefixCarry p H u (a + 1) :=
    Nat.div_le_div_right (Nat.add_le_add_right hphase _)
  by_contra hne
  have hlt := Finset.sum_lt_sum (fun a _ => hle a)
    ⟨k, Finset.mem_range.mpr hk, lt_of_le_of_ne (hle k) hne⟩
  exact (ne_of_lt hlt) hscore

/-- Equal scores identify every mechanical letter in the two factors. -/
theorem mechanicalLetter_eq_of_score {p H t i j : ℕ} (hp : 0 < p)
    (hscore : mechanicalScore p H t i = mechanicalScore p H t j) {k : ℕ} (hk : k < t) :
    mechanicalLetter p H (i + k) = mechanicalLetter p H (j + k) := by
  let r := (i * H) % p
  let u := (j * H) % p
  have heq (s : ℕ) (hs : s ≤ t) : prefixCarry p H r s = prefixCarry p H u s := by
    cases s with
    | zero =>
      have hr : r < p := Nat.mod_lt _ hp
      have hu : u < p := Nat.mod_lt _ hp
      simp only [prefixCarry, zero_mul, Nat.zero_mod, Nat.add_zero,
        Nat.div_eq_of_lt hr, Nat.div_eq_of_lt hu]
    | succ s =>
      rcases le_total r u with hru | hur
      · exact prefixCarry_eq_of_order hru hscore (by omega)
      · exact (prefixCarry_eq_of_order hur hscore.symm (by omega)).symm
  have hkcarry := heq k hk.le
  have hscarry := heq (k + 1) (Nat.succ_le_of_lt hk)
  unfold mechanicalLetter
  rw [Nat.add_assoc, Nat.add_assoc, prefix_quotient hp H i (k + 1), prefix_quotient hp H i k,
    prefix_quotient hp H j (k + 1), prefix_quotient hp H j k]
  change i * H / p + (k + 1) * H / p + prefixCarry p H r (k + 1) -
      (i * H / p + k * H / p + prefixCarry p H r k) =
    j * H / p + (k + 1) * H / p + prefixCarry p H u (k + 1) -
      (j * H / p + k * H / p + prefixCarry p H u k)
  rw [hkcarry, hscarry]
  omega

end SyracuseFactors

/-!
# Prefix discrepancy of an edited mechanical word

The shortfall on the complementary arc is bounded by the number of edited
letters because the reference letters are at most two and the actual letters
are positive. Subtracting the complementary bound controls the prefix.
-/

set_option autoImplicit false

namespace SyracuseFactors

/-- The number of positions different from the mechanical word of the same mean. -/
def edits (w : List ℕ) : ℕ :=
  ((Finset.range w.length).filter (fun i =>
    w.getD i 0 ≠ (i + 1) * w.sum / w.length - i * w.sum / w.length)).card

/-- A letter of the word, extended periodically over the natural cut indices. -/
private def cyclicLetter (w : List ℕ) (i : ℕ) : ℕ := w.getD (i % w.length) 0

/-- The sum of `k` consecutive actual letters starting at cut `i`. -/
private def arcSum (w : List ℕ) (i k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range k, cyclicLetter w (i + j)

/-- Indexing every position gives the sum of a list. -/
private theorem list_sum_eq_index_sum (w : List ℕ) :
    w.sum = ∑ j ∈ Finset.range w.length, w.getD j 0 := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.sum_cons, List.getD_cons_zero, List.getD_cons_succ, ih, add_comm]

/-- The periodic sum agrees with the corresponding prefix of the rotated word. -/
private theorem arcSum_eq_take {w : List ℕ} (hp : 0 < w.length) (i : ℕ) {k : ℕ}
    (hk : k ≤ w.length) : arcSum w i k = ((w.rotate i).take k).sum := by
  have hlen : ((w.rotate i).take k).length = k := by
    rw [List.length_take, List.length_rotate, min_eq_left hk]
  rw [list_sum_eq_index_sum, hlen]
  unfold arcSum
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j < ((w.rotate i).take k).length := by rw [hlen]; exact Finset.mem_range.mp hj
  rw [List.getD_eq_getElem _ 0 hj', List.getElem_take]
  simp only [cyclicLetter, List.getElem_rotate, Nat.add_comm j i,
    List.getD_eq_getElem w 0 (Nat.mod_lt _ hp)]

/-- Reducing a mechanical index modulo its denominator leaves the letter unchanged. -/
private theorem mechanicalLetter_mod {p : ℕ} (hp : 0 < p) (H i : ℕ) :
    mechanicalLetter p H i = mechanicalLetter p H (i % p) := by
  let r := i % p
  let q := i / p
  have hsplit : i = r + p * q := (Nat.mod_add_div i p).symm
  have hquot (s : ℕ) : (s + p * q) * H / p = s * H / p + q * H := by
    rw [show (s + p * q) * H = s * H + p * (q * H) by ring, Nat.add_mul_div_left _ _ hp]
  unfold mechanicalLetter
  conv_lhs => rw [hsplit]
  rw [show r + p * q + 1 = (r + 1) + p * q by omega, hquot, hquot]
  change (r + 1) * H / p + q * H - (r * H / p + q * H) = (r + 1) * H / p - r * H / p
  omega

/-- A mechanical letter is at most two when the mean is less than two. -/
private theorem mechanicalLetter_le_two {p H : ℕ} (hp : 0 < p) (hmean : H < 2 * p) (i : ℕ) :
    mechanicalLetter p H i ≤ 2 := by
  have hi := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self (i * H / p))
  have hbound : (i + 1) * H < (i * H / p + 3) * p := by
    calc
      _ = i * H + H := by ring
      _ < (i * H / p + 1) * p + 2 * p := Nat.add_lt_add hi hmean
      _ = _ := by ring
  have hdiv := (Nat.div_lt_iff_lt_mul hp).mpr hbound
  unfold mechanicalLetter
  omega

/-- Mechanical letters telescope to the increment of the cumulative quotient. -/
private theorem sum_mechanicalLetter (p H i k : ℕ) :
    (∑ j ∈ Finset.range k, mechanicalLetter p H (i + j)) = (i + k) * H / p - i * H / p := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    unfold mechanicalLetter
    rw [Nat.add_assoc]
    have h₁ : i * H / p ≤ (i + k) * H / p := by
      apply Nat.div_le_div_right
      exact Nat.mul_le_mul_right H (by omega)
    have h₂ : (i + k) * H / p ≤ (i + (k + 1)) * H / p := by
      apply Nat.div_le_div_right
      exact Nat.mul_le_mul_right H (by omega)
    omega

/-- A mechanical arc, increased by one, dominates its length times the mean. -/
private theorem mul_length_le_mechanical {p : ℕ} (hp : 0 < p) (H i k : ℕ) :
    k * H ≤ p * ((∑ j ∈ Finset.range k, mechanicalLetter p H (i + j)) + 1) := by
  rw [sum_mechanicalLetter]
  have h₁ : i * H / p + k * H / p ≤ (i + k) * H / p := by
    apply (Nat.le_div_iff_mul_le hp).mpr
    rw [add_mul, add_mul i k H]
    exact add_le_add (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)
  have h₂ : k * H < (k * H / p + 1) * p :=
    (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self (k * H / p))
  calc
    _ ≤ (k * H / p + 1) * p := h₂.le
    _ ≤ ((i + k) * H / p - i * H / p + 1) * p := Nat.mul_le_mul_right _ (by omega)
    _ = _ := mul_comm _ _

/-- The indicator that an original index is an edited position. -/
private def editIndicator (w : List ℕ) (r : ℕ) : ℕ :=
  if w.getD r 0 ≠ mechanicalLetter w.length w.sum r then 1 else 0

/-- A cyclic arc of length at most one lap encounters at most `edits w` edits. -/
private theorem sum_editIndicator_le {w : List ℕ} (hp : 0 < w.length) (i : ℕ) {k : ℕ}
    (hk : k ≤ w.length) :
    (∑ j ∈ Finset.range k, editIndicator w ((i + j) % w.length)) ≤ edits w := by
  unfold editIndicator edits
  rw [← Finset.card_filter]
  apply Finset.card_le_card_of_injOn (fun j : ℕ => (i + j) % w.length)
  · intro j hj
    have hbad := (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hp), hbad⟩
  · intro a ha b hb he
    have ha' := (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).1).trans_le hk
    have hb' := (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).1).trans_le hk
    have hmod : Nat.ModEq w.length (a + i) (b + i) := by
      change (a + i) % w.length = (b + i) % w.length
      rwa [add_comm a i, add_comm b i]
    have hc := Nat.ModEq.add_right_cancel' i hmod
    change a % w.length = b % w.length at hc
    rwa [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at hc

/-- An actual positive letter falls short of its reference by at most one edit. -/
private theorem mechanicalLetter_le_with_edit {w : List ℕ} (hp : 0 < w.length)
    (hpositive : ∀ a ∈ w, 0 < a) (hmean : w.sum < 2 * w.length) (i : ℕ) :
    mechanicalLetter w.length w.sum i ≤ cyclicLetter w i + editIndicator w (i % w.length) := by
  let r := i % w.length
  rw [mechanicalLetter_mod hp w.sum i]
  change mechanicalLetter w.length w.sum r ≤ w.getD r 0 + editIndicator w r
  have hr : r < w.length := Nat.mod_lt _ hp
  have ha : 0 < w.getD r 0 := hpositive _ (by
    rw [List.getD_eq_getElem w 0 hr]
    exact List.getElem_mem hr)
  unfold editIndicator
  by_cases he : w.getD r 0 = mechanicalLetter w.length w.sum r
  · rw [if_neg (not_not_intro he), add_zero, he]
  · rw [if_pos he]
    exact (mechanicalLetter_le_two hp hmean r).trans (by omega)

/-- The complementary arc controls the excess of an edited prefix over the mean. -/
theorem edit_prefix_bound (w : List ℕ) (hpositive : ∀ a ∈ w, 0 < a)
    (hmean : w.sum < 2 * w.length) (i k : ℕ) (hk : k ≤ w.length) :
    w.length * ((w.rotate i).take k).sum ≤ k * w.sum + w.length * (edits w + 1) := by
  have hp : 0 < w.length := by omega
  let m := w.length - k
  have hm : m ≤ w.length := Nat.sub_le _ _
  have hlen : k + m = w.length := Nat.add_sub_of_le hk
  have hwhole : arcSum w i w.length = w.sum := by
    rw [arcSum_eq_take hp i le_rfl, ← List.length_rotate w i, List.take_length]
    exact (List.rotate_perm w i).sum_eq
  have harcs : arcSum w i k + arcSum w (i + k) m = w.sum := by
    rw [← hwhole, ← hlen]
    unfold arcSum
    rw [Finset.sum_range_add]
    simp only [Nat.add_assoc]
  have hmech : (∑ j ∈ Finset.range m, mechanicalLetter w.length w.sum (i + k + j)) ≤
      arcSum w (i + k) m + edits w := by
    calc
      _ ≤ ∑ j ∈ Finset.range m, (cyclicLetter w (i + k + j) +
          editIndicator w ((i + k + j) % w.length)) :=
        Finset.sum_le_sum (fun j _ => mechanicalLetter_le_with_edit hp hpositive hmean (i + k + j))
      _ ≤ _ := by
        rw [Finset.sum_add_distrib]
        exact Nat.add_le_add_left (sum_editIndicator_le hp (i + k) hm) _
  have hlower : m * w.sum ≤ w.length * (arcSum w (i + k) m + edits w + 1) :=
    (mul_length_le_mechanical hp w.sum (i + k) m).trans
      (Nat.mul_le_mul_left _ (Nat.succ_le_succ hmech))
  have hbound : w.length * arcSum w i k + w.length * arcSum w (i + k) m ≤
      (k * w.sum + w.length * (edits w + 1)) + w.length * arcSum w (i + k) m := by
    calc
      _ = w.length * w.sum := by rw [← mul_add, harcs]
      _ = k * w.sum + m * w.sum := by rw [← add_mul, hlen]
      _ ≤ k * w.sum + w.length * (arcSum w (i + k) m + edits w + 1) := Nat.add_le_add_left hlower _
      _ = _ := by ring
  rw [← arcSum_eq_take hp i hk]
  exact Nat.add_le_add_iff_right.mp hbound

end SyracuseFactors

/-!
# Balance and the mechanical rotation

A maximum of the centered prefix walk gives a rotation whose prefixes lie
below the mean. If equal-length factors differ by at most one, conservation
of their sums identifies these prefixes with the lower mechanical word.
-/

set_option autoImplicit false

namespace SyracuseFactors

/-- The sum of a window read in the periodic extension of the word. -/
private def windowSum (w : List ℕ) (i k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range k, w.getD ((i + j) % w.length) 0

/-- The sum of a list agrees with the sum over its valid positions. -/
private theorem sum_indexed_letters (v : List ℕ) :
    v.sum = ∑ j ∈ Finset.range v.length, v.getD j 0 := by
  induction v with
  | nil => simp
  | cons a v ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.sum_cons, List.getD_cons_zero, List.getD_cons_succ, ih, add_comm]

/-- A window no longer than a period is the corresponding rotated prefix. -/
private theorem windowSum_eq_take {w : List ℕ} (hp : 0 < w.length) (i : ℕ) {k : ℕ}
    (hk : k ≤ w.length) : windowSum w i k = ((w.rotate i).take k).sum := by
  have hlen : ((w.rotate i).take k).length = k := by
    rw [List.length_take, List.length_rotate, min_eq_left hk]
  rw [sum_indexed_letters, hlen]
  unfold windowSum
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j < ((w.rotate i).take k).length := by rw [hlen]; exact Finset.mem_range.mp hj
  rw [List.getD_eq_getElem _ 0 hj', List.getElem_take]
  simp only [List.getElem_rotate, Nat.add_comm j i, List.getD_eq_getElem w 0 (Nat.mod_lt _ hp)]

/-- Every full-period window has the original letter sum. -/
private theorem windowSum_full {w : List ℕ} (hp : 0 < w.length) (i : ℕ) :
    windowSum w i w.length = w.sum := by
  rw [windowSum_eq_take hp i le_rfl, ← List.length_rotate w i, List.take_length]
  exact (List.rotate_perm w i).sum_eq

/-- Each letter contributes once at each offset when all starting cuts are summed. -/
private theorem sum_window_starts {w : List ℕ} (hp : 0 < w.length) (k : ℕ) :
    (∑ i ∈ Finset.range w.length, windowSum w i k) = k * w.sum := by
  unfold windowSum
  rw [Finset.sum_comm]
  calc
    _ = ∑ _j ∈ Finset.range k, w.sum := by
      apply Finset.sum_congr rfl
      intro j _
      simpa only [windowSum, Nat.add_comm j] using windowSum_full hp j
    _ = _ := by simp

/-- At a maximum of the centered prefix walk every following prefix lies below the mean. -/
private theorem exists_start_le_mean {w : List ℕ} (hp : 0 < w.length) :
    ∃ i < w.length, ∀ k ≤ w.length, windowSum w i k * w.length ≤ k * w.sum := by
  let center (i : ℕ) : ℤ := (w.length : ℤ) * (windowSum w 0 i : ℤ) - (i : ℤ) * w.sum
  have hsplit (i k : ℕ) : windowSum w 0 (i + k) = windowSum w 0 i + windowSum w i k := by
    simp only [windowSum, Nat.zero_add, Finset.sum_range_add]
  have hcenter (i k : ℕ) : center (i + k) =
      center i + (w.length : ℤ) * (windowSum w i k : ℤ) - (k : ℤ) * w.sum := by
    dsimp only [center]
    rw [hsplit]
    push_cast
    ring
  have hperiod (i : ℕ) : center (i + w.length) = center i := by
    rw [hcenter, windowSum_full hp]
    ring
  have hne : (Finset.range w.length).Nonempty := ⟨0, Finset.mem_range.mpr hp⟩
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image (Finset.range w.length) center hne
  have hil := Finset.mem_range.mp hi
  refine ⟨i, hil, ?_⟩
  intro k hk
  have hend : center (i + k) ≤ center i := by
    by_cases hlt : i + k < w.length
    · exact hmax _ (Finset.mem_range.mpr hlt)
    · rw [show i + k = (i + k - w.length) + w.length by omega, hperiod]
      exact hmax _ (Finset.mem_range.mpr (by omega))
  have hbound : (windowSum w i k : ℤ) * (w.length : ℤ) ≤ (k : ℤ) * w.sum := by
    linarith only [hcenter i k, hend]
  exact_mod_cast hbound

/-- A word whose prefixes are the lower mechanical quotients has no edited letters. -/
private theorem edits_eq_zero_of_prefix (v : List ℕ)
    (hprefix : ∀ k ≤ v.length, (v.take k).sum = k * v.sum / v.length) : edits v = 0 := by
  unfold edits
  rw [Finset.card_filter]
  apply Finset.sum_eq_zero
  intro j hj
  have hj' := Finset.mem_range.mp hj
  have hstep := List.sum_take_succ v j hj'
  rw [hprefix (j + 1) (Nat.succ_le_of_lt hj'), hprefix j hj'.le] at hstep
  apply if_neg
  apply not_not_intro
  rw [List.getD_eq_getElem v 0 hj']
  omega

/-- If every rotation has many mechanical edits, some two equal-length factors differ by at least two. -/
theorem unbalanced_of_edits (w : List ℕ) (hp : 0 < w.length)
    (hedits : ∀ d : ℕ, 36 * w.length < 25 * (edits (w.rotate d)) ^ 2) :
    ∃ i j n : ℕ, i < w.length ∧ j < w.length ∧ 0 < n ∧ n < w.length ∧
      ((w.rotate i).take n).sum + 2 ≤ ((w.rotate j).take n).sum := by
  by_contra hbalanced
  obtain ⟨i, hi, hlow⟩ := exists_start_le_mean hp
  have hprefix (k : ℕ) (hk : k ≤ w.length) : windowSum w i k = k * w.sum / w.length := by
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp [windowSum]
    rcases Nat.eq_or_lt_of_le hk with rfl | hklt
    · rw [windowSum_full hp, Nat.mul_div_cancel_left _ hp]
    have hle : windowSum w i k ≤ k * w.sum / w.length :=
      (Nat.le_div_iff_mul_le hp).mpr (hlow k hk)
    by_contra hne
    have hlt := lt_of_le_of_ne hle hne
    have hall (j : ℕ) (hj : j ∈ Finset.range w.length) : windowSum w j k ≤ k * w.sum / w.length := by
      by_contra! hbig
      have hgap : windowSum w i k + 2 ≤ windowSum w j k := by omega
      rw [windowSum_eq_take hp i hk, windowSum_eq_take hp j hk] at hgap
      exact hbalanced ⟨i, j, k, hi, Finset.mem_range.mp hj, hkpos, hklt, hgap⟩
    have hstrict := Finset.sum_lt_sum hall ⟨i, Finset.mem_range.mpr hi, hlt⟩
    rw [sum_window_starts hp, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hstrict
    change k * w.sum < w.length * (k * w.sum / w.length) at hstrict
    rw [mul_comm w.length] at hstrict
    exact (not_lt_of_ge (Nat.div_mul_le_self _ _)) hstrict
  have hz : edits (w.rotate i) = 0 := by
    apply edits_eq_zero_of_prefix
    intro k hk
    rw [List.length_rotate] at hk
    rw [List.length_rotate, (List.rotate_perm w i).sum_eq, ← windowSum_eq_take hp i hk]
    exact hprefix k hk
  have h := hedits i
  rw [hz] at h
  omega

/-- At a maximum of the centered walk, every prefix of the rotation is below its mean. -/
theorem centered_prefix {w : List ℕ} (hp : 0 < w.length) :
    ∃ a < w.length, ∀ k ≤ w.length,
      w.length * ((w.rotate a).take k).sum ≤ k * w.sum := by
  obtain ⟨a, ha, h⟩ := exists_start_le_mean hp
  refine ⟨a, ha, fun k hk => ?_⟩
  rw [Nat.mul_comm, ← windowSum_eq_take hp a hk]
  exact h k hk

end SyracuseFactors

/-!
# A common origin for all rotation comparisons

At a maximizing cut for the centered prefix sums the affine constant is
small. Each translated cut pays at most the positive mass of the shift.
The estimate works with the numerator and the reduced denominator added.
-/

set_option autoImplicit false

namespace SyracuseLag

open SyracuseCapacity (excess)

/-- Select the positive sign in the uniform two-logarithm separation bound. -/
private lemma signed_separation {p H : ℕ} (hp : 0 < p) (hg : 3^p < 2^H) :
    1 / ((2:ℝ)^100 * (p:ℝ)^75) < excess H p := by
  have hH : 0 < H := by
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn, pow_zero] at hg
    exact (not_lt_of_ge (show 1 ≤ (3:ℕ)^p from Nat.succ_le_of_lt (by positivity))) hg
  have hpos : 0 < excess H p := by
    have hpow : (3:ℝ)^p < 2^H := by exact_mod_cast hg
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    exact sub_pos.mpr hlog
  have h := CollatzPade.log_two_log_three_separation H p hH hp
  change 1 / ((2:ℝ)^100 * (p:ℝ)^75) < |excess H p| at h
  rwa [abs_of_pos hpos] at h

/-- Absorb the additive denominator using the strict estimate on the multiplier. -/
private lemma lifted_bound {g K X p H T M E : ℕ} (hg : 0 < g)
    (hD : g * K = 2^H - 3^p) (hX : 3 * (g * X) ≤ p * 2^(H+E))
    (hT : 2^H ≤ T * (2^H - 3^p)) (hM : p * T < 2^M) :
    X + K ≤ 2 ^ (Nat.clog 2 K + M + E) := by
  have h : X ≤ K * (p*T) * 2^E := by
    apply Nat.le_of_mul_le_mul_left _ hg
    calc
      g * X ≤ p * 2^(H+E) :=
        (Nat.le_mul_of_pos_left _ (by decide : 0 < 3)).trans hX
      _ = p * (2^H * 2^E) := by rw [pow_add]
      _ ≤ p * (T * (2^H - 3^p) * 2^E) := Nat.mul_le_mul_left p (Nat.mul_le_mul_right _ hT)
      _ = g * (K * (p*T) * 2^E) := by rw [← hD]; ac_rfl
  have hk : K ≤ 2 ^ Nat.clog 2 K := Nat.le_pow_clog (by decide : 1 < 2) K
  calc
    X + K ≤ K * (p*T) * 2^E + K * 2^E :=
      Nat.add_le_add h (Nat.le_mul_of_pos_right _ (by positivity))
    _ = K * (p*T+1) * 2^E := by rw [Nat.mul_add, Nat.mul_one, Nat.add_mul]
    _ ≤ (2 ^ Nat.clog 2 K * 2^M) * 2^E := Nat.mul_le_mul_right _ (Nat.mul_le_mul hk hM)
    _ = 2^(Nat.clog 2 K + M + E) := by rw [pow_add, pow_add]

/-- At one cut all the shifted numerators obey their positive-mass bounds. -/
theorem exists_origin (w : List ℕ) (hp : 0 < w.length) (hg : 3^w.length < 2^w.sum)
    (g K : ℕ) (X : ℕ → ℕ) (hg₀ : 0 < g) (hD : g * K = 2^w.sum - 3^w.length)
    (hX : ∀ i, g * X i = syracuseAffineConstant (w.rotate i)) :
    ∃ a : ℕ, X a + K ≤ 2 ^ (Nat.clog 2 K + origin_bits w.length) ∧
      ∀ t : ℕ, X (a+t) + K ≤ 2 ^ (Nat.clog 2 K + origin_bits w.length + mass w t) := by
  obtain ⟨a, _, ha⟩ := SyracuseFactors.centered_prefix hp
  obtain ⟨T, hT, hM⟩ := power_cap w.sum w.length hp hg (signed_separation hp hg)
  have ht (t : ℕ) : X (a+t) + K ≤ 2 ^ (Nat.clog 2 K + origin_bits w.length + mass w t) := by
    apply lifted_bound hg₀ hD _ hT hM
    rw [hX]
    have hsum := (List.rotate_perm w (a+t)).sum_eq
    have hrot : 3^(w.rotate (a+t)).length < 2^(w.rotate (a+t)).sum := by
      rwa [List.length_rotate, hsum]
    have hcap := SyracuseFactors.affine_cap _ (mass w t) hrot (by
      intro k hk
      rw [List.length_rotate] at hk
      rw [List.length_rotate, hsum]
      have h := Nat.mul_le_mul_left w.length (shifted_prefix w a t k hk.le)
      rw [Nat.mul_add] at h
      exact h.trans (Nat.add_le_add_right (ha k hk.le) _))
    rwa [List.length_rotate, hsum] at hcap
  refine ⟨a, ?_, ht⟩
  simpa [mass] using ht 0

end SyracuseLag

/-!
# A short-height lap for a primitive word
-/

set_option autoImplicit false

namespace SyracuseRigidity

open SyracuseRotation SyracuseLag SyracuseCapacity

/-- Changing the reference cut injects its exceptional columns into the word's columns. -/
private theorem exception_count (w : List ℕ) (C : Cycle) (a t : ℕ)
    (hperiod : C.p = w.length) (hletter : ∀ i, C.e i = letter w (a+i)) :
    (C.exceptions t (Nat.gcd t C.p)).card ≤
      (((Finset.range w.length).filter fun i =>
        w.getD (i%w.length) 0 ≠ w.getD ((i+t)%w.length) 0).image
        (fun i => i % Nat.gcd t w.length)).card := by
  classical
  rw [hperiod]
  let g := Nat.gcd t w.length
  let S := ((Finset.range w.length).filter fun i =>
    w.getD (i%w.length) 0 ≠ w.getD ((i+t)%w.length) 0).image (fun i => i % g)
  change (C.exceptions t g).card ≤ S.card
  have hdiv : g ∣ w.length := Nat.gcd_dvd_right t w.length
  have hp : 0 < w.length := hperiod ▸ C.hp
  apply Finset.card_le_card_of_injOn (fun j => (a+j)%g)
  · intro j hj
    change j ∈ (C.changes t).image (fun i => i%g) at hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    let x := (a+i)%w.length
    have hxp : x < w.length := Nat.mod_lt _ hp
    change (a+i%g)%g ∈ S
    dsimp only [S]
    refine Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hxp, ?_⟩, ?_⟩
    · have hxt : (x+t)%w.length = (a+i+t)%w.length := by
        dsimp [x]
        rw [Nat.add_mod ((a+i)%w.length) t, Nat.mod_mod, ← Nat.add_mod]
      rw [Nat.mod_eq_of_lt hxp, hxt]
      change i ∈ (Finset.range C.p).filter (fun j => C.e j ≠ C.e (j+t)) at hi
      simpa only [hletter, letter, Nat.add_assoc] using (Finset.mem_filter.mp hi).2
    · have hmod : Nat.ModEq g (i%g) i := Nat.mod_mod _ _
      exact (Nat.mod_mod_of_dvd _ hdiv).trans (hmod.add_left a).symm
  · intro j hj k hk he
    change j ∈ (C.changes t).image (fun i => i%g) at hj
    change k ∈ (C.changes t).image (fun i => i%g) at hk
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hk
    have hm : Nat.ModEq g (a+i%g) (a+u%g) := he
    simpa only [Nat.ModEq, Nat.mod_mod] using Nat.ModEq.add_left_cancel' a hm

/-- Realize the primitive word as a lap with its reduced denominator at a low cut. -/
theorem word_lap (w : List ℕ) (hp : 0 < w.length) (hpos : ∀ e ∈ w, 0 < e)
    (hprim : ∀ t : ℕ, 0 < t → t < w.length → w.rotate t ≠ w)
    (hg : 3^w.length < 2^w.sum) :
    let D := 2^w.sum - 3^w.length
    let K := D / Nat.gcd D (syracuseAffineConstant w)
    ∃ C : Cycle, C.p = w.length ∧ C.K = K ∧ C.B = Nat.clog 2 K + origin_bits w.length ∧
      (∀ t, C.d t = distance w t) ∧
      ∀ t, (C.exceptions t (Nat.gcd t C.p)).card ≤
        (((Finset.range w.length).filter fun i =>
          w.getD (i%w.length) 0 ≠ w.getD ((i+t)%w.length) 0).image
          (fun i => i % Nat.gcd t w.length)).card := by
  classical
  intro D K
  let g := Nat.gcd D (syracuseAffineConstant w)
  let B := Nat.clog 2 K + origin_bits w.length
  obtain ⟨X, hg₀, hK, hgK, hx, hxper, hodd, hrow, hneq⟩ := scaled_orbit w hpos hprim hg
  obtain ⟨a, ha, _⟩ := exists_origin w hp hg g K X hg₀ hgK hx
  let C : Cycle := {
    p := w.length
    K := K
    B := B
    e := fun i => letter w (a+i)
    X := fun i => X (a+i)
    hp := hp
    hK := hK
    he := fun i => by
      rw [letter, List.getD_eq_getElem _ 0 (Nat.mod_lt _ hp)]
      exact hpos _ (List.getElem_mem _)
    hx := fun i => by have h := hodd (a+i); omega
    hodd := fun i => hodd (a+i)
    ep := fun i => by simp only [letter, ← Nat.add_assoc, Nat.add_mod_right]
    xp := fun i => by rw [← Nat.add_assoc, hxper]
    hlow := by simpa only [Nat.add_zero] using ha
    row := fun i => by rw [← Nat.add_assoc, hrow]
    hneq := fun i t ht hl => by rw [← Nat.add_assoc]; exact hneq _ t ht hl
  }
  have hcount (t : ℕ) : C.d t = distance w t := by
    rw [← distance_translate w t a]
    simp only [Cycle.d, Cycle.changes, C, differs, decide_eq_true_eq, Nat.add_assoc]
  exact ⟨C, rfl, rfl, rfl, hcount, fun t => exception_count w C a t rfl (fun _ => rfl)⟩

end SyracuseRigidity

/-!
# Every proper rotation changes an unbounded number of letters

The constants depend only on the prescribed Hamming bound. The
denominator is computed from the same word that supplies the letters.
-/

set_option autoImplicit false

namespace SyracuseQuotient

open SyracuseRotation SyracuseLag

/-- A positive numerator and denominator require at least one bit at the origin. -/
private theorem origin_positive (C : Cycle) : 0 < C.B := by
  by_contra! h
  have hlow := C.hlow
  rw [Nat.eq_zero_of_le_zero h, pow_zero] at hlow
  have := C.hx 0
  have := C.hK
  omega

/-- Integral words have reduced denominator one. -/
private theorem reduced_one (D X : ℕ) (hD : 0 < D) (hd : D ∣ X) :
    D / Nat.gcd D X = 1 := by
  have he : Nat.gcd D X = D :=
    Nat.dvd_antisymm (Nat.gcd_dvd_left _ _) (Nat.dvd_gcd (dvd_refl _) hd)
  rw [he, Nat.div_self hD]

/-- A fixed upper bound on changes forces an exponential reduced denominator. -/
theorem distance_of_subspace (hs : SyracuseSparse.subspace) :
    ∀ A : ℕ, ∃ m p₀ : ℕ, 0 < m ∧ 0 < p₀ ∧
      ∀ w : List ℕ,
        (∀ a ∈ w, 0 < a) →
        (∀ t : ℕ, 0 < t → t < w.length → w.rotate t ≠ w) →
        3 ^ w.length < 2 ^ w.sum →
        p₀ ≤ w.length →
        let p := w.length
        let D := 2 ^ w.sum - 3 ^ p
        let K := D / Nat.gcd D (syracuseAffineConstant w)
        (K^m ≤ 2^p ∨ D ∣ syracuseAffineConstant w) →
          ∀ t : ℕ, 0 < t → t < p →
            A < ((Finset.range p).filter fun i =>
              w.getD (i % p) 0 ≠ w.getD ((i+t) % p) 0).card := by
  intro A
  obtain ⟨R, hR, hc⟩ := tracks_charge (SyracuseAmp.integer_of_subspace hs) (A+1)
  obtain ⟨m,p₀,hm,h₀,hu⟩ := charge_power R hR
  refine ⟨m,max p₀ (A+1),hm,h₀.trans_le (le_max_left _ _),?_⟩
  intro w hpos hprim hg hl p D K hsmall t ht hlt
  have hlong : p₀ ≤ p := le_trans (le_max_left _ _) hl
  obtain ⟨C, hper, hK, hB, hdist, _⟩ :=
    SyracuseRigidity.word_lap w (h₀.trans_le hlong) hpos hprim hg
  have hcn : 0 < K := by rw [← show C.K = K from hK]; exact C.hK
  have hk : K^m ≤ 2^p := by
    rcases hsmall with h|h
    · exact h
    · have hone : K = 1 := reduced_one _ _ (Nat.sub_pos_of_lt hg) h
      rw [hone, one_pow]
      exact Nat.one_le_pow _ _ (by decide)
  have hcount : C.d t = ((Finset.range p).filter fun i =>
      w.getD (i % p) 0 ≠ w.getD ((i+t) % p) 0).card := by
    rw [hdist]
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro i _
    exact ⟨of_decide_eq_true, decide_eq_true⟩
  rw [← hcount]
  by_contra! hd
  have hp : A+1 ≤ C.p := hper.symm ▸ (le_trans (le_max_right _ _) hl)
  obtain ⟨T⟩ := tracks_exists C t A ht (hper.symm ▸ hlt) hd hp
  have h := hc C.p C.B (origin_positive C) T
  rw [hper, hB] at h
  exact hk.not_gt (hu p K hlong hcn h)

end SyracuseQuotient

theorem solution :
    ∀ A : ℕ, ∃ m p₀ : ℕ, 0 < m ∧ 0 < p₀ ∧
      ∀ w : List ℕ,
        (∀ a ∈ w, 0 < a) →
        (∀ t : ℕ, 0 < t → t < w.length → w.rotate t ≠ w) →
        3 ^ w.length < 2 ^ w.sum →
        p₀ ≤ w.length →
        let p := w.length
        let D := 2 ^ w.sum - 3 ^ p
        let K := D / Nat.gcd D (syracuseAffineConstant w)
        (K^m ≤ 2^p ∨ D ∣ syracuseAffineConstant w) →
          ∀ t : ℕ, 0 < t → t < p →
            A < ((Finset.range p).filter fun i =>
              w.getD (i % p) 0 ≠ w.getD ((i+t) % p) 0).card :=
  SyracuseQuotient.distance_of_subspace SubspaceTheorem.p_adic_subspace_theorem
