-- Prove2me | solution 1 for Gaps246.weighted_prime_window
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T06:56:27.033601+00:00
-- url     : https://prove2.me/submissions/ff57b968-6070-4752-a816-3655b5cb7551

import Definitions.hex_82.hex_8e.Def_PG246_PrimePairs
import Definitions.hex_26.hex_02.Def_PG246_EnlargedWeights
import Definitions.hex_06.hex_0b.Def_BoundedPrimeGap_definitions_v2
import Definitions.hex_65.hex_9e.Def_PG246_SieveSums
import Definitions.hex_07.hex_95.Def_PG246_Distribution
import Definitions.hex_b6.hex_b1.Def_PG246_Simplex
import Mathlib
/- Copyright (c) 2026 Axiom Math. Released under Apache 2.0.
Adapted from PrimeGapsLib Sieve/S2m/Error, Sieve/BombieriVinogradov,
NumberTheory/PrimeCountingInterval, Arithmetic/PrimeIndicator,
ArithmeticFunction/Basic, ArithmeticFunction/Tau, Discrete/FinMulAntidiag
and Arithmetic/Totient/Basic. Replaced the fourth moment argument
by a direct convolution bound and a harmonic product estimate. -/
set_option maxHeartbeats 3200000
set_option maxRecDepth 4000
section
open Finset Nat

-- move
@[simp] theorem Fin.insertNthEquiv_apply'
    {n : ℕ} {α : Fin (n + 1) → Type*} {p : Fin (n + 1)}
    {q : α p × ((i : _) → α (p.succAbove i))} : p.insertNthEquiv α q = p.insertNth q.1 q.2 := rfl

namespace Nat

@[simp] theorem finMulAntidiag_zero_fst {n : ℕ} :
    (0).finMulAntidiag n = if n = 1 then {![]} else ∅ := by
  obtain rfl | hn := eq_or_ne n 1 <;>
  simp [Finset.ext_iff, *, eq_comm, Unique.eq_default ![]]

@[simp] theorem finMulAntidiag_one_fst {n : ℕ} :
    (1).finMulAntidiag n = if n = 0 then ∅ else {![n]} := by
  obtain rfl | hn := eq_or_ne n 0 <;>
  simp [Finset.ext_iff, *, eq_comm, funext_iff]

theorem image_finMulAntidiag_apply {r n : ℕ} {i : Fin r} (hr : r ≠ 1) :
    (r.finMulAntidiag n).image (· i) = n.divisors := ext fun d ↦ by
  simp_rw [mem_image, mem_finMulAntidiag, mem_divisors]
  have _ : Nontrivial (Fin r) := Fin.nontrivial_iff_two_le.mpr <| by grind [i.pos]
  obtain ⟨j, hj⟩ := exists_ne i
  refine ⟨?_, fun ⟨hdn, hn⟩ ↦ ?_⟩
  · rintro ⟨d, ⟨rfl, hn⟩, rfl⟩
    simp [dvd_prod_of_mem, hn]
  · refine ⟨Function.update (Function.update 1 j (n / d)) i d, ⟨?_, hn⟩, by simp⟩
    rw [prod_update_of_mem (by simp), prod_update_of_mem (by grind)]
    simp [Nat.mul_div_cancel' hdn]

theorem finMulAntidiag_filter_apply_eq {r n a : ℕ} {i : Fin (r + 1)} :
    {d ∈ (r + 1).finMulAntidiag n | d i = a} =
    if a ∣ n then (r.finMulAntidiag (n / a)).map
      ⟨i.insertNth a, Fin.insertNth_right_injective _⟩ else ∅ := ext fun d ↦ by
  obtain ⟨⟨b, d⟩, rfl⟩ := (Fin.insertNthEquiv (fun _ ↦ ℕ) i).surjective d
  simp_rw [mem_filter, mem_ite, mem_map, Function.Embedding.coeFn_mk,
    mem_finMulAntidiag, notMem_empty, imp_false, not_not,
    show ∀ p q, (p → q) ∧ p ↔ p ∧ q by grind, Fin.insertNthEquiv_apply',
    Fin.insertNth_apply_same, Fin.prod_insertNth, Fin.insertNth_inj]
  constructor
  · rintro ⟨⟨rfl, hn⟩, rfl⟩
    grind [dvd_mul_right, mul_ne_zero_iff, Nat.mul_div_cancel_left]
  · rintro ⟨han, e, ⟨he, hna⟩, rfl, rfl⟩
    rw [he, Nat.mul_div_cancel' han]
    grind [Nat.div_ne_zero_iff.mp hna]

lemma le_totient_mul_card_divisors (n : ℕ) : n ≤ Nat.totient n * #n.divisors := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  conv_lhs => rw [← Nat.sum_totient n]
  calc (n.divisors.sum Nat.totient) ≤ ∑ d ∈ n.divisors, Nat.totient n :=
        Finset.sum_le_sum fun d hd ↦ Nat.le_of_dvd
          (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn))
          (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))
    _ = Nat.totient n * #n.divisors := by rw [Finset.sum_const, smul_eq_mul, mul_comm]


end Nat
open ArithmeticFunction zeta
local notation:max "τ " r:max => (ζ ^ r : ArithmeticFunction ℕ)
namespace ArithmeticFunction
lemma tau_apply_eq_card_finMulAntidiag {r n : ℕ} : (τ r) n = #(r.finMulAntidiag n) := by
  induction r generalizing n with
  | zero => simp [apply_ite, one_apply]
  | succ r ih =>
    obtain rfl | hn := eq_or_ne n 0
    · simp
    obtain rfl | hr := eq_or_ne r 0
    · simp [apply_ite]
    rw [pow_succ, mul_apply, card_eq_sum_card_image (· <| .last r),
      image_finMulAntidiag_apply (by grind), sum_divisorsAntidiagonal' (τ r · * ζ ·)]
    refine sum_congr rfl fun a ha ↦ ?_
    rw [mem_divisors] at ha
    simp_rw [finMulAntidiag_filter_apply_eq, if_pos ha.1, card_map, ih,
      zeta_apply_ne (ne_zero_of_dvd_ne_zero hn ha.1), mul_one]
theorem mul_apply_prime_pow {R : Type*} [Semiring R]
    {f g : ArithmeticFunction R} {p n : ℕ} (hp : p.Prime) :
    (f * g) (p ^ n) = ∑ k ∈ antidiagonal n, f (p ^ k.1) * g (p ^ k.2) := by
  rw [mul_apply, sum_divisorsAntidiagonal (f · * g ·), divisors_prime_pow hp, sum_map,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  congr! 3 with i hi
  refine Nat.div_eq_of_eq_mul_left (pow_pos hp.pos _) ?_
  simp [← pow_add, mem_range_succ_iff.mp hi]

end ArithmeticFunction
end
section
open Finset

namespace Nat

/-- Number of primes in the interval `(x, y]`. -/

def primeCountingIoc (x y : ℕ) : ℕ := #{n ∈ Ioc x y | n.Prime}

/-- The primes at most `y` that are not at most `x` are exactly the primes in `(x, y]`. -/
theorem primesLE_sdiff_eq_filter_Ioc (x y : ℕ) :
    y.primesLE \ x.primesLE = {n ∈ Ioc x y | n.Prime} := by
  ext p
  by_cases hp : p.Prime <;>
    simp only [mem_sdiff, mem_primesLE, mem_filter, mem_Ioc, hp, and_true, and_false,
      not_false_eq_true]
  omega

/-- Counting the primes in `(x, y]` and then those at most `x` counts the primes at most `y`. -/
theorem primeCountingIoc_add_primeCounting {x y : ℕ} (h : x ≤ y) :
    primeCountingIoc x y + x.primeCounting = y.primeCounting := by
  simpa only [primeCountingIoc, ← primesLE_sdiff_eq_filter_Ioc, primesLE_card_eq_primeCounting]
    using card_sdiff_add_card_eq_card (primesLE_mono h)

/-- The number of primes in `(x, y]` is the difference of the prime counting function at the
endpoints. -/
theorem primeCountingIoc_eq_sub (x y : ℕ) :
    primeCountingIoc x y = y.primeCounting - x.primeCounting := by
  rcases le_or_gt x y with h | h
  · have := primeCountingIoc_add_primeCounting h
    omega
  · simp [primeCountingIoc, Ioc_eq_empty_of_le h.le,
      Nat.sub_eq_zero_of_le (monotone_primeCounting h.le)]

/-- `primeCountingIoc_eq_sub` in a ring, where the subtraction is not truncated. -/
theorem cast_primeCountingIoc {R : Type*} [AddGroupWithOne R] {x y : ℕ} (h : x ≤ y) :
    (primeCountingIoc x y : R) = y.primeCounting - x.primeCounting := by
  rw [eq_sub_iff_add_eq, ← Nat.cast_add, primeCountingIoc_add_primeCounting h]

end Nat

/-- Number of primes in the interval `(x, y]` that are congruent to `a` modulo `q`. -/
def ZMod.primeCountingIoc (x y : ℕ) {q : ℕ} (a : ZMod q) : ℕ :=
  #{n ∈ Ioc x y | (n : ℕ).Prime ∧ n = a}

@[inherit_doc] scoped[PrimeGaps] notation "π(" x:max ", " y:max ")" => Nat.primeCountingIoc x y
@[inherit_doc] scoped[PrimeGaps] notation "π(" x:max ", " y:max "; " q:max ", " a:max ")" =>
  ZMod.primeCountingIoc x y (q := q) a

open PrimeGaps

namespace Nat

/-- Error term for the prime number theorem in an interval. -/

noncomputable def primeCountingIocError (x y q : ℕ) : ℝ :=
  1 + ⨆ a : (ZMod q)ˣ, |(π(x, y; q, a) - π(x, y) / q.totient : ℝ)|

end Nat

@[inherit_doc] scoped[PrimeGaps] notation "E(" x:max ", " y:max "; " q:max ")" =>
  Nat.primeCountingIocError x y q

namespace Nat

/-- The supremum inside `primeCountingIocError` is a supremum of nonnegative reals,
over the finite index `(ZMod q)ˣ`, hence bounded above. -/
theorem primeCountingIocError_bddAbove (x y q : ℕ) [NeZero q] :
    BddAbove (Set.range fun a : (ZMod q)ˣ ↦ |(π(x, y; q, a) - π(x, y) / q.totient : ℝ)|) :=
  Set.Finite.bddAbove (Set.finite_range _)

theorem one_le_primeCountingIocError (x y q : ℕ) : 1 ≤ primeCountingIocError x y q :=
  le_add_of_nonneg_right <| Real.iSup_nonneg fun _ ↦ abs_nonneg _

theorem primeCountingIocError_nonneg (x y q : ℕ) : 0 ≤ primeCountingIocError x y q :=
  zero_le_one.trans (one_le_primeCountingIocError x y q)

/-- The comparison-with-main-term bound: for every unit residue `a`, the discrepancy
`|π(x, y; q, a) - π(x, y) / φ(q)|` is at most `primeCountingIocError x y q - 1`. -/
theorem abs_sub_div_le_primeCountingIocError_sub_one (x y q : ℕ) [NeZero q] (a : (ZMod q)ˣ) :
    |(π(x, y; q, a) - π(x, y) / q.totient : ℝ)| ≤ primeCountingIocError x y q - 1 := by
  simpa [primeCountingIocError] using le_ciSup (primeCountingIocError_bddAbove x y q) a

end Nat

namespace PrimeGaps
noncomputable def primeIndicator : ℕ → ℝ :=
  {p : ℕ | p.Prime}.indicator (1 : ℕ → ℝ)

/-- `primeIndicator n = 1` when `n` is prime, and `0` otherwise. -/
lemma primeIndicator_apply (n : ℕ) : primeIndicator n = if n.Prime then 1 else 0 := by
  simp [primeIndicator, Set.indicator_apply]

end PrimeGaps

namespace PrimeGaps
/-- The promoted interval error at lower endpoint `0`, adapted to the cumulative real cutoff and
with its built-in additive `1` removed. -/
noncomputable def bvError (X : ℝ) (q : ℕ) : ℝ := Nat.primeCountingIocError 0 ⌊X⌋₊ q - 1

/-- The prime count through `n` in residue class `a`, as a finite cardinality. -/
private theorem primeCountingZMod_eq_card (n q : ℕ) (a : ZMod q) :
    Real.primeCountingZMod (n : ℝ) q a =
      #((Finset.range (n + 1)).filter (fun m : ℕ ↦ m.Prime ∧ (↑m : ZMod q) = a)) := by
  simpa using Real.primeCountingZMod_eq_card_finset_range (n : ℝ) q a

/-- Counting primes in `(0,n]` is the cumulative prime count through `n`. -/
private theorem primeCountingIoc_zero (n : ℕ) : Nat.primeCountingIoc 0 n = Nat.primeCounting n := by
  simp [Nat.primeCountingIoc_eq_sub]

/-- Counting primes in a residue class in `(0,n]` is the cumulative class count through `n`. -/
private theorem primeCountingIocZMod_zero (n q : ℕ) (a : ZMod q) :
    ZMod.primeCountingIoc 0 n a = Real.primeCountingZMod (n : ℝ) q a := by
  rw [primeCountingZMod_eq_card]
  unfold ZMod.primeCountingIoc
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_range]
  exact ⟨fun ⟨⟨_, hple⟩, hp, ha⟩ ↦ ⟨by omega, hp, ha⟩,
    fun ⟨hplt, hp, ha⟩ ↦ ⟨⟨hp.pos, by omega⟩, hp, ha⟩⟩

/-- The interval adapter `bvError` is exactly the cumulative supremum used by the level-of-
distribution hypothesis. -/
theorem bvError_eq_cumulative (X : ℝ) (q : ℕ) : bvError X q = ⨆ a : (ZMod q)ˣ,
    |(Real.primeCountingZMod X q (a : ZMod q) : ℝ) -
        (pi X : ℝ) / (Nat.totient q : ℝ)| := by
  simp only [bvError, Nat.primeCountingIocError, primeCountingIoc_zero, primeCountingIocZMod_zero]
  rw [_root_.pi]
  simp only [Real.primeCountingZMod_eq_card_finset_range, Nat.floor_natCast]
  ring

/-- `bvError` is a supremum of absolute values, hence nonnegative. -/
theorem bvError_nonneg (X : ℝ) (q : ℕ) : (0 : ℝ) ≤ bvError X q := by
  rw [bvError_eq_cumulative]
  exact le_ciSup_of_le (Set.Finite.bddAbove (Set.finite_range _)) 1 (abs_nonneg _)
/-- Each individual cumulative discrepancy is bounded by `bvError`. -/
theorem bvError_term_le (X : ℝ) (q : ℕ) (u : (ZMod q)ˣ) :
    |(Real.primeCountingZMod X q (u : ZMod q) : ℝ) -
        (pi X : ℝ) / (Nat.totient q : ℝ)| ≤ bvError X q := by
  rw [bvError_eq_cumulative]
  exact le_ciSup (Set.Finite.bddAbove (Set.finite_range (fun a : (ZMod q)ˣ ↦
    |(Real.primeCountingZMod X q (a : ZMod q) : ℝ) - (pi X : ℝ) / (Nat.totient q : ℝ)|))) u

end PrimeGaps
end
open scoped ArithmeticFunction.zeta
local notation:max "τ " r:max => (ζ ^ r : ArithmeticFunction ℕ)
section
open Real
open PrimeGaps

open scoped ArithmeticFunction.zeta
open scoped Finset
open scoped Topology

namespace MaynardS2Error

open ArithmeticFunction zeta

theorem zeta_pow_eq_tuple_card (r n : ℕ) (hn : 0 < n) : τ r n =
      #((Fintype.piFinset (fun _ : Fin r ↦ Finset.range (n + 1))).filter
        (fun a : Fin r → ℕ ↦ (∀ i, 1 ≤ a i) ∧ (∏ i, a i) = n)) := by
  have hn0 : n ≠ 0 := hn.ne'
  have hbridge : τ r n = {d : Fin r → ℕ | ∏ i, d i = n}.ncard := by
    rw [ArithmeticFunction.tau_apply_eq_card_finMulAntidiag, ← Set.ncard_coe_finset]
    congr 1
    ext d
    simp [Nat.mem_finMulAntidiag, hn0]
  rw [hbridge, ← Set.ncard_coe_finset]
  congr 1
  ext d
  simp only [Finset.coe_filter, Fintype.mem_piFinset, Finset.mem_range, Set.mem_ofPred_eq]
  refine ⟨fun hprod ↦ ⟨fun i ↦ ?_, fun i ↦ ?_, hprod⟩, fun h ↦ h.2.2⟩
  · have := Nat.le_of_dvd hn (hprod ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
    omega
  · exact Nat.pos_of_ne_zero fun hdi ↦ hn0 (hprod ▸ Finset.prod_eq_zero (Finset.mem_univ i) hdi)

/-- `τ r (p ^ a) ≤ (a + 1) ^ r` at a prime power. -/
theorem zeta_pow_ppow_le (r : ℕ) : ∀ (p a : ℕ), p.Prime → τ r (p ^ a) ≤ (a + 1) ^ r := by
  induction r with
  | zero =>
    intro p a hp
    simp only [pow_zero]
    rcases eq_or_ne (p ^ a) 1 with h | h
    · simp [h]
    · rw [ArithmeticFunction.one_apply, if_neg h]; norm_num
  | succ r ih =>
    intro p a hp
    have hpow : (ζ ^ (r + 1)) = τ r * ζ := by ring
    rw [hpow, ArithmeticFunction.mul_zeta_apply, Nat.sum_divisors_prime_pow hp]
    calc ∑ x ∈ Finset.range (a + 1), τ r (p ^ x) ≤ ∑ _ ∈ Finset.range (a + 1), (a + 1) ^ r :=
          Finset.sum_le_sum fun x hx ↦ (ih p x hp).trans
            (Nat.pow_le_pow_left (Finset.mem_range.mp hx) r)
      _ = (a + 1) ^ (r + 1) := by rw [Finset.sum_const, Finset.card_range]; ring

/-- `(a + 1) ^ r ≤ (2 ^ r) ^ a`. -/
theorem ppow_bound (r a : ℕ) : (a + 1) ^ r ≤ (2 ^ r) ^ a := by
  rw [← pow_mul, mul_comm, pow_mul]
  exact Nat.pow_le_pow_left Nat.lt_two_pow_self r

/-- `τ r (p ^ a) ≤ (2 ^ r) ^ a` at a prime power, the geometric form of `zeta_pow_ppow_le`. -/
theorem zeta_pow_ppow_le' (r p a : ℕ) (hp : p.Prime) : τ r (p ^ a) ≤ (2 ^ r) ^ a :=
  (zeta_pow_ppow_le r p a hp).trans (ppow_bound r a)
/-- The promoted interval error, adapted to a real window by taking its natural floors. -/
noncomputable def windowError (N : ℝ) (q : ℕ) : ℝ := Nat.primeCountingIocError ⌊N⌋₊ ⌊2 * N⌋₊ q

/-- `Real.primeCountingZMod x q a` as the number of primes `p ≤ x` with `p % q = a % q`. -/
lemma primesInAP_eq_filter (x : ℝ) (q a : ℕ) : Real.primeCountingZMod x q (a : ZMod q) =
      #{p ∈ (Finset.range (⌊x⌋₊ + 1)) | p.Prime ∧ p % q = a % q} := by
  classical
  rw [Real.primeCountingZMod_eq_card_finset_range]
  congr 1
  refine Finset.filter_congr fun p _ ↦ ?_
  rw [ZMod.natCast_eq_natCast_iff]
  rfl
lemma windowError_nonneg (N : ℝ) (q : ℕ) : 0 ≤ windowError N q :=
  Nat.primeCountingIocError_nonneg _ _ q

end MaynardS2Error
end
section
open scoped Finset

namespace MaynardS2Error

open ArithmeticFunction zeta

/-- The window discrepancy `E*(q) = windowError N q - 1`, i.e. the `sSup` part of the window error
(without the leading `+1` ). -/
noncomputable def windowDisc (N : ℝ) (q : ℕ) : ℝ := windowError N q - 1

/-- `0 ≤ windowDisc N q`. -/
lemma windowDisc_nonneg (N : ℝ) (q : ℕ) : 0 ≤ windowDisc N q :=
  sub_nonneg.mpr (Nat.one_le_primeCountingIocError ⌊N⌋₊ ⌊2 * N⌋₊ q)

/-- For `s > 1` there is `M > 0` with `n ^ r ≤ M * s ^ n` for all `n`. -/
lemma poly_le_geom (r : ℕ) (s : ℝ) (hs : 1 < s) :
    ∃ M : ℝ, 0 < M ∧ ∀ n : ℕ, (n : ℝ) ^ r ≤ M * s ^ n := by
  obtain ⟨M, hM⟩ :=
    (isLittleO_pow_const_const_pow_of_one_lt r hs).tendsto_div_nhds_zero.bddAbove_range
  refine ⟨max M 1, one_pos.trans_le (le_max_right _ _), fun n ↦ ?_⟩
  rw [← div_le_iff₀ (pow_pos (one_pos.trans hs) n)]
  exact (hM (Set.mem_range_self n)).trans (le_max_left _ _)

/-- For `ε > 0` there is `M ≥ 1` with `(a + 1) ^ r ≤ M * 2 ^ (a * ε)` for all `a`. -/
lemma poly_le_geom_eps (r : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ a : ℕ, ((a : ℝ) + 1) ^ r ≤ M * (2 : ℝ) ^ ((a : ℝ) * ε) := by
  have hs : (1 : ℝ) < (2 : ℝ) ^ ε :=
    (Real.one_lt_rpow_iff_of_pos (by norm_num)).mpr (Or.inl ⟨by norm_num, hε⟩)
  obtain ⟨M, -, hM⟩ := poly_le_geom r ((2 : ℝ) ^ ε) hs
  refine ⟨max (M * (2 : ℝ) ^ ε) 1, le_max_right _ _, fun a ↦ ?_⟩
  have h1 := hM (a + 1)
  push_cast at h1
  rw [pow_succ, ← Real.rpow_natCast ((2 : ℝ) ^ ε) a, ← Real.rpow_mul (by norm_num), mul_comm ε,
    mul_comm ((2 : ℝ) ^ ((a : ℝ) * ε)), ← mul_assoc] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

/-- For `ε > 0` there is a threshold `T` beyond which `2 ^ r ≤ p ^ ε`. -/
lemma zeta_threshold (r : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ T : ℕ, ∀ p : ℕ, T ≤ p → (2 : ℝ) ^ r ≤ (p : ℝ) ^ ε := by
  obtain ⟨B, hB⟩ := Filter.tendsto_atTop_atTop.mp (tendsto_rpow_atTop hε) ((2 : ℝ) ^ r)
  exact ⟨⌈B⌉₊, fun p hp ↦ hB p ((Nat.le_ceil B).trans (by exact_mod_cast hp))⟩

/-- Anything bounded by both `(a + 1) ^ r` and `(2 ^ r) ^ a` satisfies
`v ≤ (if p < T then M else 1) * (p ^ a) ^ ε`: the small primes use the polynomial bound, the large
ones the geometric bound. -/
lemma per_prime_bound (r : ℕ) (ε : ℝ) (hε : 0 < ε)
    (M : ℝ) (hM1 : 1 ≤ M) (hMbd : ∀ a : ℕ, ((a : ℝ) + 1) ^ r ≤ M * (2 : ℝ) ^ ((a : ℝ) * ε))
    (T : ℕ) (hT : ∀ p : ℕ, T ≤ p → (2 : ℝ) ^ r ≤ (p : ℝ) ^ ε)
    (p a : ℕ) (hp : p.Prime)
    (v : ℝ)
    (hv1 : v ≤ ((a : ℝ) + 1) ^ r) (hv2 : v ≤ ((2 : ℝ) ^ r) ^ a) :
    v ≤ (if p < T then M else 1) * ((p : ℝ) ^ a) ^ ε := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  by_cases hlt : p < T
  · rw [if_pos hlt]
    refine (hv1.trans (hMbd a)).trans ?_
    rw [Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (pow_le_pow_left₀ (by norm_num) hp2 a) hε.le)
      (zero_le_one.trans hM1)
  · have hpid : ((p : ℝ) ^ ε) ^ a = ((p : ℝ) ^ a) ^ ε := by
      rw [← Real.rpow_mul_natCast (by positivity : (0 : ℝ) ≤ (p : ℝ)), mul_comm,
        Real.rpow_natCast_mul (by positivity : (0 : ℝ) ≤ (p : ℝ))]
    rw [if_neg hlt, one_mul, ← hpid]
    exact hv2.trans (pow_le_pow_left₀ (by positivity) (hT p (not_lt.mp hlt)) a)

/-- For every `ε > 0` there is `C > 0` with `τ r m ≤ C * m ^ ε` for all `m ≥ 1`. -/
lemma tau_le_rpow (r : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m → (τ r m : ℝ) ≤ C * (m : ℝ) ^ ε := by
  obtain ⟨M, hM1, hMbd⟩ := poly_le_geom_eps r ε hε
  obtain ⟨T, hT⟩ := zeta_threshold r ε hε
  set N := #((Finset.range T).filter Nat.Prime) with hNdef
  refine ⟨M ^ N, by positivity, fun m hm ↦ ?_⟩
  have hm0 : m ≠ 0 := by omega
  set S := m.factorization.support with hSdef
  have hp : ∀ p ∈ S, p.Prime := fun p hpS ↦
    Nat.prime_of_mem_primeFactors (by rwa [hSdef, Nat.support_factorization] at hpS)
  have hprodm : (∏ p ∈ S, ((p : ℝ) ^ m.factorization p) ^ ε) = (m : ℝ) ^ ε := by
    rw [Real.finsetProd_rpow S _ (fun i _ ↦ by positivity) ε]
    congr 1
    exact_mod_cast Nat.prod_factorization_pow_eq_self hm0
  have hconst : (∏ p ∈ S, (if p < T then M else 1)) ≤ M ^ N := by
    simp only [Finset.prod_ite, Finset.prod_const, one_pow, mul_one]
    refine pow_le_pow_right₀ hM1 ((Finset.card_le_card fun p hq ↦ ?_).trans hNdef.ge)
    rw [Finset.mem_filter] at hq ⊢
    exact ⟨Finset.mem_range.mpr hq.2, hp p hq.1⟩
  rw [ArithmeticFunction.IsMultiplicative.multiplicative_factorization τ r
    (ArithmeticFunction.isMultiplicative_zeta.pow (k := r)) hm0, Nat.cast_finsuppProd]
  calc (∏ p ∈ S, (τ r (p ^ m.factorization p) : ℝ))
      ≤ ∏ p ∈ S, (if p < T then M else 1) * ((p : ℝ) ^ m.factorization p) ^ ε :=
        Finset.prod_le_prod (fun i _ ↦ by positivity) fun p hpS ↦
          per_prime_bound r ε hε M hM1 hMbd T hT p (m.factorization p) (hp p hpS) _
            (by exact_mod_cast zeta_pow_ppow_le r p (m.factorization p) (hp p hpS))
            (by exact_mod_cast zeta_pow_ppow_le' r p (m.factorization p) (hp p hpS))
    _ = (∏ p ∈ S, (if p < T then M else 1)) * ∏ p ∈ S, ((p : ℝ) ^ m.factorization p) ^ ε :=
        Finset.prod_mul_distrib
    _ ≤ M ^ N * (m : ℝ) ^ ε := by
        rw [hprodm]; exact mul_le_mul_of_nonneg_right hconst (by positivity)

/-- Summability of `m ↦ τ r (m+1) ^ 2 / (m+1) ^ κ` for `κ > 1`. -/
lemma tau_sq_summable (r : ℕ) (κ : ℝ) (hκ : 1 < κ) :
    Summable (fun m : ℕ ↦ (τ r (m + 1) : ℝ) ^ 2 / ((m : ℝ) + 1) ^ κ) := by
  set ε : ℝ := (κ - 1) / 4 with hεdef
  obtain ⟨C, -, hC⟩ := tau_le_rpow r ε (by rw [hεdef]; linarith)
  set p : ℝ := κ - 2 * ε with hpdef
  have hshift : Summable (fun m : ℕ ↦ 1 / (((m : ℝ) + 1)) ^ p) := by
    simpa using (summable_nat_add_iff (f := fun n : ℕ ↦ 1 / (n : ℝ) ^ p) 1).mpr
      (Real.summable_one_div_nat_rpow.mpr (by rw [hpdef, hεdef]; linarith))
  refine Summable.of_nonneg_of_le (fun m ↦ by positivity) (fun m ↦ ?_) (hshift.mul_left (C ^ 2))
  have hbpos : (0 : ℝ) < ((m : ℝ) + 1) := by positivity
  have hb := hC (m + 1) (by omega)
  push_cast at hb
  have hsq : (τ r (m + 1) : ℝ) ^ 2 ≤ C ^ 2 * ((m : ℝ) + 1) ^ (2 * ε) := by
    rw [two_mul, Real.rpow_add hbpos, show C ^ 2 * (((m : ℝ) + 1) ^ ε * ((m : ℝ) + 1) ^ ε) =
      (C * ((m : ℝ) + 1) ^ ε) ^ 2 from by ring]
    exact pow_le_pow_left₀ (by positivity) hb 2
  calc (τ r (m + 1) : ℝ) ^ 2 / ((m : ℝ) + 1) ^ κ
      ≤ (C ^ 2 * ((m : ℝ) + 1) ^ (2 * ε)) / ((m : ℝ) + 1) ^ κ := by gcongr
    _ = C ^ 2 * (1 / (((m : ℝ) + 1)) ^ p) := by
        rw [hpdef, Real.rpow_sub hbpos]
        field_simp

/-- `∑_{1 ≤ q ≤ N ^ θ} τ (3 * k) q ^ 2 ≤ Ct * N / Real.log N ^ A'` for all large `N`. -/
lemma tau_sq_sum_bound {k : ℕ} (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1) (A' : ℝ) :
    ∃ (Ct N₀ : ℝ), 0 < Ct ∧ ∀ (N : ℝ), N₀ ≤ N →
      (∑ q ∈ {q ∈ (Finset.range (⌊N ^ θ⌋₊ + 1)) | 1 ≤ q},
        (τ (3 * k) q : ℝ) ^ 2) ≤ Ct * N / (Real.log N) ^ A' := by
  set r : ℕ := 3 * k
  set κ : ℝ := (1 + 1 / θ) / 2 with hκdef
  have hκ1 : 1 < κ := by rw [hκdef]; linarith [(one_lt_div hθ0).mpr hθ1]
  have hθκ : θ * κ < 1 := by
    rw [hκdef, ← mul_div_assoc, mul_add, mul_one, mul_one_div, div_self hθ0.ne']
    linarith
  set f : ℕ → ℝ := fun m ↦ (τ r (m + 1) : ℝ) ^ 2 / ((m : ℝ) + 1) ^ κ with hf
  have hfsummable : Summable f := tau_sq_summable r κ hκ1
  set S : ℝ := ∑' m, f m with hSdef
  have hSnonneg : 0 ≤ S := by rw [hSdef]; exact tsum_nonneg fun m ↦ by rw [hf]; positivity
  set s : ℝ := 1 - θ * κ with hsdef
  have hs0 : 0 < s := by rw [hsdef]; linarith
  have hlobound : ∀ᶠ N : ℝ in Filter.atTop, Real.log N ^ A' ≤ N ^ s := by
    filter_upwards [(isLittleO_log_rpow_rpow_atTop A' hs0).def (by norm_num : (0 : ℝ) < 1),
      Filter.eventually_gt_atTop (1 : ℝ)] with N hN hN1
    rwa [Real.norm_eq_abs, Real.norm_eq_abs, one_mul,
      abs_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hN1.le) A'),
      abs_of_nonneg (Real.rpow_nonneg (one_pos.trans hN1).le s)] at hN
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hlobound
  refine ⟨S + 1, max N₁ 2, by positivity, fun N hN ↦ ?_⟩
  have hN2 : (2 : ℝ) ≤ N := (le_max_right N₁ 2).trans hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hNs : (0 : ℝ) < N ^ s := Real.rpow_pos_of_pos hN0 s
  have hlogA' : (0 : ℝ) < (Real.log N) ^ A' :=
    Real.rpow_pos_of_pos (Real.log_pos (by linarith)) A'
  have hZpos : (0 : ℝ) < N ^ θ := Real.rpow_pos_of_pos hN0 θ
  set Q := {q ∈ (Finset.range (⌊N ^ θ⌋₊ + 1)) | 1 ≤ q} with hQdef
  have hreindex : (∑ q ∈ Q, ((τ r q : ℝ) ^ 2 / (q : ℝ) ^ κ)) =
      ∑ m ∈ Finset.range ⌊N ^ θ⌋₊, f m := by
    rw [hQdef, show {q ∈ (Finset.range (⌊N ^ θ⌋₊ + 1)) | 1 ≤ q} =
        Finset.Ico 1 (⌊N ^ θ⌋₊ + 1) from by
          ext q; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega,
      Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel, hf]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [add_comm 1 m]; push_cast; ring
  have hstep1 : (∑ q ∈ Q, (τ r q : ℝ) ^ 2) ≤ (N ^ θ) ^ κ * S := by
    have hterm : ∀ q ∈ Q, (τ r q : ℝ) ^ 2 ≤ (N ^ θ) ^ κ * ((τ r q : ℝ) ^ 2 / (q : ℝ) ^ κ) := by
      intro q hq
      rw [hQdef, Finset.mem_filter, Finset.mem_range] at hq
      have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq.2
      calc (τ r q : ℝ) ^ 2 = ((τ r q : ℝ) ^ 2 / (q : ℝ) ^ κ) * (q : ℝ) ^ κ :=
            (div_mul_cancel₀ _ (Real.rpow_pos_of_pos hqpos κ).ne').symm
        _ ≤ ((τ r q : ℝ) ^ 2 / (q : ℝ) ^ κ) * (N ^ θ) ^ κ :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hqpos.le
              ((Nat.cast_le.mpr (Nat.lt_succ_iff.mp hq.1)).trans (Nat.floor_le hZpos.le))
              (one_pos.trans hκ1).le) (by positivity)
        _ = (N ^ θ) ^ κ * ((τ r q : ℝ) ^ 2 / (q : ℝ) ^ κ) := mul_comm _ _
    calc (∑ q ∈ Q, (τ r q : ℝ) ^ 2)
        ≤ ∑ q ∈ Q, (N ^ θ) ^ κ * ((τ r q : ℝ) ^ 2 / (q : ℝ) ^ κ) := Finset.sum_le_sum hterm
      _ = (N ^ θ) ^ κ * ∑ q ∈ Q, ((τ r q : ℝ) ^ 2 / (q : ℝ) ^ κ) := by rw [Finset.mul_sum]
      _ ≤ (N ^ θ) ^ κ * S := by
          rw [hreindex]
          exact mul_le_mul_of_nonneg_left
            (hfsummable.sum_le_tsum _ fun i _ ↦ by rw [hf]; positivity)
            (Real.rpow_nonneg hZpos.le κ)
  have hZκN : (N ^ θ) ^ κ = N / N ^ s := by
    rw [← Real.rpow_mul hN0.le, eq_div_iff hNs.ne', ← Real.rpow_add hN0,
      show θ * κ + s = 1 from by rw [hsdef]; ring, Real.rpow_one]
  calc (∑ q ∈ Q, (τ r q : ℝ) ^ 2) ≤ (N ^ θ) ^ κ * S := hstep1
    _ = S * N / N ^ s := by rw [hZκN]; ring
    _ ≤ (S + 1) * N / (Real.log N) ^ A' := by
        rw [div_le_div_iff₀ hNs hlogA']
        nlinarith [hN₁ N ((le_max_left _ _).trans hN), hNs, hlogA', hSnonneg, hN0,
          mul_nonneg hSnonneg hN0.le]

end MaynardS2Error

end
section
open Real
open PrimeGaps

open scoped Finset

namespace MaynardS2Error

open ArithmeticFunction
open PrimeGaps (primeIndicator primeIndicator_apply)

/-- A residue class mod `q` meets `Finset.Ico A B` in at most `B / q + 1` points. -/
lemma card_Ico_filter_mod_le (A B q r : ℕ) :
    (#{n ∈ (Finset.Ico A B) | n % q = r % q} : ℝ) ≤ (B : ℝ) / (q : ℝ) + 1 := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp only [Nat.mod_zero, Nat.cast_zero, div_zero, zero_add, Finset.filter_eq']
    split_ifs <;> simp
  have hcard : #{n ∈ (Finset.Ico A B) | n % q = r % q} ≤ B / q + 1 := by
    have hsub : {n ∈ (Finset.Ico A B) | n % q = r % q} ⊆
        {n ∈ (Finset.range B) | n ≡ r [MOD q]} := fun n hn ↦ by
      simp only [Finset.mem_filter, Finset.mem_Ico] at hn
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn.1.2, hn.2⟩
    have hc := Nat.count_modEq_card B hq r
    rw [Nat.count_eq_card_filter_range] at hc
    refine (Finset.card_le_card hsub).trans ?_
    rw [hc]
    split_ifs <;> omega
  refine le_trans (by exact_mod_cast hcard : _ ≤ ((B / q : ℕ) : ℝ) + 1) ?_
  gcongr
  exact Nat.cast_div_le

/-- `∑ n ∈ T, primeIndicator n = (T.filter Nat.Prime).card`. -/
theorem sum_primeIndicator_eq (T : Finset ℕ) :
    (∑ n ∈ T, primeIndicator n) = (#(T.filter Nat.Prime) : ℝ) := by
  simp [primeIndicator_apply, Finset.sum_boole]

/-- Inside a finite set, the primes lying in the class of `u` mod `q` are exactly the primes
congruent to a natural representative `a` of `u`. -/
private lemma filter_prime_class_eq (T : Finset ℕ) (q a : ℕ) (u : ZMod q)
    (hua : (a : ZMod q) = u) :
    T.filter (fun n : ℕ ↦ n.Prime ∧ (n : ZMod q) = u) =
      (T.filter (fun n ↦ n % q = a % q)).filter Nat.Prime := by
  ext n
  simp only [Finset.mem_filter]
  rw [← hua, ZMod.natCast_eq_natCast_iff']
  tauto

/-- The trivial pointwise bound `windowDisc N q ≤ Cp * N / φ q`, valid for `1 ≤ q ≤ N`. -/
lemma windowDisc_pointwise_bound : ∃ Cp : ℝ, 0 < Cp ∧ ∀ (N : ℝ), (1 : ℝ) ≤ N → ∀ (q : ℕ), 1 ≤ q →
      (q : ℝ) ≤ N → windowDisc N q ≤ Cp * N / (Nat.totient q : ℝ) := by
  have hsumnn : ∀ S : Finset ℕ, 0 ≤ ∑ n ∈ S, primeIndicator n := fun S ↦ by
    rw [sum_primeIndicator_eq]; positivity
  have hsumle : ∀ S : Finset ℕ, (∑ n ∈ S, primeIndicator n) ≤ (#S : ℝ) := fun S ↦ by
    rw [sum_primeIndicator_eq]; exact_mod_cast Finset.card_filter_le S Nat.Prime
  refine ⟨10, by norm_num, fun N hN1 q hq1 hqN ↦ ?_⟩
  have hq0 : 0 < q := hq1
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq0
  have hφR : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq0
  have hφleq : (q.totient : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.totient_le q
  have hN0 : (0 : ℝ) < N := one_pos.trans_le hN1
  set win := Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊ with hwin
  set Y := (∑ n ∈ win, primeIndicator n)
  have hYnn : 0 ≤ Y := hsumnn win
  have hYle3 : Y ≤ 3 * N := by
    refine (hsumle win).trans ?_
    rw [hwin, Nat.card_Ioc]
    have h1 : ((⌊2 * N⌋₊ - ⌊N⌋₊ : ℕ) : ℝ) ≤ (⌊2 * N⌋₊ : ℝ) := by exact_mod_cast Nat.sub_le _ _
    have h2 : (⌊2 * N⌋₊ : ℝ) ≤ 2 * N := Nat.floor_le (by positivity)
    linarith
  unfold windowDisc windowError Nat.primeCountingIocError
  rw [add_sub_cancel_left]
  refine ciSup_le fun u ↦ ?_
  letI : NeZero q := ⟨by omega⟩
  let a : ℕ := (u : ZMod q).val
  have hua : (a : ZMod q) = (u : ZMod q) := ZMod.natCast_zmod_val _
  have hAPset : (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter
      (fun n : ℕ ↦ n.Prime ∧ (n : ZMod q) = (u : ZMod q)) =
      ((win.filter (fun n ↦ n % q = a % q)).filter Nat.Prime) :=
    filter_prime_class_eq _ q a _ hua
  unfold ZMod.primeCountingIoc Nat.primeCountingIoc
  rw [hAPset, ← sum_primeIndicator_eq, ← sum_primeIndicator_eq]
  set Xa := (∑ n ∈ win.filter (fun n ↦ n % q = a % q), primeIndicator n)
  have hXann : 0 ≤ Xa := hsumnn _
  have hXa4 : Xa ≤ 4 * N / (q.totient : ℝ) := by
    have hcard : Xa ≤ (2 * N + 1) / (q : ℝ) + 1 := by
      refine (hsumle (win.filter (fun n ↦ n % q = a % q))).trans ?_
      rw [hwin, show Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊ = Finset.Ico (⌊N⌋₊ + 1) (⌊2 * N⌋₊ + 1) from by
        ext n; simp only [Finset.mem_Ioc, Finset.mem_Ico]; omega]
      refine (card_Ico_filter_mod_le (⌊N⌋₊ + 1) (⌊2 * N⌋₊ + 1) q a).trans ?_
      gcongr
      have hf : (⌊2 * N⌋₊ : ℝ) ≤ 2 * N := Nat.floor_le (by positivity)
      push_cast
      linarith
    have h1 : (2 * N + 1) / (q : ℝ) ≤ 3 * N / (q.totient : ℝ) := by
      rw [div_le_div_iff₀ hqR hφR]
      nlinarith [hφleq, hN1, hφR, hqR]
    have h2 : (1 : ℝ) ≤ N / (q.totient : ℝ) := by rw [le_div_iff₀ hφR]; linarith
    calc Xa ≤ (2 * N + 1) / (q : ℝ) + 1 := hcard
      _ ≤ 3 * N / (q.totient : ℝ) + N / (q.totient : ℝ) := by linarith
      _ = 4 * N / (q.totient : ℝ) := by ring
  have hsplit : 4 * N / (q.totient : ℝ) + 3 * N / (q.totient : ℝ) ≤ 10 * N / (q.totient : ℝ) := by
    rw [← add_div]; gcongr; linarith
  have hYdiv : Y / (q.totient : ℝ) ≤ 3 * N / (q.totient : ℝ) := by gcongr
  have hYdivnn : 0 ≤ Y / (q.totient : ℝ) := div_nonneg hYnn hφR.le
  rw [abs_le]
  constructor <;> linarith

/-- The level-of-distribution hypothesis directly bounds the canonical cumulative error. -/
lemma levelOfDistribution_bvError {θ : ℝ} (hLoD : Nat.HasLevelOfDistribution Set.univ θ 1)
    (A : ℝ) (hA : 1 ≤ A) :
    ∃ C x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      (∑ q ∈ {q ∈ (Finset.range (⌊x ^ θ⌋₊ + 1)) | 1 ≤ q}, PrimeGaps.bvError x q) ≤
        C * x / (Real.log x) ^ A := by
  obtain ⟨c, -, hbound⟩ := hLoD A hA
  refine ⟨c, 3, fun x hx ↦ ?_⟩
  have hidx : {q ∈ (Finset.range (⌊x ^ θ⌋₊ + 1)) | 1 ≤ q} =
      {q ∈ (Finset.Icc (1 : ℕ) ⌊x ^ θ⌋₊) | Nat.gcd q 1 = 1} := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc, Nat.gcd_one_right,
      Nat.lt_succ_iff, and_true]
    omega
  rw [hidx]
  simpa only [PrimeGaps.bvError_eq_cumulative, Real.primeCountingZModWithin_univ,
    Real.primeCountingWithin_univ] using hbound x hx

/-- Splitting `Finset.Ico 0 M` at `m ≤ M` splits the filtered cardinality additively. -/
theorem filter_Ico_split (P : ℕ → Prop) [DecidablePred P] (m M : ℕ) (h : m ≤ M) :
    #((Finset.Ico 0 M).filter P) =
      #((Finset.Ico 0 m).filter P) + #((Finset.Ico m M).filter P) := by
  rw [← Finset.Ico_union_Ico_eq_Ico (Nat.zero_le m) h, Finset.filter_union,
    Finset.card_union_of_disjoint (Finset.disjoint_filter_filter
      (Finset.Ico_disjoint_Ico_consecutive 0 m M))]

/-- The primes of the window `Ioc ⌊N⌋₊ ⌊2N⌋₊` in the class `a` mod `q` number
`π(2N; q, a) - π(N; q, a)`. -/
theorem window_ap_eq (N : ℝ) (hN1 : (1 : ℝ) ≤ N) (q a : ℕ) :
    (∑ n ∈ {n ∈ (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊) | n % q = a % q}, primeIndicator n) =
      (Real.primeCountingZMod (2 * N) q (a : ZMod q) : ℝ) -
        (Real.primeCountingZMod N q (a : ZMod q) : ℝ) := by
  have hfloormono : ⌊N⌋₊ ≤ ⌊2 * N⌋₊ := Nat.floor_le_floor (by linarith)
  have hsplit := filter_Ico_split (fun n ↦ n.Prime ∧ n % q = a % q)
    (⌊N⌋₊ + 1) (⌊2 * N⌋₊ + 1) (by omega)
  have hset : Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊ = Finset.Ico (⌊N⌋₊ + 1) (⌊2 * N⌋₊ + 1) := by
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_Ico]
    omega
  rw [sum_primeIndicator_eq, Finset.filter_comm, Finset.filter_filter, primesInAP_eq_filter,
    primesInAP_eq_filter, Finset.range_eq_Ico, Finset.range_eq_Ico, hset, hsplit]
  push_cast
  ring

/-- `∑ n ∈ Ioc ⌊N⌋₊ ⌊2N⌋₊, primeIndicator n = π(2N) - π(N)`. -/
theorem window_total_eq (N : ℝ) (hN1 : (1 : ℝ) ≤ N) :
    (∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊, primeIndicator n) =
      (pi (2 * N) : ℝ) - (pi N : ℝ) := by
  rw [sum_primeIndicator_eq]
  exact Nat.cast_primeCountingIoc (Nat.floor_le_floor (by linarith))

/-- `windowDisc N q ≤ bvError (2 * N) q + bvError N q`, splitting the window discrepancy into the
two cumulative discrepancies at its endpoints. -/
lemma windowDisc_le_bvError (N : ℝ) (hN1 : (1 : ℝ) ≤ N) (q : ℕ) (hq1 : 1 ≤ q) :
    windowDisc N q ≤ PrimeGaps.bvError (2 * N) q + PrimeGaps.bvError N q := by
  unfold windowDisc windowError Nat.primeCountingIocError
  rw [add_sub_cancel_left]
  refine ciSup_le fun u ↦ ?_
  letI : NeZero q := ⟨by omega⟩
  let a : ℕ := (u : ZMod q).val
  have hua : (a : ZMod q) = (u : ZMod q) := ZMod.natCast_zmod_val _
  have hAPset : (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter
      (fun n : ℕ ↦ n.Prime ∧ (n : ZMod q) = (u : ZMod q)) =
      (((Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter (fun n ↦ n % q = a % q)).filter Nat.Prime) :=
    filter_prime_class_eq _ q a _ hua
  unfold ZMod.primeCountingIoc Nat.primeCountingIoc
  have key : ∀ x : ℝ, |(Real.primeCountingZMod x q (a : ZMod q) : ℝ) -
      (pi x : ℝ) / (q.totient : ℝ)| ≤ PrimeGaps.bvError x q := fun x ↦ by
    simpa [hua] using PrimeGaps.bvError_term_le x q u
  rw [hAPset, ← sum_primeIndicator_eq, ← sum_primeIndicator_eq, window_ap_eq N hN1 q a,
    window_total_eq N hN1, sub_div, sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add (key (2 * N)) (key N))

/-- Under a level of distribution `θ`, `∑_{1 ≤ q ≤ N ^ θ} windowDisc N q ≤ Cd * N / Real.log N ^ A`
for all large `N`. -/
lemma windowDisc_sum_le_hLoD (θ : ℝ) (hθ0 : 0 < θ)
    (hLoD : Nat.HasLevelOfDistribution Set.univ θ 1) (A : ℝ) (hA : 1 ≤ A) :
    ∃ (Cd N₀ : ℝ), 0 < Cd ∧ ∀ (N : ℝ), N₀ ≤ N →
      (∑ q ∈ {q ∈ (Finset.range (⌊N ^ θ⌋₊ + 1)) | 1 ≤ q},
        windowDisc N q) ≤ Cd * N / (Real.log N) ^ A := by
  obtain ⟨C, x₀, hbound⟩ := levelOfDistribution_bvError hLoD A hA
  have h1e : (1 : ℝ) < rexp 1 := Real.one_lt_exp_iff.2 one_pos
  have hCnn : 0 ≤ C := by
    set x := max x₀ (rexp 1) + 1 with hxdef
    have hxe : rexp 1 ≤ x := (le_max_right _ _).trans (by rw [hxdef]; linarith)
    have hxlog : (0 : ℝ) < Real.log x := Real.log_pos (by linarith)
    have hle : 0 ≤ C * x / (Real.log x) ^ A :=
      (Finset.sum_nonneg fun q _ ↦ PrimeGaps.bvError_nonneg x q).trans
        (hbound x ((le_max_left _ _).trans (by rw [hxdef]; linarith)))
    have hpos : (0 : ℝ) < x / (Real.log x) ^ A := by positivity
    nlinarith [hle, hpos, mul_div_assoc C x ((Real.log x) ^ A)]
  refine ⟨2 * C + C + 1, max (max x₀ (x₀ / 2)) (max 3 (rexp 1)), by positivity, fun N hN ↦ ?_⟩
  have hNe : rexp 1 ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hN0 : (0 : ℝ) < N := one_pos.trans_le hN1
  have hNx0 : x₀ ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hN2x0 : x₀ ≤ 2 * N := by
    have : x₀ / 2 ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
    linarith
  have hlog0 : (0 : ℝ) < Real.log N := Real.log_pos (by linarith)
  set Q := {q ∈ (Finset.range (⌊N ^ θ⌋₊ + 1)) | 1 ≤ q} with hQ
  have hpoint : ∀ q ∈ Q, windowDisc N q ≤ PrimeGaps.bvError (2 * N) q + PrimeGaps.bvError N q :=
    fun q hq ↦ by
      rw [hQ, Finset.mem_filter] at hq
      exact windowDisc_le_bvError N hN1 q hq.2
  have hEN : (∑ q ∈ Q, PrimeGaps.bvError N q) ≤ C * N / (Real.log N) ^ A := by
    rw [hQ]; exact hbound N hNx0
  set Q₂ := {q ∈ (Finset.range (⌊(2 * N) ^ θ⌋₊ + 1)) | 1 ≤ q} with hQ2
  have hsub : Q ⊆ Q₂ := fun q hq ↦ by
    rw [hQ, Finset.mem_filter, Finset.mem_range] at hq
    rw [hQ2, Finset.mem_filter, Finset.mem_range]
    refine ⟨hq.1.trans_le ?_, hq.2⟩
    have : ⌊N ^ θ⌋₊ ≤ ⌊(2 * N) ^ θ⌋₊ :=
      Nat.floor_le_floor (Real.rpow_le_rpow hN0.le (by linarith) hθ0.le)
    omega
  have hextend : (∑ q ∈ Q, PrimeGaps.bvError (2 * N) q) ≤ (∑ q ∈ Q₂, PrimeGaps.bvError (2 * N) q) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ ↦ PrimeGaps.bvError_nonneg (2 * N) q)
  have hE2N : (∑ q ∈ Q₂, PrimeGaps.bvError (2 * N) q) ≤ C * (2 * N) / (Real.log (2 * N)) ^ A := by
    rw [hQ2]; exact hbound (2 * N) hN2x0
  have hden2 : (Real.log N) ^ A ≤ (Real.log (2 * N)) ^ A :=
    Real.rpow_le_rpow hlog0.le (Real.log_le_log hN0 (by linarith)) (by linarith)
  have hE2N' : (∑ q ∈ Q₂, PrimeGaps.bvError (2 * N) q) ≤ C * (2 * N) / (Real.log N) ^ A :=
    hE2N.trans (by gcongr)
  have hE2Nfinal : (∑ q ∈ Q, PrimeGaps.bvError (2 * N) q) ≤ 2 * C * N / (Real.log N) ^ A :=
    hextend.trans (hE2N'.trans_eq (by ring))
  calc (∑ q ∈ Q, windowDisc N q)
      ≤ ∑ q ∈ Q, (PrimeGaps.bvError (2 * N) q + PrimeGaps.bvError N q) := Finset.sum_le_sum hpoint
    _ = (∑ q ∈ Q, PrimeGaps.bvError (2 * N) q) + (∑ q ∈ Q, PrimeGaps.bvError N q) :=
        Finset.sum_add_distrib
    _ ≤ 2 * C * N / (Real.log N) ^ A + C * N / (Real.log N) ^ A := add_le_add hE2Nfinal hEN
    _ ≤ (2 * C + C + 1) * N / (Real.log N) ^ A := by rw [← add_div]; gcongr; linarith

end MaynardS2Error

end
namespace MaynardS2Error
open ArithmeticFunction zeta Finset
lemma tau_two_eq_card_divisors (n : ℕ) : (τ 2 n : ℝ) = (#n.divisors : ℝ) := by
  have hval : τ 2 n = #n.divisors := by
    rw [sq, ArithmeticFunction.zeta_mul_apply,
      Finset.sum_congr rfl fun i hi ↦ show ζ i = 1 by
        simp [(Nat.pos_of_mem_divisors hi).ne'],
      Finset.sum_const, smul_eq_mul, mul_one]
  exact_mod_cast hval

lemma lower_pp (j p a : ℕ) (hp : p.Prime) :
    (a+1)^j ≤ τ (2^j) (p^a) := by
  induction j generalizing a with
  | zero => simp [hp.ne_zero]
  | succ j ih =>
    rw [pow_succ 2, mul_two, pow_add (ζ : ArithmeticFunction ℕ), ArithmeticFunction.mul_apply_prime_pow hp,
      Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    calc
      _ = ∑ _i ∈ range (a+1), (a+1)^j := by simp [pow_succ, mul_comm]
      _ ≤ _ := by
        refine sum_le_sum fun i hi => ?_
        have h : a+1 ≤ (i+1)*(a-i+1) := by
          have hia : i ≤ a := by simpa using hi
          nlinarith [Nat.sub_add_cancel hia, Nat.zero_le (i*(a-i))]
        have hh := Nat.pow_le_pow_left h j
        rw [mul_pow] at hh
        exact hh.trans (Nat.mul_le_mul (ih i) (ih (a-i)))

lemma point4 (r n : ℕ) : τ r n ^ 4 * τ 2 n ≤ τ (2^(4*r+2)) n := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp
  | one =>
    have he : ∀ s : ℕ, τ s 1 = 1 := fun s => (isMultiplicative_zeta.pow (k := s)).1
    rw [he,he,he,one_pow,mul_one]
  | prime_pow p a hp ha =>
    refine (Nat.mul_le_mul (Nat.pow_le_pow_left (zeta_pow_ppow_le r p a hp) 4)
      (zeta_pow_ppow_le 2 p a hp)).trans ?_
    rw [← pow_mul, ← pow_add, mul_comm r 4]
    exact lower_pp _ _ _ hp
  | coprime a b ha hb hab ia ib =>
    rw [(isMultiplicative_zeta.pow (k := r)).map_mul_of_coprime hab,
        (isMultiplicative_zeta.pow (k := 2)).map_mul_of_coprime hab,
        (isMultiplicative_zeta.pow (k := 2^(4*r+2))).map_mul_of_coprime hab,
        mul_pow, mul_mul_mul_comm]
    exact Nat.mul_le_mul ia ib

lemma tupleSum (s M : ℕ) :
    (∑ n ∈ Icc 1 M, (τ s n : ℝ) / n) ≤ (∑ n ∈ Icc 1 M, (1:ℝ)/n)^s := by
  classical
  let T := Fintype.piFinset (fun _ : Fin s => Icc 1 M)
  let g := fun d : Fin s → ℕ => ∏ i, d i
  let P := fun d : Fin s → ℕ => ∏ i, (1:ℝ) / d i
  have he : (∑ n ∈ Icc 1 M, (τ s n : ℝ) / n) =
      ∑ n ∈ Icc 1 M, ∑ d ∈ T with g d = n, P d := by
    refine sum_congr rfl fun n hn => ?_
    obtain ⟨h1,h2⟩ := mem_Icc.mp hn
    have hc : τ s n = #{d ∈ T | g d = n} := by
      rw [zeta_pow_eq_tuple_card s n h1]
      congr 1
      ext d
      simp only [mem_filter, T, Fintype.mem_piFinset, mem_range, mem_Icc, g]
      constructor
      · rintro ⟨h,h',hd⟩
        exact ⟨fun i => ⟨h' i, (Nat.le_of_lt_succ (h i)).trans h2⟩,hd⟩
      · rintro ⟨h,hd⟩
        exact ⟨fun i => Nat.lt_succ_of_le (Nat.le_of_dvd h1
          (hd ▸ dvd_prod_of_mem d (mem_univ i))), fun i => (h i).1, hd⟩
    rw [hc]
    symm
    calc
      _ = ∑ _d ∈ T with g _d = n, (1:ℝ)/n := by
        refine sum_congr rfl fun d hd => ?_
        unfold P
        rw [prod_div_distrib, prod_const_one, ← Nat.cast_prod, show ∏ i, d i = n from (mem_filter.mp hd).2]
      _ = _ := by rw [sum_const,nsmul_eq_mul,mul_one_div]
  rw [he, sum_fiberwise_eq_sum_filter]
  refine le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => by unfold P; positivity)) ?_
  unfold P T
  rw [← prod_univ_sum (fun _ : Fin s => Icc 1 M) (fun _ n => (1:ℝ)/n),prod_const,card_univ,Fintype.card_fin]

lemma tau4_totient_full_sum_le (r : ℕ) (_hr : 1 ≤ r) : ∃ (C B : ℝ), 0 < C ∧ ∀ z : ℝ, 2 ≤ z →
      (∑ q ∈ (Finset.Icc 1 ⌊z⌋₊),
        (τ r q : ℝ) ^ 4 / (Nat.totient q : ℝ)) ≤ C * (Real.log z) ^ B := by
  let s : ℕ := 2^(4*r+2)
  let A := 1 + 1 / Real.log 2
  have ht : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨A^s, s, by unfold A; positivity, fun z hz => ?_⟩
  have ha : (∑ n ∈ Icc 1 ⌊z⌋₊, (1:ℝ)/n) ≤ A * Real.log z := by
    have hM : 1 ≤ ⌊z⌋₊ := Nat.le_floor (by push_cast; linarith)
    have hh := harmonic_le_one_add_log ⌊z⌋₊
    have he : (harmonic ⌊z⌋₊ : ℝ) = ∑ j ∈ Icc 1 ⌊z⌋₊, (1 : ℝ) / j := by
      rw [harmonic_eq_sum_Icc]; push_cast; ring_nf
    rw [← he]
    refine hh.trans ?_
    have hl := Real.log_le_log (by positivity : 0 < (⌊z⌋₊:ℝ)) (Nat.floor_le (by linarith : 0 ≤ z))
    have hz' := (one_le_div ht).mpr (Real.log_le_log (by norm_num) hz)
    unfold A
    rw [add_mul,one_mul,one_div,inv_mul_eq_div]
    linarith
  rw [Real.rpow_natCast, ← mul_pow]
  refine le_trans ?_ ((tupleSum s ⌊z⌋₊).trans (pow_le_pow_left₀ (by positivity) ha s))
  refine sum_le_sum fun n hn => ?_
  have hn0 : 0 < n := (mem_Icc.mp hn).1
  have hp := Nat.totient_pos.mpr hn0
  have hd : (n:ℝ) ≤ (n.totient:ℝ) * (τ 2 n:ℝ) := by
    rw [tau_two_eq_card_divisors]; exact_mod_cast Nat.le_totient_mul_card_divisors n
  have hx : (τ r n:ℝ)^4 * (τ 2 n:ℝ) ≤ (τ s n:ℝ) := by exact_mod_cast point4 r n
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact (mul_le_mul_of_nonneg_left hd (by positivity : (0:ℝ) ≤ (τ r n:ℝ)^4)).trans
    (by rw [← mul_assoc, mul_right_comm]; exact mul_le_mul_of_nonneg_right hx (by positivity))

end MaynardS2Error
section
open Real
namespace PrimeGaps
theorem two_le_rpow_of_exp_log_two_div_le {x s : ℝ} (hs : 0 < s)
    (hx : rexp (Real.log 2 / s) ≤ x) : (2 : ℝ) ≤ x ^ s := by
  have hxpos : (0 : ℝ) < x := (Real.exp_pos _).trans_le hx
  refine (Real.log_le_log_iff (by positivity) (Real.rpow_pos_of_pos hxpos s)).mp ?_
  rw [Real.log_rpow hxpos]
  exact (div_le_iff₀' hs).mp ((Real.le_log_iff_exp_le hxpos).mpr hx)

end PrimeGaps
open Real

namespace MaynardS2Error

open ArithmeticFunction zeta

/-- `∑_{1 ≤ q ≤ N ^ θ} τ (3 * k) q ^ 4 / φ q ≤ Ct4 * Real.log N ^ B4` for all large `N`. -/
lemma tau4_over_totient_sum_bound {k : ℕ} (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ (Ct4 B4 N₀ : ℝ), 0 < Ct4 ∧ ∀ (N : ℝ), N₀ ≤ N →
      (∑ q ∈ {q ∈ (Finset.range (⌊N ^ θ⌋₊ + 1)) | 1 ≤ q},
        (τ (3 * k) q : ℝ) ^ 4 / (Nat.totient q : ℝ)) ≤ Ct4 * (Real.log N) ^ B4 := by
  have hIcc : ∀ n : ℕ, {q ∈ (Finset.range (n + 1)) | 1 ≤ q} = Finset.Icc 1 n := fun n ↦ by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · subst hk0
    refine ⟨1, 0, 0, one_pos, fun N _ ↦ ?_⟩
    have hval : ∀ q : ℕ, (τ (3 * 0) q : ℝ) ^ 4 / (Nat.totient q : ℝ) = if q = 1 then 1 else 0 :=
      fun q ↦ by by_cases hq1 : q = 1 <;> simp [hq1]
    simp only [hIcc, hval, Finset.sum_ite_eq', Real.rpow_zero, one_mul]
    split <;> norm_num
  · obtain ⟨C, B, hCpos, hbound⟩ := tau4_totient_full_sum_le (3 * k) (by omega)
    refine ⟨C * θ ^ B, B, max 2 (rexp (Real.log 2 / θ)), by positivity, fun N hN ↦ ?_⟩
    have hN2 : (2 : ℝ) ≤ N := (le_max_left _ _).trans hN
    have hb := hbound (N ^ θ) (PrimeGaps.two_le_rpow_of_exp_log_two_div_le hθ0
      ((le_max_right _ _).trans hN))
    rw [Real.log_rpow (by linarith), Real.mul_rpow hθ0.le (Real.log_nonneg (by linarith))] at hb
    rw [hIcc]
    exact hb.trans_eq (by ring)

/-- Under a level of distribution `θ`,
`∑_{1 ≤ q ≤ N ^ θ} τ (3 * k) q ^ 2 * windowError N q ≤ C₄ * N / Real.log N ^ A'` for large `N`. -/
lemma weighted_modulus_sum_bound {k : ℕ} (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hLoD : Nat.HasLevelOfDistribution Set.univ θ 1) (A' : ℝ) (hA' : 1 ≤ A') :
    ∃ (C₄ N₄ : ℝ), 0 < C₄ ∧ ∀ (N : ℝ), N₄ ≤ N →
      (∑ q ∈ {q ∈ (Finset.range (⌊N ^ θ⌋₊ + 1)) | 1 ≤ q},
        (τ (3 * k) q : ℝ) ^ 2 * windowError N q) ≤ C₄ * N / (Real.log N) ^ A' := by
  classical
  obtain ⟨Ct, N01, hCt, h1part⟩ := tau_sq_sum_bound (k := k) θ hθ0 hθ1 A'
  obtain ⟨Cp, hCp, hpoint⟩ := windowDisc_pointwise_bound
  obtain ⟨Ct4, B4raw, N04, hCt4, htau4raw⟩ := tau4_over_totient_sum_bound (k := k) θ hθ0 hθ1
  set B4 := max B4raw 0
  have hB4nn : (0 : ℝ) ≤ B4 := le_max_right _ _
  obtain ⟨Cd, N03, hCd, hEsum⟩ :=
    windowDisc_sum_le_hLoD θ hθ0 hLoD (2 * A' + B4) (by linarith [hB4nn])
  refine ⟨Ct + √(Cp * Ct4 * Cd), max (max (max N01 N04) N03) (rexp 1),
    by positivity, ?_⟩
  intro N hN
  have hN01 : N01 ≤ N :=
    (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hN
  have hN04 : N04 ≤ N :=
    (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hN
  have hN03 : N03 ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hNe : rexp 1 ≤ N := (le_max_right _ _).trans hN
  have hN1 : (1 : ℝ) ≤ N := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hNe
  have hN0 : (0 : ℝ) < N := one_pos.trans_le hN1
  have hL1 : (1 : ℝ) ≤ Real.log N := (Real.le_log_iff_exp_le hN0).2 hNe
  have hLpos : (0 : ℝ) < Real.log N := one_pos.trans_le hL1
  set L := Real.log N with hLdef
  set S := {q ∈ (Finset.range (⌊N ^ θ⌋₊ + 1)) | 1 ≤ q} with hSdef
  have hqle : ∀ q ∈ S, (q : ℝ) ≤ N := by
    intro q hq
    rw [hSdef, Finset.mem_filter, Finset.mem_range] at hq
    have h1 : (q : ℝ) ≤ (⌊N ^ θ⌋₊ : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp hq.1
    have h2 : (⌊N ^ θ⌋₊ : ℝ) ≤ N ^ θ := Nat.floor_le (Real.rpow_nonneg hN0.le θ)
    have h3 : N ^ θ ≤ N := by simpa using Real.rpow_le_rpow_of_exponent_le hN1 hθ1.le
    linarith
  have hq1 : ∀ q ∈ S, 1 ≤ q := fun q hq ↦ (Finset.mem_filter.mp hq).2
  have hEnn : ∀ q, 0 ≤ windowDisc N q := windowDisc_nonneg N
  have hsplit : (∑ q ∈ S, (τ (3 * k) q : ℝ) ^ 2 * windowError N q) =
      (∑ q ∈ S, (τ (3 * k) q : ℝ) ^ 2) +
        (∑ q ∈ S, (τ (3 * k) q : ℝ) ^ 2 * windowDisc N q) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun q _ ↦ by simp only [windowDisc]; ring
  rw [hsplit]
  have hp1 : (∑ q ∈ S, (τ (3 * k) q : ℝ) ^ 2) ≤ Ct * N / L ^ A' := h1part N hN01
  set sq : ℕ → ℝ := fun q ↦ √(windowDisc N q)
  have hsq2 : ∀ q, sq q ^ 2 = windowDisc N q := fun q ↦ Real.sq_sqrt (hEnn q)
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq S (fun q ↦ (τ (3 * k) q : ℝ) ^ 2 * sq q) (fun q ↦ sq q)
  have hCSlhs : (∑ q ∈ S, (τ (3 * k) q : ℝ) ^ 2 * sq q * sq q) =
      ∑ q ∈ S, (τ (3 * k) q : ℝ) ^ 2 * windowDisc N q :=
    Finset.sum_congr rfl fun q _ ↦ by rw [mul_assoc, ← pow_two, hsq2 q]
  have hCSf2 : (∑ q ∈ S, ((τ (3 * k) q : ℝ) ^ 2 * sq q) ^ 2) =
      ∑ q ∈ S, (τ (3 * k) q : ℝ) ^ 4 * windowDisc N q :=
    Finset.sum_congr rfl fun q _ ↦ by rw [mul_pow, hsq2 q]; ring
  have hCSg2 : (∑ q ∈ S, sq q ^ 2) = ∑ q ∈ S, windowDisc N q :=
    Finset.sum_congr rfl fun q _ ↦ hsq2 q
  rw [hCSlhs, hCSf2, hCSg2] at hCS
  have htau4part : (∑ q ∈ S, (τ (3 * k) q : ℝ) ^ 4 * windowDisc N q) ≤ Cp * N * (Ct4 * L ^ B4) := by
    have hstep : (∑ q ∈ S, (τ (3 * k) q : ℝ) ^ 4 * windowDisc N q) ≤
        Cp * N * (∑ q ∈ S, (τ (3 * k) q : ℝ) ^ 4 / (Nat.totient q : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun q hq ↦ ?_
      rw [show Cp * N * ((τ (3 * k) q : ℝ) ^ 4 / (Nat.totient q : ℝ)) =
        (τ (3 * k) q : ℝ) ^ 4 * (Cp * N / (Nat.totient q : ℝ)) from by ring]
      exact mul_le_mul_of_nonneg_left (hpoint N hN1 q (hq1 q hq) (hqle q hq)) (by positivity)
    refine hstep.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact (htau4raw N hN04).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL1 (le_max_left _ _)) hCt4.le)
  have hEpart : (∑ q ∈ S, windowDisc N q) ≤ Cd * N / L ^ (2 * A' + B4) := hEsum N hN03
  set D := ∑ q ∈ S, (τ (3 * k) q : ℝ) ^ 2 * windowDisc N q
  have hRHS : D ^ 2 ≤ (Cp * Ct4 * Cd) * N ^ 2 / L ^ (2 * A') := by
    refine (hCS.trans (mul_le_mul htau4part hEpart
      (Finset.sum_nonneg fun q _ ↦ hEnn q) (by positivity))).trans_eq ?_
    rw [Real.rpow_add hLpos]
    field_simp
  have hDbound : D ≤ √(Cp * Ct4 * Cd) * N / L ^ A' := by
    have hL2 : (L ^ A') ^ 2 = L ^ (2 * A') := by
      rw [← Real.rpow_natCast (L ^ A') 2, ← Real.rpow_mul hLpos.le]
      congr 1; push_cast; ring
    have hsqle : D ^ 2 ≤ (√(Cp * Ct4 * Cd) * N / L ^ A') ^ 2 := by
      rwa [div_pow, mul_pow, Real.sq_sqrt (by positivity), hL2]
    exact (abs_le_of_sq_le_sq' hsqle (by positivity)).2
  calc (∑ q ∈ S, (τ (3 * k) q : ℝ) ^ 2) + D
      ≤ Ct * N / L ^ A' + √(Cp * Ct4 * Cd) * N / L ^ A' := add_le_add hp1 hDbound
    _ = (Ct + √(Cp * Ct4 * Cd)) * N / L ^ A' := by ring

end MaynardS2Error
end
open PrimeGaps Finset Gaps246 MeasureTheory
open scoped PrimeGaps.sieveModulus
open PG246Weights
open scoped ArithmeticFunction.zeta
theorem solution (k : ℕ) (θ : ℝ) (ht : θ ∈ Set.Ioo (0:ℝ) 1)
    (hLD : Nat.HasLevelOfDistribution Set.univ θ 1) :
    ∃ C T : ℝ, 0 ≤ C ∧ ∀ N : ℕ, T ≤ (N:ℝ) →
      (∑ q ∈ Icc 1 ⌊(N:ℝ)^θ⌋₊,
        (((ζ ^ (3*k) : ArithmeticFunction ℕ) q):ℝ) *
        (fun (N q : ℕ) => (1:ℝ) + ⨆ a : (ZMod q)ˣ,
        |((#{n ∈ Ioc N (2*N) | n.Prime ∧ ((n : ℕ) : ZMod q) = a.val}) : ℝ) -
          ((#{n ∈ Ioc N (2*N) | n.Prime}) : ℝ) / q.totient|) N q) ≤ C * N / (Real.log N)^252 := by
  classical
  obtain ⟨C,T,hC,H⟩ := MaynardS2Error.weighted_modulus_sum_bound (k := k) θ ht.1 ht.2 hLD 252 (by norm_num)
  refine ⟨C,T,hC.le,fun N hN => ?_⟩
  specialize H N hN
  have hi : {q ∈ range (⌊(N:ℝ)^θ⌋₊ + 1) | 1 ≤ q} = Icc 1 ⌊(N:ℝ)^θ⌋₊ := by
    ext q
    simp only [mem_filter,mem_range,mem_Icc]; omega
  rw [hi,show (252:ℝ) = ((252:ℕ):ℝ) by norm_num,Real.rpow_natCast] at H
  refine le_trans (sum_le_sum fun q _ => ?_) H
  have he : MaynardS2Error.windowError N q = Nat.primeCountingIocError N (2*N) q := by
    unfold MaynardS2Error.windowError
    rw [show 2*(N:ℝ) = ((2*N:ℕ):ℝ) by push_cast; rfl, Nat.floor_natCast,Nat.floor_natCast]
  rw [he]
  refine mul_le_mul_of_nonneg_right ?_ (Nat.primeCountingIocError_nonneg _ _ _)
  exact_mod_cast (show τ (3*k) q ≤ τ (3*k) q ^ 2 by exact Nat.le_self_pow (by decide : 2 ≠ 0) _)
