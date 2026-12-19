-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph.graphCheck_sound
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-15T09:01:12.970343+00:00
-- url     : https://prove2.me/submissions/4dbc8f0e-46f2-490c-b83c-94110bd39fd7

import Definitions.hex_23.hex_6d.Def_HlawkaDiagonal_v1_Bounds
import Definitions.hex_9f.hex_bb.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ArithmeticGraph
import Definitions.hex_d8.hex_2d.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_HalfPowerTrace
import Definitions.hex_b1.hex_75.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_Intervals
import Definitions.hex_d0.hex_10.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_Powers
import Definitions.hex_29.hex_25.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_VaryingExponent
import Definitions.hex_ad.hex_d4.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_VaryingPowerTrace
import Definitions.hex_01.hex_0a.Def_HlawkaDiagonal_v1_IntervalPredicates
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Ring.Parity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.List.Forall2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Theorems.hex_f1.hex_fa.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_RationalInterval_contains_mul
import Theorems.hex_22.hex_d2.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_RationalPower_rootFence_sound

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval VaryingPowerTrace
private theorem even_power_bounds {a b x : ℝ} {n : ℕ} (hn : Even n)
    (hlo : a ≤ x) (hhi : x ≤ b) :
    (if a ≤ 0 ∧ 0 ≤ b then 0 else min (a ^ n) (b ^ n)) ≤ x ^ n ∧
      x ^ n ≤ max (a ^ n) (b ^ n) := by
  constructor
  · by_cases hc : a ≤ 0 ∧ 0 ≤ b
    · rw [if_pos hc]
      exact hn.pow_nonneg x
    · rw [if_neg hc]
      by_cases ha : 0 ≤ a
      · exact (min_le_left _ _).trans (pow_le_pow_left₀ ha hlo n)
      · have ha' : a ≤ 0 := (lt_of_not_ge ha).le
        have hb : b ≤ 0 := (lt_of_not_ge (fun h => hc ⟨ha', h⟩)).le
        have hp := pow_le_pow_left₀ (neg_nonneg.mpr hb) (neg_le_neg hhi) n
        have hp' : b ^ n ≤ x ^ n := by simpa only [hn.neg_pow] using hp
        exact (min_le_right _ _).trans hp'
  · by_cases hx : 0 ≤ x
    · exact (pow_le_pow_left₀ hx hhi n).trans (le_max_right _ _)
    · have hx' : x ≤ 0 := (lt_of_not_ge hx).le
      have hp := pow_le_pow_left₀ (neg_nonneg.mpr hx') (neg_le_neg hlo) n
      have hp' : x ^ n ≤ a ^ n := by simpa only [hn.neg_pow] using hp
      exact hp'.trans (le_max_left _ _)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalInterval
open HlawkaSchatten.BelowExponent.Vertex
private theorem valid_iff_cast (I : RatBounds) : Valid I ↔ (I.lo : ℝ) ≤ (I.hi : ℝ) := by
  unfold Valid
  norm_cast
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalInterval

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalInterval
open HlawkaSchatten.BelowExponent.Vertex
private theorem valid_of_contains {I : RatBounds} {x : ℝ} (hx : Contains I x) : Valid I :=
  (valid_iff_cast I).mpr (hx.1.trans hx.2)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalInterval

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval VaryingPowerTrace
private theorem natImage_sound {I : RatBounds} (hI : Valid I) {x : ℝ} (hx : Contains I x) (n : ℕ) :
    Valid (natImage I n) ∧ Contains (natImage I n) (x ^ n) := by
  have hm : Contains (natImage I n) (x ^ n) := by
    by_cases hz : n = 0
    · simp [natImage, hz, Contains, RatBounds.point]
    · by_cases he : n % 2 = 0
      · have hn : Even n := even_iff_two_dvd.mpr (Nat.dvd_of_mod_eq_zero he)
        have hp := even_power_bounds hn hx.1 hx.2
        by_cases hc : I.lo ≤ 0 ∧ 0 ≤ I.hi
        · have hr : (I.lo : ℝ) ≤ 0 ∧ 0 ≤ (I.hi : ℝ) := by exact_mod_cast hc
          simp only [if_pos hr] at hp
          simpa only [natImage, if_neg hz, if_pos he, if_pos hc,
            Contains, Rat.cast_zero, Rat.cast_max, Rat.cast_pow] using hp
        · have hr : ¬ ((I.lo : ℝ) ≤ 0 ∧ 0 ≤ (I.hi : ℝ)) := by exact_mod_cast hc
          simp only [if_neg hr] at hp
          simpa only [natImage, if_neg hz, if_pos he, if_neg hc,
            Contains, Rat.cast_min, Rat.cast_max, Rat.cast_pow] using hp
      · have hn : Odd n := Nat.not_even_iff_odd.mp (by
          intro hEven
          exact he (Nat.mod_eq_zero_of_dvd (even_iff_two_dvd.mp hEven)))
        have hp : Monotone (fun z : ℝ => z ^ n) := hn.strictMono_pow.monotone
        simpa only [natImage, if_neg hz, if_neg he, Contains, Rat.cast_pow] using
          (And.intro (hp hx.1) (hp hx.2))
  exact ⟨valid_of_contains hm, hm⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval VaryingPowerTrace
private theorem lookup_relation {α β : Type} {R : α → β → Prop} {as : List α} {bs : List β}
    (h : List.Forall₂ R as bs) {i : ℕ} {a : α} (hi : as[i]? = some a) :
    ∃ b : β, bs[i]? = some b ∧ R a b := by
  induction h generalizing i with
  | nil => simp at hi
  | @cons a₀ b₀ as bs hab htail ih =>
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
          subst a
          exact ⟨b₀, rfl, hab⟩
      | succ k =>
          simp only [List.getElem?_cons_succ] at hi
          rcases ih hi with ⟨b, hb, hr⟩
          exact ⟨b, by simpa only [List.getElem?_cons_succ] using hb, hr⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval VaryingPowerTrace
private theorem maximum_contains {I J : RatBounds} {x y : ℝ}
    (hx : Contains I x) (hy : Contains J y) : Contains (maximumBounds I J) (max x y) := by
  simpa only [Contains, maximumBounds, Rat.cast_max] using
    (And.intro (max_le_max hx.1 hy.1) (max_le_max hx.2 hy.2))
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval VaryingPowerTrace
private theorem minimum_contains {I J : RatBounds} {x y : ℝ}
    (hx : Contains I x) (hy : Contains J y) : Contains (minimumBounds I J) (min x y) := by
  simpa only [Contains, minimumBounds, Rat.cast_min] using
    (And.intro (min_le_min hx.1 hy.1) (min_le_min hx.2 hy.2))
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval VaryingPowerTrace
private theorem one_reader_sound {B : List RatBounds} {v : List ℝ}
    (hB : List.Forall₂ Contains B v) (i : ℕ) (f : RatBounds → RatBounds) (g : ℝ → ℝ)
    (hf : ∀ I x, Contains I x → Contains (f I) (g x)) {R : RatBounds}
    (hr : readOne B i f = some R) :
    ∃ y : ℝ, readOne v i g = some y ∧ Contains R y := by
  cases hi : B[i]? with
  | none => simp [readOne, hi] at hr
  | some I =>
      simp only [readOne, hi, Option.map_some, Option.some.injEq] at hr
      subst R
      rcases lookup_relation hB hi with ⟨x, hx, hc⟩
      exact ⟨g x, by simp [readOne, hx], hf I x hc⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval VaryingPowerTrace
private theorem two_reader_sound {B : List RatBounds} {v : List ℝ}
    (hB : List.Forall₂ Contains B v) (i j : ℕ) (f : RatBounds → RatBounds → RatBounds)
    (g : ℝ → ℝ → ℝ) (hf : ∀ I J x y, Contains I x → Contains J y → Contains (f I J) (g x y))
    {R : RatBounds} (hr : readTwo B i j f = some R) :
    ∃ y : ℝ, readTwo v i j g = some y ∧ Contains R y := by
  cases hi : B[i]? with
  | none => simp [readTwo, hi] at hr
  | some I =>
      cases hj : B[j]? with
      | none => simp [readTwo, hi, hj] at hr
      | some J =>
          simp [readTwo, hi, hj] at hr
          subst R
          rcases lookup_relation hB hi with ⟨x, hxi, hxc⟩
          rcases lookup_relation hB hj with ⟨y, hyj, hyc⟩
          exact ⟨g x y, by simp [readTwo, hxi, hyj], hf I J x y hxc hyc⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalInterval
open HlawkaSchatten.BelowExponent.Vertex
private theorem contains_add {I J : RatBounds} {x y : ℝ} (_hI : Valid I) (_hJ : Valid J)
    (hx : Contains I x) (hy : Contains J y) : Contains (I.add J) (x + y) := by
  change ((I.lo + J.lo : ℚ) : ℝ) ≤ x + y ∧ x + y ≤ ((I.hi + J.hi : ℚ) : ℝ)
  push_cast
  exact ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalInterval

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalInterval
open HlawkaSchatten.BelowExponent.Vertex
private theorem contains_sub {I J : RatBounds} {x y : ℝ} (_hI : Valid I) (_hJ : Valid J)
    (hx : Contains I x) (hy : Contains J y) : Contains (I.sub J) (x - y) := by
  change ((I.lo - J.hi : ℚ) : ℝ) ≤ x - y ∧ x - y ≤ ((I.hi - J.lo : ℚ) : ℝ)
  push_cast
  exact ⟨sub_le_sub hx.1 hy.2, sub_le_sub hx.2 hy.1⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalInterval

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalInterval
open HlawkaSchatten.BelowExponent.Vertex
private theorem valid_point (q : ℚ) : Valid (RatBounds.point q) := le_rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalInterval

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalInterval
open HlawkaSchatten.BelowExponent.Vertex
private theorem contains_negate {I : RatBounds} {x : ℝ} (hI : Valid I) (hx : Contains I x) :
    Contains (negate I) (-x) := by
  have hz : Contains (RatBounds.point 0) (0 : ℝ) :=
    ⟨by simp [RatBounds.point], by simp [RatBounds.point]⟩
  simpa only [negate, zero_sub] using contains_sub (valid_point 0) hI hz hx
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalInterval

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalInterval
open HlawkaSchatten.BelowExponent.Vertex
private theorem contains_positiveInverse {I : RatBounds} {x : ℝ} (_hI : Valid I) (hpos : 0 < I.lo)
    (hx : Contains I x) : 0 < x ∧ Contains (positiveInverse I) (1 / x) := by
  have hlo : (0 : ℝ) < (I.lo : ℝ) := by exact_mod_cast hpos
  have hxp : 0 < x := hlo.trans_le hx.1
  refine ⟨hxp, ?_, ?_⟩
  · change ((1 / I.hi : ℚ) : ℝ) ≤ 1 / x
    push_cast
    exact one_div_le_one_div_of_le hxp hx.2
  · change 1 / x ≤ ((1 / I.lo : ℚ) : ℝ)
    push_cast
    exact one_div_le_one_div_of_le hlo hx.1
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalInterval

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalInterval
open HlawkaSchatten.BelowExponent.Vertex
private theorem valid_positiveInverse {I : RatBounds} (hI : Valid I) (hpos : 0 < I.lo) :
    Valid (positiveInverse I) :=
  one_div_le_one_div_of_le hpos hI
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalInterval

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalInterval
open HlawkaSchatten.BelowExponent.Vertex
private theorem contains_positiveDivide {I J : RatBounds} {x y : ℝ}
    (hI : Valid I) (hJ : Valid J) (hpos : 0 < J.lo) (hx : Contains I x) (hy : Contains J y) :
    0 < y ∧ Contains (positiveDivide I J) (x / y) := by
  have hinv := contains_positiveInverse hJ hpos hy
  refine ⟨hinv.1, ?_⟩
  simpa only [positiveDivide, div_eq_mul_inv, one_div, one_mul, mul_one] using
    contains_mul hI (valid_positiveInverse hJ hpos) hx hinv.2
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalInterval

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalInterval
open HlawkaSchatten.BelowExponent.Vertex
@[simp] private theorem validCheck_eq_true (I : RatBounds) : validCheck I = true ↔ Valid I := by
  simp [validCheck, Valid]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalInterval

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalPower
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval
/-- The exponent direction reverses when the nonnegative base is below one. -/
private theorem rpow_exponent_bounds {x q lo hi : ℝ} (hx : 0 ≤ x) (hlo₀ : 0 ≤ lo)
    (hlo : lo ≤ q) (hhi : q ≤ hi) :
    (if x ≤ 1 then x ^ hi else x ^ lo) ≤ x ^ q ∧
      x ^ q ≤ (if x ≤ 1 then x ^ lo else x ^ hi) := by
  by_cases hx₁ : x ≤ 1
  · simp only [if_pos hx₁]
    exact ⟨Real.rpow_le_rpow_of_exponent_ge' hx hx₁ (hlo₀.trans hlo) hhi,
      Real.rpow_le_rpow_of_exponent_ge' hx hx₁ hlo₀ hlo⟩
  · simp only [if_neg hx₁]
    have hx' : 1 ≤ x := (lt_of_not_ge hx₁).le
    exact ⟨Real.rpow_le_rpow_of_exponent_le hx' hlo,
      Real.rpow_le_rpow_of_exponent_le hx' hhi⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalPower

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.HalfPowerTrace
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval
def dyadicExponent (h : ℕ) (ts : List (Bool × RatBounds)) : ℚ :=
  (h : ℚ) + (bitValue (ts.map Prod.fst) : ℚ) / (2 : ℚ) ^ ts.length
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.HalfPowerTrace

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.HalfPowerTrace
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval
private theorem dyadicExponent_eq_quotient (h m n : ℕ) (ts : List (Bool × RatBounds))
    (hlen : ts.length = n) (hencode : m = h * 2 ^ n + bitValue (ts.map Prod.fst)) :
    (dyadicExponent h ts : ℝ) = (m : ℝ) / (2 : ℝ) ^ n := by
  have he : (m : ℝ) = (h : ℝ) * (2 : ℝ) ^ n + (bitValue (ts.map Prod.fst) : ℝ) := by
    exact_mod_cast hencode
  simp only [dyadicExponent, Rat.cast_add, Rat.cast_natCast, Rat.cast_div, Rat.cast_pow,
    Rat.cast_ofNat, hlen]
  field_simp
  linarith only [he]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.HalfPowerTrace

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.HalfPowerTrace
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval
noncomputable def traceReal (x z : ℝ) : List (Bool × RatBounds) → ℝ
  | [] => z
  | (b, _) :: ts => traceReal x ((z * (if b then x else 1)) ^ (1 / 2 : ℝ)) ts
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.HalfPowerTrace

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.HalfPowerTrace
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval
private theorem traceCheck_domains {X I : RatBounds} {ts : List (Bool × RatBounds)}
    (h : traceCheck X I ts = true) : Valid X ∧ Valid I ∧ 0 ≤ X.lo ∧ 0 ≤ I.lo := by
  cases ts with
  | nil =>
      simp only [traceCheck, Bool.and_eq_true_iff, validCheck_eq_true, decide_eq_true_eq] at h
      exact ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩
  | cons s ts =>
      rcases s with ⟨b, J⟩
      simp only [traceCheck, Bool.and_eq_true_iff, validCheck_eq_true, decide_eq_true_eq] at h
      exact ⟨h.1.1.1, h.1.1.2, h.1.2.1, h.1.2.2⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.HalfPowerTrace

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.HalfPowerTrace
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval
private theorem traceCheck_sound {X I : RatBounds} {ts : List (Bool × RatBounds)}
    (h : traceCheck X I ts = true) {x z : ℝ} (hx : Contains X x) (hz : Contains I z) :
    Contains (traceFinish I ts) (traceReal x z ts) := by
  induction ts generalizing I z with
  | nil => exact hz
  | cons s ts ih =>
      rcases s with ⟨b, J⟩
      have hd := traceCheck_domains h
      have hpair := Bool.and_eq_true_iff.mp ((Bool.and_eq_true_iff.mp h).2)
      have hmul : Contains (if b then I.mul X else I) (z * (if b then x else 1)) := by
        cases b with
        | false => simpa using hz
        | true => exact contains_mul hd.2.1 hd.1 hz hx
      have hroot : Contains J ((z * (if b then x else 1)) ^ (1 / 2 : ℝ)) := by
        simpa only [Nat.cast_one, Nat.cast_ofNat] using
          RationalPower.rootFence_sound hpair.1 hmul
      exact ih hpair.2 hroot
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.HalfPowerTrace

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.HalfPowerTrace
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval
private theorem traceCheck_valid {X I : RatBounds} {ts : List (Bool × RatBounds)}
    (h : traceCheck X I ts = true) :
    Valid X ∧ Valid I ∧ Valid (traceFinish I ts) ∧ 0 ≤ (traceFinish I ts).lo := by
  induction ts generalizing I with
  | nil =>
      have hd := traceCheck_domains h
      exact ⟨hd.1, hd.2.1, hd.2.1, hd.2.2.2⟩
  | cons s ts ih =>
      rcases s with ⟨b, J⟩
      have hd := traceCheck_domains h
      have ht : traceCheck X J ts = true :=
        (Bool.and_eq_true_iff.mp ((Bool.and_eq_true_iff.mp h).2)).2
      have hr := ih ht
      exact ⟨hd.1, hd.2.1, hr.2.2.1, hr.2.2.2⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.HalfPowerTrace

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.HalfPowerTrace
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval
private theorem traceReal_rpow {x : ℝ} (hx : 0 ≤ x) (ts : List (Bool × RatBounds))
    (q : ℝ) (hq : 0 ≤ q) :
    traceReal x (x ^ q) ts =
      x ^ ((q + (bitValue (ts.map Prod.fst) : ℝ)) / (2 : ℝ) ^ ts.length) := by
  induction ts generalizing q with
  | nil => simp [traceReal, bitValue]
  | cons s ts ih =>
      rcases s with ⟨b, J⟩
      let bq : ℝ := if b then 1 else 0
      have hbq : 0 ≤ bq := by cases b <;> norm_num [bq]
      have hbit : (if b then x else 1) = x ^ bq := by cases b <;> simp [bq]
      have hstep : (x ^ q * (if b then x else 1)) ^ (1 / 2 : ℝ) =
          x ^ ((q + bq) / 2) := by
        rw [hbit, ← Real.rpow_add_of_nonneg hx hq hbq, ← Real.rpow_mul hx]
        congr 1
        ring
      simp only [traceReal]
      rw [hstep, ih _ (div_nonneg (add_nonneg hq hbq) (by norm_num))]
      congr 1
      cases b <;>
        simp only [bq, bitValue, List.map_cons, List.length_cons,
          Bool.false_eq_true, ite_false, ite_true, Nat.cast_add, Nat.cast_mul,
          Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, pow_succ] <;>
        field_simp <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.HalfPowerTrace

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.HalfPowerTrace
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval
private theorem traceReal_one_eq {x : ℝ} (hx : 0 ≤ x) (ts : List (Bool × RatBounds)) :
    traceReal x 1 ts = x ^ ((bitValue (ts.map Prod.fst) : ℝ) / (2 : ℝ) ^ ts.length) := by
  simpa only [Real.rpow_zero, zero_add] using traceReal_rpow hx ts 0 (by norm_num)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.HalfPowerTrace

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalInterval
open HlawkaSchatten.BelowExponent.Vertex
private theorem valid_mul {I J : RatBounds} (hI : Valid I) (hJ : Valid J) : Valid (I.mul J) := by
  have hx : Contains I (I.lo : ℝ) := ⟨le_rfl, (valid_iff_cast I).mp hI⟩
  have hy : Contains J (J.lo : ℝ) := ⟨le_rfl, (valid_iff_cast J).mp hJ⟩
  exact valid_of_contains (contains_mul hI hJ hx hy)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalInterval

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.HalfPowerTrace
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval
private theorem natPowerBounds_valid {X : RatBounds} (hX : Valid X) (h : ℕ) :
    Valid (natPowerBounds X h) := by
  induction h with
  | zero => exact valid_point 1
  | succ n ih => exact valid_mul ih hX
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.HalfPowerTrace

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.HalfPowerTrace
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval
private theorem natPowerBounds_contains {X : RatBounds} (hX : Valid X) {x : ℝ}
    (hx : Contains X x) (h : ℕ) : Contains (natPowerBounds X h) (x ^ h) := by
  induction h with
  | zero => simp [natPowerBounds, Contains, RatBounds.point]
  | succ n ih =>
      simpa only [natPowerBounds, pow_succ] using
        contains_mul (natPowerBounds_valid hX n) hX ih hx
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.HalfPowerTrace

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.HalfPowerTrace
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval
private theorem dyadicOutput_sound {X : RatBounds} (h : ℕ) {ts : List (Bool × RatBounds)}
    (ht : traceCheck X (RatBounds.point 1) ts = true) {x : ℝ} (hx : Contains X x) :
    Valid (dyadicOutput X h ts) ∧ Contains (dyadicOutput X h ts) (x ^ (dyadicExponent h ts : ℝ)) := by
  have hd := traceCheck_domains ht
  have hv := traceCheck_valid ht
  have hx₀ : 0 ≤ x := (show (0 : ℝ) ≤ (X.lo : ℝ) by exact_mod_cast hd.2.2.1).trans hx.1
  have hz : Contains (RatBounds.point 1) (1 : ℝ) := by simp [Contains, RatBounds.point]
  have hf := traceCheck_sound ht hx hz
  rw [traceReal_one_eq hx₀] at hf
  have hn := natPowerBounds_contains hd.1 hx h
  have hm := contains_mul (natPowerBounds_valid hd.1 h) hv.2.2.1 hn hf
  refine ⟨valid_mul (natPowerBounds_valid hd.1 h) hv.2.2.1, ?_⟩
  have he : (dyadicExponent h ts : ℝ) =
      (h : ℝ) + (bitValue (ts.map Prod.fst) : ℝ) / (2 : ℝ) ^ ts.length := by
    simp [dyadicExponent]
  rw [he, Real.rpow_add_of_nonneg hx₀ (Nat.cast_nonneg h)
    (div_nonneg (Nat.cast_nonneg _) (by positivity)), Real.rpow_natCast]
  exact hm
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.HalfPowerTrace

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.VaryingPowerTrace
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval HalfPowerTrace
private theorem enclosureCheck_sound {I J : RatBounds} (h : enclosureCheck I J = true)
    {x : ℝ} (hx : Contains I x) : Valid J ∧ Contains J x := by
  rcases Bool.and_eq_true_iff.mp h with ⟨hv, hd⟩
  rcases of_decide_eq_true hd with ⟨hlo, hhi⟩
  refine ⟨(validCheck_eq_true J).mp hv, ?_, ?_⟩
  · exact (show (J.lo : ℝ) ≤ (I.lo : ℝ) by exact_mod_cast hlo).trans hx.1
  · exact hx.2.trans (show (I.hi : ℝ) ≤ (J.hi : ℝ) by exact_mod_cast hhi)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.VaryingPowerTrace

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.VaryingPowerTrace
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval HalfPowerTrace
private theorem dyadicEndpointCheck_sound {x : ℚ} {m h : ℕ} {ts : List (Bool × RatBounds)} {R : RatBounds}
    (hc : dyadicEndpointCheck x m h ts R = true) :
    Valid R ∧ Contains R ((x : ℝ) ^ ((m : ℝ) / (2 : ℝ) ^ 40)) := by
  rcases Bool.and_eq_true_iff.mp hc with ⟨_hbase, hb⟩
  by_cases hone : m = 0 ∨ x = 1
  · rw [if_pos hone] at hb
    rcases of_decide_eq_true hb with ⟨_ht, _hh, rfl⟩
    refine ⟨valid_point 1, ?_⟩
    rcases hone with hm | hx1
    · simp [hm, Contains, RatBounds.point]
    · simp [hx1, Contains, RatBounds.point]
  · rw [if_neg hone] at hb
    by_cases hx0 : x = 0
    · rw [if_pos hx0] at hb
      rcases of_decide_eq_true hb with ⟨_ht, _hh, rfl⟩
      have hm : m ≠ 0 := fun hm => hone (Or.inl hm)
      have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
      have he : (m : ℝ) / (2 : ℝ) ^ 40 ≠ 0 := (div_pos hmpos (by positivity)).ne'
      refine ⟨valid_point 0, ?_⟩
      simp [hx0, Real.zero_rpow he, Contains, RatBounds.point]
    · rw [if_neg hx0] at hb
      rcases Bool.and_eq_true_iff.mp hb with ⟨hf, hd⟩
      rcases Bool.and_eq_true_iff.mp hf with ⟨ht, ho⟩
      rcases of_decide_eq_true hd with ⟨_hh, hlen, henc⟩
      have hx : Contains (RatBounds.point x) (x : ℝ) := by simp [Contains, RatBounds.point]
      have hs := dyadicOutput_sound h ht hx
      have he := dyadicExponent_eq_quotient h m 40 ts hlen henc
      rw [he] at hs
      exact enclosureCheck_sound ho hs.2
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.VaryingPowerTrace

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.VaryingPowerTrace
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval HalfPowerTrace
private theorem fixedPowerCheck_exponents {x q : ℚ} {W : FixedPowerWitness}
    (h : fixedPowerCheck x q W = true) :
    0 ≤ x ∧ 0 ≤ q ∧ (W.lowerNumerator : ℚ) / (2 : ℚ) ^ 40 ≤ q ∧
      q ≤ (W.upperNumerator : ℚ) / (2 : ℚ) ^ 40 := by
  rcases Bool.and_eq_true_iff.mp h with ⟨he, hd⟩
  have hleft := (Bool.and_eq_true_iff.mp he).1
  have hx : 0 ≤ x := of_decide_eq_true ((Bool.and_eq_true_iff.mp
    ((Bool.and_eq_true_iff.mp hleft).1)).2)
  rcases of_decide_eq_true hd with ⟨hq, hlo, _hfloor, hhi, _hceil⟩
  exact ⟨hx, hq, hlo, hhi⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.VaryingPowerTrace

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.VaryingPowerTrace
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval HalfPowerTrace
private theorem fixedPowerCheck_sound {x q : ℚ} {W : FixedPowerWitness}
    (h : fixedPowerCheck x q W = true) :
    Valid (fixedPowerOutput x W) ∧ Contains (fixedPowerOutput x W) ((x : ℝ) ^ (q : ℝ)) := by
  have hd := fixedPowerCheck_exponents h
  have hpair := Bool.and_eq_true_iff.mp ((Bool.and_eq_true_iff.mp h).1)
  have hL := dyadicEndpointCheck_sound hpair.1
  have hU := dyadicEndpointCheck_sound hpair.2
  have hx₀ : (0 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hd.1
  have ha : (0 : ℝ) ≤ (W.lowerNumerator : ℝ) / (2 : ℝ) ^ 40 := by positivity
  have hlow : (W.lowerNumerator : ℝ) / (2 : ℝ) ^ 40 ≤ (q : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat] using
      (Rat.cast_mono (K := ℝ) hd.2.2.1)
  have hhigh : (q : ℝ) ≤ (W.upperNumerator : ℝ) / (2 : ℝ) ^ 40 := by
    simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat] using
      (Rat.cast_mono (K := ℝ) hd.2.2.2)
  have hp := RationalPower.rpow_exponent_bounds hx₀ ha hlow hhigh
  have hc : Contains (fixedPowerOutput x W) ((x : ℝ) ^ (q : ℝ)) := by
    by_cases hx1 : x ≤ 1
    · have hr : (x : ℝ) ≤ 1 := by exact_mod_cast hx1
      simp only [if_pos hr] at hp
      rw [fixedPowerOutput, if_pos hx1]
      exact ⟨hU.2.1.trans hp.1, hp.2.trans hL.2.2⟩
    · have hr : ¬ (x : ℝ) ≤ 1 := by exact_mod_cast hx1
      simp only [if_neg hr] at hp
      rw [fixedPowerOutput, if_neg hx1]
      exact ⟨hL.2.1.trans hp.1, hp.2.trans hU.2.2⟩
  exact ⟨valid_of_contains hc, hc⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.VaryingPowerTrace

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.VaryingPowerTrace
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval HalfPowerTrace
private theorem positivePowerCheck_domains {X Q : RatBounds}
    {P : FixedPowerWitness × FixedPowerWitness} (h : positivePowerCheck X Q P = true) :
    Valid X ∧ Valid Q ∧ 0 ≤ X.lo ∧ 0 ≤ Q.lo := by
  have hd := (Bool.and_eq_true_iff.mp h).1
  simp only [Bool.and_eq_true_iff, validCheck_eq_true, decide_eq_true_eq] at hd
  exact ⟨hd.1.1, hd.1.2, hd.2.1, hd.2.2⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.VaryingPowerTrace

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.VaryingPowerTrace
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval HalfPowerTrace
private theorem positivePowerCheck_sound {X Q : RatBounds} {P : FixedPowerWitness × FixedPowerWitness}
    (h : positivePowerCheck X Q P = true) {x q : ℝ} (hx : Contains X x) (hq : Contains Q q) :
    Valid (positivePowerOutput X Q P) ∧ Contains (positivePowerOutput X Q P) (x ^ q) := by
  have hd := positivePowerCheck_domains h
  have hp := Bool.and_eq_true_iff.mp ((Bool.and_eq_true_iff.mp h).2)
  have hL := fixedPowerCheck_sound hp.1
  have hU := fixedPowerCheck_sound hp.2
  have hXlo : (0 : ℝ) ≤ (X.lo : ℝ) := by exact_mod_cast hd.2.2.1
  have hx₀ : 0 ≤ x := hXlo.trans hx.1
  have hQlo : (0 : ℝ) ≤ (Q.lo : ℝ) := by exact_mod_cast hd.2.2.2
  have hq₀ : 0 ≤ q := hQlo.trans hq.1
  have hXhi : (0 : ℝ) ≤ (X.hi : ℝ) := hx₀.trans hx.2
  have hlow := RationalPower.rpow_exponent_bounds hXlo hQlo hq.1 hq.2
  have hhigh := RationalPower.rpow_exponent_bounds hXhi hQlo hq.1 hq.2
  have hl : (X.lo : ℝ) ^ (lowerEndpointExponent X Q : ℝ) ≤ (X.lo : ℝ) ^ q := by
    by_cases h1 : X.lo ≤ 1
    · have hr : (X.lo : ℝ) ≤ 1 := by exact_mod_cast h1
      simpa only [lowerEndpointExponent, if_pos h1, if_pos hr] using hlow.1
    · have hr : ¬ (X.lo : ℝ) ≤ 1 := by exact_mod_cast h1
      simpa only [lowerEndpointExponent, if_neg h1, if_neg hr] using hlow.1
  have hu : (X.hi : ℝ) ^ q ≤ (X.hi : ℝ) ^ (upperEndpointExponent X Q : ℝ) := by
    by_cases h1 : X.hi ≤ 1
    · have hr : (X.hi : ℝ) ≤ 1 := by exact_mod_cast h1
      simpa only [upperEndpointExponent, if_pos h1, if_pos hr] using hhigh.2
    · have hr : ¬ (X.hi : ℝ) ≤ 1 := by exact_mod_cast h1
      simpa only [upperEndpointExponent, if_neg h1, if_neg hr] using hhigh.2
  have hc : Contains (positivePowerOutput X Q P) (x ^ q) :=
    ⟨hL.2.1.trans (hl.trans (Real.rpow_le_rpow hXlo hx.1 hq₀)),
      (Real.rpow_le_rpow hx₀ hx.2 hq₀).trans (hu.trans hU.2.2)⟩
  exact ⟨valid_of_contains hc, hc⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.VaryingPowerTrace

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.VaryingPowerTrace
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval HalfPowerTrace
private theorem contains_joined_left {A B : RatBounds} {x : ℝ} (h : Contains A x) :
    Contains (RationalPower.joined A B) x := by
  change ((min A.lo B.lo : ℚ) : ℝ) ≤ x ∧ x ≤ ((max A.hi B.hi : ℚ) : ℝ)
  rw [Rat.cast_min, Rat.cast_max]
  exact ⟨(min_le_left _ _).trans h.1, h.2.trans (le_max_left _ _)⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.VaryingPowerTrace

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.VaryingPowerTrace
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval HalfPowerTrace
private theorem contains_joined_right {A B : RatBounds} {x : ℝ} (h : Contains B x) :
    Contains (RationalPower.joined A B) x := by
  change ((min A.lo B.lo : ℚ) : ℝ) ≤ x ∧ x ≤ ((max A.hi B.hi : ℚ) : ℝ)
  rw [Rat.cast_min, Rat.cast_max]
  exact ⟨(min_le_right _ _).trans h.1, h.2.trans (le_max_right _ _)⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.VaryingPowerTrace

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.VaryingPowerTrace
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval HalfPowerTrace
private theorem signedPowerCheck_sound {X Q : RatBounds} {P N : FixedPowerWitness × FixedPowerWitness}
    (h : signedPowerCheck X Q P N = true) {x q : ℝ} (hx : Contains X x) (hq : Contains Q q) :
    Valid (signedPowerOutput X Q P N) ∧ Contains (signedPowerOutput X Q P N) (x ^ q) := by
  rcases Bool.and_eq_true_iff.mp h with ⟨hbase, hb⟩
  have hQ : Valid Q := (validCheck_eq_true Q).mp ((Bool.and_eq_true_iff.mp hbase).2)
  by_cases hp : 0 ≤ Q.lo
  · rw [if_pos hp] at hb
    simpa only [signedPowerOutput, if_pos hp] using positivePowerCheck_sound hb hx hq
  · rw [if_neg hp] at hb
    rcases Bool.and_eq_true_iff.mp hb with ⟨hX, hc⟩
    have hxpos : 0 < x :=
      (show (0 : ℝ) < (X.lo : ℝ) by exact_mod_cast of_decide_eq_true hX).trans_le hx.1
    by_cases hn : Q.hi ≤ 0
    · rw [if_pos hn] at hc
      rcases Bool.and_eq_true_iff.mp hc with ⟨hN, hpos⟩
      have hneg := positivePowerCheck_sound hN hx (contains_negate hQ hq)
      have hi := contains_positiveInverse hneg.1 (of_decide_eq_true hpos) hneg.2
      have hmem : Contains (signedPowerOutput X Q P N) (x ^ q) := by
        rw [signedPowerOutput, if_neg hp, if_pos hn]
        simpa only [Real.rpow_neg hxpos.le, one_div, inv_inv] using hi.2
      exact ⟨valid_of_contains hmem, hmem⟩
    · rw [if_neg hn] at hc
      rcases Bool.and_eq_true_iff.mp hc with ⟨hpair, hpos⟩
      rcases Bool.and_eq_true_iff.mp hpair with ⟨hP, hN⟩
      have hmem : Contains (signedPowerOutput X Q P N) (x ^ q) := by
        rw [signedPowerOutput, if_neg hp, if_neg hn]
        by_cases hqpos : 0 ≤ q
        · have hqP : Contains (⟨0, Q.hi⟩ : RatBounds) q := by
            exact ⟨by simpa only [Rat.cast_zero] using hqpos, hq.2⟩
          exact contains_joined_left (positivePowerCheck_sound hP hx hqP).2
        · have hqN : Contains (⟨0, -Q.lo⟩ : RatBounds) (-q) := by
            constructor
            · simpa only [Rat.cast_zero] using (show (0 : ℝ) ≤ -q by linarith only [hqpos])
            · change -q ≤ ((-Q.lo : ℚ) : ℝ)
              push_cast
              linarith only [hq.1]
          have hneg := positivePowerCheck_sound hN hx hqN
          have hi := contains_positiveInverse hneg.1 (of_decide_eq_true hpos) hneg.2
          apply contains_joined_right
          simpa only [Real.rpow_neg hxpos.le, one_div, inv_inv] using hi.2
      exact ⟨valid_of_contains hmem, hmem⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.VaryingPowerTrace

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval VaryingPowerTrace
private theorem primitive_sound {I B : List RatBounds} {x v : List ℝ}
    (hI : List.Forall₂ Contains I x) (hB : List.Forall₂ Contains B v)
    (op : Operation) (candidate : RatBounds) {R : RatBounds}
    (hr : primitiveBounds I B op candidate = some R) :
    ∃ y : ℝ, evalNode x B v op = some y ∧ Contains R y := by
  cases op with
  | input i =>
      exact lookup_relation hI hr
  | rational q =>
      simp only [primitiveBounds, Option.some.injEq] at hr
      subst R
      exact ⟨(q : ℝ), rfl, by simp [Contains, RatBounds.point]⟩
  | endpoint i upper =>
      cases hi : B[i]? with
      | none => simp [primitiveBounds, readOne, hi] at hr
      | some J =>
          simp only [primitiveBounds, readOne, hi, Option.map_some, Option.some.injEq] at hr
          subst R
          rcases lookup_relation hB hi with ⟨y, hy, _hc⟩
          exact ⟨((if upper then J.hi else J.lo : ℚ) : ℝ),
            by simp [evalNode, hi, hy], by simp [Contains, RatBounds.point]⟩
  | copy i =>
      exact lookup_relation hB hr
  | add i j =>
      exact two_reader_sound hB i j RatBounds.add (fun a b => a + b)
        (fun _ _ _ _ ha hb => contains_add (valid_of_contains ha) (valid_of_contains hb) ha hb) hr
  | sub i j =>
      exact two_reader_sound hB i j RatBounds.sub (fun a b => a - b)
        (fun _ _ _ _ ha hb => contains_sub (valid_of_contains ha) (valid_of_contains hb) ha hb) hr
  | mul i j =>
      exact two_reader_sound hB i j RatBounds.mul (fun a b => a * b)
        (fun _ _ _ _ ha hb => contains_mul (valid_of_contains ha) (valid_of_contains hb) ha hb) hr
  | negate i =>
      exact one_reader_sound hB i negate (fun a => -a)
        (fun _ _ ha => contains_negate (valid_of_contains ha) ha) hr
  | square i =>
      exact one_reader_sound hB i (fun A => natImage A 2) (fun a => a ^ (2 : ℕ))
        (fun _ _ ha => (natImage_sound (valid_of_contains ha) ha 2).2) hr
  | natPower i m =>
      by_cases hm : m ≤ 16
      · simp only [primitiveBounds, if_pos hm] at hr
        exact one_reader_sound hB i (fun A => natImage A m) (fun a => a ^ m)
          (fun _ _ ha => (natImage_sound (valid_of_contains ha) ha m).2) hr
      · simp [primitiveBounds, hm] at hr
  | maximum i j =>
      exact two_reader_sound hB i j maximumBounds max (fun _ _ _ _ ha hb => maximum_contains ha hb) hr
  | minimum i j =>
      exact two_reader_sound hB i j minimumBounds min (fun _ _ _ _ ha hb => minimum_contains ha hb) hr
  | divide i j =>
      cases hi : B[i]? with
      | none => simp [primitiveBounds, hi] at hr
      | some A =>
          cases hj : B[j]? with
          | none => simp [primitiveBounds, hi, hj] at hr
          | some C =>
              by_cases hp : 0 < C.lo
              · simp [primitiveBounds, hi, hj, hp] at hr
                subst R
                rcases lookup_relation hB hi with ⟨a, hai, ha⟩
                rcases lookup_relation hB hj with ⟨b, hbj, hb⟩
                exact ⟨a / b, by simp [evalNode, readTwo, hai, hbj],
                  (contains_positiveDivide (valid_of_contains ha) (valid_of_contains hb) hp ha hb).2⟩
              · simp [primitiveBounds, hi, hj, hp] at hr
  | rootHalf i =>
      cases hi : B[i]? with
      | none => simp [primitiveBounds, hi] at hr
      | some A =>
          by_cases hp : RationalPower.rootFence A 1 2 candidate.lo candidate.hi = true
          · simp [primitiveBounds, hi, hp] at hr
            subst R
            rcases lookup_relation hB hi with ⟨a, hai, ha⟩
            refine ⟨a ^ (1 / 2 : ℝ), by simp [evalNode, readOne, hai], ?_⟩
            simpa only [Nat.cast_one, Nat.cast_ofNat] using RationalPower.rootFence_sound hp ha
          · simp [primitiveBounds, hi, hp] at hr
  | realPower i j P N =>
      cases hi : B[i]? with
      | none => simp [primitiveBounds, hi] at hr
      | some A =>
          cases hj : B[j]? with
          | none => simp [primitiveBounds, hi, hj] at hr
          | some Q =>
              by_cases hp : signedPowerCheck A Q P N = true
              · simp [primitiveBounds, hi, hj, hp] at hr
                subst R
                rcases lookup_relation hB hi with ⟨a, hai, ha⟩
                rcases lookup_relation hB hj with ⟨q, hqj, hq⟩
                exact ⟨a ^ q, by simp [evalNode, readTwo, hai, hqj],
                  (signedPowerCheck_sound hp ha hq).2⟩
              · simp [primitiveBounds, hi, hj, hp] at hr
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval VaryingPowerTrace
private theorem nodeCheck_sound {I B : List RatBounds} {x v : List ℝ} {node : Node}
    (hI : List.Forall₂ Contains I x) (hB : List.Forall₂ Contains B v)
    (h : nodeCheck I B node = true) :
    ∃ y : ℝ, evalNode x B v node.operation = some y ∧ Valid node.bounds ∧ Contains node.bounds y := by
  have hc := (Bool.and_eq_true_iff.mp h).2
  cases hr : primitiveBounds I B node.operation node.bounds with
  | none => simp [nodeCheck, hr] at h
  | some R =>
      have he : enclosureCheck R node.bounds = true := by simpa only [hr] using hc
      rcases primitive_sound hI hB node.operation node.bounds hr with ⟨y, hy, hR⟩
      have hj := enclosureCheck_sound he hR
      exact ⟨y, hy, hj.1, hj.2⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval VaryingPowerTrace
private theorem append_relation_one {I : List RatBounds} {v : List ℝ}
    (h : List.Forall₂ Contains I v) {J : RatBounds} {y : ℝ} (hy : Contains J y) :
    List.Forall₂ Contains (I ++ [J]) (v ++ [y]) := by
  induction h with
  | nil => exact List.Forall₂.cons hy List.Forall₂.nil
  | cons hab ht ih => exact List.Forall₂.cons hab ih
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval VaryingPowerTrace
private theorem checkFrom_sound {I B : List RatBounds} {x v : List ℝ} {nodes : List Node}
    (hI : List.Forall₂ Contains I x) (hB : List.Forall₂ Contains B v)
    (h : checkFrom I B nodes = true) :
    ∃ ys : List ℝ, evalFrom x B v nodes = some ys ∧
      List.Forall₂ Contains (B ++ nodes.map Node.bounds) ys := by
  induction nodes generalizing B v with
  | nil => exact ⟨v, rfl, by simpa using hB⟩
  | cons node ns ih =>
      rcases Bool.and_eq_true_iff.mp h with ⟨hc, ht⟩
      rcases nodeCheck_sound hI hB hc with ⟨y, hy, _hvalid, hmem⟩
      rcases ih (append_relation_one hB hmem) ht with ⟨ys, heval, hrel⟩
      refine ⟨ys, ?_, ?_⟩
      · simpa [evalFrom, hy] using heval
      · simpa only [List.map_cons, List.append_assoc, List.singleton_append] using hrel
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval VaryingPowerTrace
private theorem relation_of_bounds_map {nodes : List Node} {ys : List ℝ}
    (h : List.Forall₂ Contains (nodes.map Node.bounds) ys) :
    List.Forall₂ (fun node y => Contains node.bounds y) nodes ys := by
  induction nodes generalizing ys with
  | nil => cases h; exact List.Forall₂.nil
  | cons node ns ih =>
      cases h with
      | cons hc ht => exact List.Forall₂.cons hc (ih ht)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph

open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph
open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.HalfPowerTrace
open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalInterval
open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalPower
open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.VaryingPowerTrace
open HlawkaDiagonal_v1.HlawkaSchatten.BelowExponent.Vertex
theorem solution {I : List RatBounds} {x : List ℝ} {nodes : List Node}
    {guards : List NamedGuard} (hI : List.Forall₂ Contains I x) (h : graphCheck I nodes guards = true) :
    ∃ ys : List ℝ, evalGraph x nodes = some ys ∧
      List.Forall₂ (fun node y => Contains node.bounds y) nodes ys ∧
      ∀ g ∈ guards, ∃ y : ℝ, ys[g.node]? = some y ∧ guardHolds g.label y := by
  rcases Bool.and_eq_true_iff.mp h with ⟨hprefix, hguards⟩
  have ht := (Bool.and_eq_true_iff.mp hprefix).2
  rcases checkFrom_sound hI List.Forall₂.nil ht with ⟨ys, heval, hrel⟩
  have hrel' : List.Forall₂ Contains (nodes.map Node.bounds) ys := by simpa using hrel
  refine ⟨ys, heval, relation_of_bounds_map hrel', ?_⟩
  intro g hg
  have hguard : checkGuard (nodes.map Node.bounds) g = true := (List.all_eq_true.mp hguards) g hg
  cases hi : (nodes.map Node.bounds)[g.node]? with
  | none => simp [checkGuard, hi] at hguard
  | some J =>
      have hp : (validCheck J && decide (if guardStrict g.label then 0 < J.lo else 0 ≤ J.lo : Prop)) = true := by
        simpa [checkGuard, hi] using hguard
      have hs : (if guardStrict g.label then 0 < J.lo else 0 ≤ J.lo : Prop) :=
        of_decide_eq_true ((Bool.and_eq_true_iff.mp hp).2)
      rcases lookup_relation hrel' hi with ⟨y, hy, hmem⟩
      refine ⟨y, hy, ?_⟩
      cases hstrict : guardStrict g.label with
      | false =>
          simp only [hstrict, Bool.false_eq_true, ite_false] at hs
          have hz : 0 ≤ y := (show (0 : ℝ) ≤ (J.lo : ℝ) by exact_mod_cast hs).trans hmem.1
          simpa only [guardHolds, hstrict, Bool.false_eq_true, ite_false] using hz
      | true =>
          simp only [hstrict, ite_true] at hs
          have hz : 0 < y := (show (0 : ℝ) < (J.lo : ℝ) by exact_mod_cast hs).trans_le hmem.1
          simpa only [guardHolds, hstrict, ite_true] using hz
