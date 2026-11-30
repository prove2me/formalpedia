-- Prove2me | solution 1 for LL_Feed1122DecompJ1235Split.leaf_recip_lt_one
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-27T21:35:49.279709+00:00
-- url     : https://prove2.me/submissions/d1c98f9f-b897-4a78-a758-e5310c127f97

import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Definitions.hex_c3.hex_6a.Def_LL_Feed1122DecompJ1235Split_candidates
import Mathlib.Tactic.IntervalCases
import Definitions.hex_dd.hex_7e.Def_Erdos273_reciprocal_certificate
import Theorems.hex_71.hex_0e.Thm_Erdos273_reciprocal_prefixes_01
import Theorems.hex_e5.hex_d3.Thm_Erdos273_reciprocal_prefixes_02
import Theorems.hex_7f.hex_60.Thm_Erdos273_reciprocal_prefixes_03
import Theorems.hex_d3.hex_4d.Thm_Erdos273_reciprocal_prefixes_04
import Theorems.hex_53.hex_17.Thm_Erdos273_reciprocal_prefixes_05
import Theorems.hex_ce.hex_e5.Thm_Erdos273_reciprocal_prefixes_06
import Theorems.hex_fb.hex_58.Thm_Erdos273_reciprocal_prefixes_07
import Theorems.hex_9a.hex_01.Thm_Erdos273_reciprocal_prefixes_08
import Theorems.hex_99.hex_60.Thm_Erdos273_reciprocal_prefixes_09
import Theorems.hex_5d.hex_e3.Thm_Erdos273_reciprocal_prefixes_10
import Theorems.hex_26.hex_15.Thm_Erdos273_reciprocal_prefixes_11

open scoped BigOperators
open LL_Feed1122DecompJ1235Split (candidates)

set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Erdos273

private def rho (n : Nat) : ℚ :=
  ∑ d ∈ n.divisors, (1 : ℚ) / d

private def weight (d : Nat) : ℚ :=
  if (2 * d + 1).Prime ∧ 2 ≤ d then (1 : ℚ) / d else 0

private def score (n : Nat) : ℚ :=
  ∑ d ∈ n.divisors, weight d

private theorem weight_nonneg (d : Nat) : 0 ≤ weight d := by
  unfold weight
  split
  · exact div_nonneg zero_le_one (by exact_mod_cast Nat.zero_le d)
  · exact le_rfl

private theorem weight_le (d : Nat) : weight d ≤ (1 : ℚ) / d := by
  unfold weight
  split
  · exact le_rfl
  · exact div_nonneg zero_le_one (by exact_mod_cast Nat.zero_le d)

private theorem rho_nonneg (n : Nat) : 0 ≤ rho n := by
  apply Finset.sum_nonneg
  intro d hd
  exact div_nonneg zero_le_one (by exact_mod_cast Nat.zero_le d)

private theorem score_le_rho_sub_one {n : Nat} (hn : 0 < n) :
    score n ≤ rho n - 1 := by
  have h1 : 1 ∈ n.divisors := Nat.one_mem_divisors.mpr hn.ne'
  have hscore := Finset.sum_erase_add _ weight h1
  have hrho := Finset.sum_erase_add _ (fun d : Nat => (1 : ℚ) / d) h1
  have hle : (∑ d ∈ n.divisors.erase 1, weight d) ≤
      ∑ d ∈ n.divisors.erase 1, (1 : ℚ) / d :=
    Finset.sum_le_sum fun d _ => weight_le d
  unfold score rho
  rw [show weight 1 = 0 by simp [weight], add_zero] at hscore
  rw [show (1 : ℚ) / ((1 : ℕ) : ℚ) = 1 by norm_num] at hrho
  linarith only [hle, hscore, hrho]

/-- Split the divisors of p*n into old divisors and p times old divisors. -/
private theorem divisor_sum_le {p n : Nat} (hp : p.Prime) (hn : 0 < n)
    (w : Nat → ℚ) (hw : ∀ d, 0 ≤ w d) :
    (∑ d ∈ (p * n).divisors, w d) ≤
      (∑ d ∈ n.divisors, w d) + ∑ d ∈ n.divisors, w (p * d) := by
  let t := n.divisors.image (p * ·)
  have hsub : (p * n).divisors ⊆ n.divisors ∪ t := by
    intro d hd
    have hdiv := Nat.dvd_of_mem_divisors hd
    rw [Finset.mem_union]
    by_cases hpd : p ∣ d
    · rcases hpd with ⟨a, rfl⟩
      exact Or.inr (Finset.mem_image.mpr
        ⟨a, Nat.mem_divisors.mpr ⟨(Nat.mul_dvd_mul_iff_left hp.pos).mp hdiv, hn.ne'⟩, rfl⟩)
    · exact Or.inl (Nat.mem_divisors.mpr
        ⟨(hp.coprime_iff_not_dvd.mpr hpd).symm.dvd_of_dvd_mul_left hdiv, hn.ne'⟩)
  calc
    _ ≤ ∑ d ∈ n.divisors ∪ t, w d :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => hw d)
    _ ≤ (∑ d ∈ n.divisors, w d) + ∑ d ∈ t, w d := by
      have he := Finset.sum_union_inter (s₁ := n.divisors) (s₂ := t) (f := w)
      have hnon : 0 ≤ ∑ d ∈ n.divisors ∩ t, w d :=
        Finset.sum_nonneg (fun d _ => hw d)
      linarith
    _ = _ := by
      rw [Finset.sum_image]
      intro a _ b _ hab
      exact Nat.eq_of_mul_eq_mul_left hp.pos hab

private theorem weighted_tail_le {p n : Nat} (hp : 29 ≤ p) :
    (∑ d ∈ n.divisors, (1 : ℚ) / (p * d : Nat)) ≤ rho n / 29 := by
  have hpc : (29 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
  have h29 : (0 : ℚ) < 29 := by norm_num
  have hInv : (1 : ℚ) / p ≤ 1 / 29 := by
    exact div_le_div_of_nonneg_left zero_le_one h29 hpc
  calc
    _ = ((1 : ℚ) / p) * rho n := by
      simp only [rho, Finset.mul_sum, Nat.cast_mul, one_div_mul_one_div]
    _ ≤ (1 / 29 : ℚ) * rho n := mul_le_mul_of_nonneg_right hInv (rho_nonneg n)
    _ = _ := by ring

private theorem one_prime_bounds {p n : Nat}
    (hp : p.Prime) (hlarge : 29 ≤ p) (hn : 0 < n) :
    rho (p * n) ≤ rho n * (30 / 29) ∧
    score (p * n) ≤ score n + rho n / 29 := by
  have hb := weighted_tail_le (n := n) hlarge
  constructor
  · have h := divisor_sum_le hp hn (fun d => (1 : ℚ) / d) (fun d => div_nonneg zero_le_one (by exact_mod_cast Nat.zero_le d))
    change rho (p * n) ≤ rho n + _ at h
    linarith
  · have h := divisor_sum_le hp hn weight weight_nonneg
    change score (p * n) ≤ score n + _ at h
    have ht : (∑ d ∈ n.divisors, weight (p * d)) ≤
        ∑ d ∈ n.divisors, (1 : ℚ) / (p * d : Nat) :=
      Finset.sum_le_sum (fun d _ => weight_le (p * d))
    linarith

private theorem product_pos_of_primes (ps : List Nat) (hps : ∀ p ∈ ps, Nat.Prime p) :
    0 < ps.prod := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [List.prod_cons]
    exact Nat.mul_pos (hps p (by simp)).pos (ih (fun x hx => hps x (by simp [hx])))

private theorem rough_bounds (ps : List Nat) (m : Nat) (hm : 0 < m)
    (hps : ∀ p ∈ ps, Nat.Prime p ∧ 29 ≤ p) :
    rho (ps.prod * m) ≤ rho m * ((30 / 29 : ℚ) ^ ps.length) ∧
    score (ps.prod * m) ≤ score m + rho m * (((30 / 29 : ℚ) ^ ps.length) - 1) := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have hp := hps p (by simp)
    have hrest : ∀ q ∈ ps, Nat.Prime q ∧ 29 ≤ q :=
      fun q hq => hps q (by simp [hq])
    obtain ⟨hr, hf⟩ := ih hrest
    have hpos := Nat.mul_pos (product_pos_of_primes ps (fun q hq => (hrest q hq).1)) hm
    obtain ⟨hr', hf'⟩ := one_prime_bounds hp.1 hp.2 hpos
    have h1 := mul_le_mul_of_nonneg_right hr (show (0 : ℚ) ≤ 30 / 29 by norm_num)
    have h2 := div_le_div_of_nonneg_right hr (show (0 : ℚ) ≤ 29 by norm_num)
    simp only [List.prod_cons, List.length_cons, mul_assoc, pow_succ]
    constructor <;> linarith

private theorem pow_le_prod (ps : List Nat) (hps : ∀ p ∈ ps, 29 ≤ p) :
    29 ^ ps.length ≤ ps.prod := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.prod_cons, List.length_cons, pow_succ']
    exact Nat.mul_le_mul (hps p (by simp)) (ih (fun q hq => hps q (by simp [hq])))

private theorem length_le_maxDepth (ps : List Nat) (hu : ps.prod < bound)
    (hps : ∀ p ∈ ps, 29 ≤ p) :
    ps.length ≤ maxDepth ps.prod := by
  have hpow := pow_le_prod ps hps
  have h4 : ps.length ≤ 4 := by
    by_contra! h
    have hh := Nat.pow_le_pow_right (by decide : 0 < 29) (show 5 ≤ ps.length by omega)
    change ps.prod < 4000000 at hu
    norm_num at hh
    omega
  unfold maxDepth
  split <;> rename_i hpow4
  · exact h4
  · have h3 : ps.length ≤ 3 := by
      by_contra! h
      exact hpow4 (le_trans (Nat.pow_le_pow_right (by decide : 0 < 29)
        (show 4 ≤ ps.length by omega)) hpow)
    split <;> rename_i hpow3
    · exact h3
    · have h2 : ps.length ≤ 2 := by
        by_contra! h
        exact hpow3 (le_trans (Nat.pow_le_pow_right (by decide : 0 < 29)
          (show 3 ≤ ps.length by omega)) hpow)
      split <;> rename_i hpow2
      · exact h2
      · have h1 : ps.length ≤ 1 := by
          by_contra! h
          exact hpow2 (le_trans (Nat.pow_le_pow_right (by decide : 0 < 29)
            (show 2 ≤ ps.length by omega)) hpow)
        split <;> rename_i hpow1
        · exact h1
        · by_contra! h
          exact hpow1 (le_trans (Nat.pow_le_pow_right (by decide : 0 < 29)
            (show 1 ≤ ps.length by omega)) hpow)

private theorem depth_mono {u v : Nat} (h : u ≤ v) : maxDepth u ≤ maxDepth v := by
  unfold maxDepth
  repeat' first | omega | split

private def Covers (n : Nat) (ds : List Nat) : Prop :=
  ∀ d : Nat, d ∣ n → d ∈ ds

private theorem covers_one : Covers 1 [1] := by
  intro d hd
  simpa using Nat.dvd_one.mp hd

private theorem products_cover {n m : Nat} {xs ys : List Nat}
    (hx : Covers n xs) (hy : Covers m ys) : Covers (n * m) (products xs ys) := by
  intro d hd
  obtain ⟨a, b, ha, hb, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  exact List.mem_flatMap.mpr ⟨a, hx a ha, List.mem_map.mpr ⟨b, hy b hb, rfl⟩⟩

private theorem powerDivisors_cover {p e : Nat} (hp : p.Prime) :
    Covers (p^e) (powerDivisors p e) := by
  intro d hd
  obtain ⟨i, hi, rfl⟩ := Nat.dvd_prime_pow hp |>.mp hd
  exact List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩

private theorem extend_cover {m p e : Nat} {ds : List Nat} (hp : p.Prime)
    (hc : Covers m ds) : Covers (m * p^e) (extend ds p e) := by
  by_cases he : e = 0
  · simpa [extend, he] using hc
  · rw [extend, if_neg he]
    exact products_cover hc (powerDivisors_cover hp)

private theorem divisorsSmall_cover {n : Nat} (hn : 0 < n) :
    Covers n (divisorsSmall n) := by
  intro d hd
  have hd0 : 0 < d := by
    by_contra! hz
    have : d = 0 := by omega
    subst d
    simp [hn.ne'] at hd
  let c := n / d
  have hp : d * c = n := Nat.mul_div_cancel' hd
  have hc0 : 0 < c := Nat.pos_of_ne_zero (fun hc => by
    rw [hc, mul_zero] at hp
    exact hn.ne' hp.symm)
  have hrange (x : Nat) (hx : 0 < x) (hb : x ≤ n.sqrt) :
      x ∈ List.range' 1 n.sqrt :=
    List.mem_range'.mpr ⟨x - 1, by omega, by simp; omega⟩
  by_cases hsmall : d ≤ n.sqrt
  · refine List.mem_flatMap.mpr ⟨d, hrange d hd0 hsmall, ?_⟩
    simp only [if_pos (Nat.mod_eq_zero_of_dvd hd)]
    split <;> simp
  · have hnd : n < d*d := Nat.sqrt_lt.mp (Nat.lt_of_not_ge hsmall)
    have hcd : c ≤ d := by
      by_contra! hh
      have hm : d*d ≤ d*c := Nat.mul_le_mul_left d (Nat.le_of_lt hh)
      omega
    have hcs : c ≤ n.sqrt := Nat.le_sqrt.mpr (by
      have hh := Nat.mul_le_mul_right c hcd
      omega)
    have hcn : c ∣ n := ⟨d, by simpa [Nat.mul_comm] using hp.symm⟩
    have hdiv : n / c = d := by
      rw [← hp]
      exact Nat.mul_div_cancel d hc0
    refine List.mem_flatMap.mpr ⟨c, hrange c hc0 hcs, ?_⟩
    simp [Nat.mod_eq_zero_of_dvd hcn, hdiv]
    split <;> simp_all

private theorem trial_of_prime {n : Nat} (hp : n.Prime) (j k : Nat) (hj : 2 ≤ j) :
    passesTrial n j k = true := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    rw [passesTrial]
    split
    · rfl
    · rename_i h
      have hjn : j < n := by nlinarith [Nat.le_of_not_gt h]
      have hd := (Nat.prime_def_lt'.mp hp).2 j hj hjn
      have hm : n % j ≠ 0 := mt Nat.dvd_of_mod_eq_zero hd
      simp [hm, ih (j + 2) (by omega)]


private theorem coprime_prime_product {n : Nat} {xs : List Nat} (hp : n.Prime)
    (h : ∀ x ∈ xs, 0 < x ∧ x < n) : n.gcd xs.prod = 1 := by
  apply hp.coprime_iff_not_dvd.mpr
  induction xs with
  | nil => simpa using hp.not_dvd_one
  | cons x xs ih =>
    rw [List.prod_cons, hp.dvd_mul, not_or]
    have hh := h x (by simp)
    exact ⟨fun hd => Nat.not_le_of_gt hh.2 (Nat.le_of_dvd hh.1 hd),
      ih (fun y hy => h y (by simp [hy]))⟩

private theorem soundProduct23 {n : Nat} (hp : n.Prime) (h : 23 < n) :
    Nat.gcd n trialProduct23 = 1 := by
  have he : trialProduct23 = primes23.prod := by decide +kernel
  have hall : primes23.all (fun x => 0 < x && x ≤ 23) = true := by decide +kernel
  rw [he]
  exact coprime_prime_product hp (fun x hx => by
    have hh := List.all_eq_true.mp hall x hx
    have hdata : 0 < x ∧ x ≤ 23 := by simpa using hh
    exact ⟨hdata.1, lt_of_le_of_lt hdata.2 h⟩)


private theorem soundProduct53 {n : Nat} (hp : n.Prime) (h : 53 < n) :
    Nat.gcd n trialProduct53 = 1 := by
  have he : trialProduct53 = primes53.prod := by decide +kernel
  have hall : primes53.all (fun x => 0 < x && x ≤ 53) = true := by decide +kernel
  rw [he]
  exact coprime_prime_product hp (fun x hx => by
    have hh := List.all_eq_true.mp hall x hx
    have hdata : 0 < x ∧ x ≤ 53 := by simpa using hh
    exact ⟨hdata.1, lt_of_le_of_lt hdata.2 h⟩)


private theorem soundProduct2828 {n : Nat} (hp : n.Prime) (h : 2828 < n) :
    Nat.gcd n trialProduct2828 = 1 := by
  have he : trialProduct2828 = primes2828.prod := by decide +kernel
  have hall : primes2828.all (fun x => 0 < x && x ≤ 2828) = true := by decide +kernel
  rw [he]
  exact coprime_prime_product hp (fun x hx => by
    have hh := List.all_eq_true.mp hall x hx
    have hdata : 0 < x ∧ x ≤ 2828 := by simpa using hh
    exact ⟨hdata.1, lt_of_le_of_lt hdata.2 h⟩)

private theorem coprimeTest_of_gcd {a b : Nat} (fuel : Nat) (h : a.gcd b = 1) :
    coprimeTest fuel a b = true := by
  induction fuel generalizing a b with
  | zero => rfl
  | succ fuel ih =>
    by_cases ha : a = 0
    · subst a
      simpa [coprimeTest] using h
    · by_cases ha' : a = 1
      · simp [coprimeTest,ha']
      · rw [coprimeTest, if_neg ha, if_neg ha']
        apply ih
        rw [Nat.gcd_def, if_neg ha] at h
        exact h

private theorem plausiblePrime_of_prime (fuel : Nat) {n : Nat} (hp : n.Prime) :
    plausiblePrime fuel n = true := by
  unfold plausiblePrime
  split
  · exact trial_of_prime hp 3 3 (by decide)
  · rename_i hn
    split
    · exact coprimeTest_of_gcd 40 (soundProduct23 hp (by omega))
    · split
      · exact coprimeTest_of_gcd 40 (soundProduct53 hp (by omega))
      · rename_i h
        exact coprimeTest_of_gcd 40 (soundProduct2828 hp (by omega))


private theorem smallMark_of_prime {d : Nat} (hp : (2*d+1).Prime) (hd : 2 ≤ d)
    (hlt : d < 256) : smallMark d = true := by
  have checked : (List.range 256).all (fun n =>
      n < 2 || smallMark n ||
      (List.range 24).any (fun j => 2 ≤ j && j < 2*n+1 && (2*n+1) % j == 0)) = true := by decide +kernel
  have h := List.all_eq_true.mp checked d (List.mem_range.mpr hlt)
  by_contra! hnot
  simp [Nat.not_lt.mpr hd, hnot] at h
  obtain ⟨a, _, ⟨ha2, ha⟩, ha0⟩ := h
  exact (Nat.prime_def_lt'.mp hp).2 a ha2 (by omega) (Nat.dvd_of_mod_eq_zero ha0)

private theorem mayContribute_of_prime (fuel : Nat) {d : Nat} (hp : (2*d+1).Prime)
    (hd : 2 ≤ d) : mayContribute fuel d = true := by
  by_cases hlt : d < 256
  · simp [mayContribute, hd, hlt, smallMark_of_prime hp hd hlt]
  · simp [mayContribute, hd, hlt, plausiblePrime_of_prime fuel hp]

private theorem sum_toFinset_le (w : Nat → Nat) (ds : List Nat) :
    (∑ d ∈ ds.toFinset, w d) ≤ (ds.map w).sum := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    simp only [List.toFinset_cons, List.map_cons, List.sum_cons]
    by_cases h : d ∈ ds.toFinset
    · rw [Finset.insert_eq_of_mem h]
      omega
    · rw [Finset.sum_insert h]
      exact Nat.add_le_add_left ih _

private theorem sum_on_cover_le {n : Nat} {ds : List Nat} (h : Covers n ds)
    (w : Nat → Nat) : (∑ d ∈ n.divisors, w d) ≤ (ds.map w).sum :=
  le_trans (Finset.sum_le_sum_of_subset (fun d hd =>
    List.mem_toFinset.mpr (h d (Nat.dvd_of_mem_divisors hd)))) (sum_toFinset_le w ds)

private theorem cast_divisor_quotient {n d : Nat} (hd : d ∈ n.divisors) :
    ((n / d : Nat) : ℚ) = (n : ℚ) * (1 / d) := by
  rw [Nat.cast_div (Nat.dvd_of_mem_divisors hd)]
  · ring
  · exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'

private theorem score_le_scaled (fuel : Nat) {n : Nat} {ds : List Nat} (hn : 0 < n) (hc : Covers n ds) :
    score n ≤ (scaled fuel n ds : ℚ) / n := by
  have hq : (0 : ℚ) < n := by exact_mod_cast hn
  apply (le_div_iff₀ hq).mpr
  rw [mul_comm, score, Finset.mul_sum]
  have hsum := sum_on_cover_le hc (fun d => if mayContribute fuel d then n / d else 0)
  change (∑ d ∈ n.divisors, if mayContribute fuel d then n / d else 0) ≤ scaled fuel n ds at hsum
  apply le_trans _ (show (↑(∑ d ∈ n.divisors, if mayContribute fuel d then n / d else 0) : ℚ)
      ≤ scaled fuel n ds by exact_mod_cast hsum)
  rw [Nat.cast_sum]
  apply Finset.sum_le_sum
  intro d hd
  unfold weight
  split
  · rename_i hp
    rw [mayContribute_of_prime fuel hp.1 hp.2, if_pos rfl, cast_divisor_quotient hd]
  · simp only [mul_zero]
    split
    · exact_mod_cast (Nat.zero_le (n / d))
    · rfl

private theorem rho_le_scaledAll {n : Nat} {ds : List Nat} (hn : 0 < n) (hc : Covers n ds) :
    rho n ≤ (scaledAll n ds : ℚ) / n := by
  have hq : (0 : ℚ) < n := by exact_mod_cast hn
  apply (le_div_iff₀ hq).mpr
  rw [mul_comm, rho, Finset.mul_sum]
  have hsum := sum_on_cover_le hc (n / ·)
  change (∑ d ∈ n.divisors, n / d) ≤ scaledAll n ds at hsum
  apply le_trans _ (show (↑(∑ d ∈ n.divisors, n / d) : ℚ) ≤ scaledAll n ds by exact_mod_cast hsum)
  rw [Nat.cast_sum]
  apply Finset.sum_le_sum
  intro d hd
  rw [cast_divisor_quotient hd]


private theorem sum_image_le {α β : Type} [DecidableEq β] (a : Finset α) (g : α → β)
    (w : β → ℚ) (hw : ∀ v, 0 ≤ w v) :
    (∑ v ∈ a.image g, w v) ≤ ∑ u ∈ a, w (g u) := by
  classical
  induction a using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.image_insert, Finset.sum_insert hx]
    by_cases hm : g x ∈ s.image g
    · rw [Finset.insert_eq_of_mem hm]
      linarith [hw (g x)]
    · rw [Finset.sum_insert hm]
      linarith only [ih]

private theorem rho_mul_le {m n : Nat} (hm : 0 < m) (hn : 0 < n) :
    rho (m*n) ≤ rho m * rho n := by
  let t := m.divisors ×ˢ n.divisors
  let g := fun ab : Nat × Nat => ab.1 * ab.2
  let w := fun d : Nat => (1 : ℚ)/d
  have hw (d : Nat) : 0 ≤ w d :=
    div_nonneg zero_le_one (by exact_mod_cast Nat.zero_le d)
  have hb : (m*n).divisors ⊆ t.image g := by
    intro d hd
    obtain ⟨a,b,ha,hb,he⟩ := exists_dvd_and_dvd_of_dvd_mul (Nat.dvd_of_mem_divisors hd)
    exact Finset.mem_image.mpr ⟨(a,b),Finset.mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨ha, hm.ne'⟩, Nat.mem_divisors.mpr ⟨hb, hn.ne'⟩⟩,he.symm⟩
  calc
    _ ≤ ∑ d ∈ t.image g, w d :=
      Finset.sum_le_sum_of_subset_of_nonneg hb (fun d _ _ => hw d)
    _ ≤ ∑ ab ∈ t, w (g ab) := sum_image_le t g w hw
    _ = ∑ a ∈ m.divisors, ∑ b ∈ n.divisors, ((1 : ℚ)/a) * ((1 : ℚ)/b) := by
      rw [Finset.sum_product]
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro b hb
      simp [w,g,Nat.cast_mul,mul_comm]
    _ = _ := by
      unfold rho
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.mul_sum]

private theorem rho_extend_bound {m s p e : Nat} (hm : 0 < m) (hp : p.Prime)
    (hS : rho m ≤ (s : ℚ)/m) :
    rho (m*p^e) ≤ ((s * sigmaPower p e : Nat) : ℚ) / ((m*p^e : Nat) : ℚ) := by
  have hn : 0 < p^e := Nat.pow_pos hp.pos
  have hsigma := rho_le_scaledAll hn (powerDivisors_cover (e := e) hp)
  have hnon : 0 ≤ ((s : ℚ)/m) := (rho_nonneg m).trans hS
  have hmul := mul_le_mul hS hsigma (rho_nonneg (p^e)) hnon
  simpa [sigmaPower, Nat.cast_mul, div_mul_div_comm] using (rho_mul_le hm hn).trans hmul

private def Good (n : Nat) : Prop :=
  2 * n ∉ candidates → score n < 2


private theorem CandidateTree.has_sound {n : Nat} {tree : CandidateTree}
    (h : tree.has n = true) : n ∈ tree.toList := by
  induction tree with
  | empty => simp [CandidateTree.has] at h
  | node a l r ihl ihr =>
    simp only [CandidateTree.has] at h
    split at h
    · rename_i he
      subst n
      simp [CandidateTree.toList]
    · split at h
      · exact List.mem_append_left _ (ihl h)
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ (ihr h))

private theorem candidateHit_sound {n : Nat} (h : candidateHit n = true) : n ∈ candidates := by
  have he : candidateIndex.toList = candidates := by decide +kernel
  rw [← he]
  exact CandidateTree.has_sound h

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem candidateClosure_checked : candidateClosure = true := by decide +kernel

private theorem candidate_multiple {c k : Nat} (hc : c ∈ candidates) (hpos : 0 < k)
    (hbound : c*k < 2*bound) (hc0 : 0 < c) : c*k ∈ candidates := by
  have hupper : k ≤ (2*bound-1) / c :=
    (Nat.le_div_iff_mul_le hc0).mpr (by rw [Nat.mul_comm]; omega)
  have hr : k ∈ List.range' 1 ((2*bound-1)/c) :=
    List.mem_range'.mpr ⟨k-1, by omega, by simp; omega⟩
  have hrow := List.all_eq_true.mp candidateClosure_checked c hc
  exact candidateHit_sound (List.all_eq_true.mp hrow k hr)

private theorem admissible_sound {m : Nat} {ds : List Nat} (hm : 0 < m)
    (hc : Covers m ds) (h : admissible m ds = true) : Good m := by
  intro hex
  have hnot : candidateHit (2*m) = false := by
    apply Bool.eq_false_iff.mpr
    intro hh
    exact hex (candidateHit_sound hh)
  have hf : scaled 12 m ds < 2 * m ∨ scaled 1414 m ds < 2 * m := by
    simpa [admissible, hnot] using h
  have hq : (0 : ℚ) < m := by exact_mod_cast hm
  rcases hf with hf | hf
  · exact lt_of_le_of_lt (score_le_scaled 12 hm hc)
      ((div_lt_iff₀ hq).mpr (by exact_mod_cast hf))
  · exact lt_of_le_of_lt (score_le_scaled 1414 hm hc)
      ((div_lt_iff₀ hq).mpr (by exact_mod_cast hf))

private theorem positive_divisor_lt_bound {m u : Nat} (hm : 0 < m) (hu : m * u < bound) :
    u < bound := by
  exact lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hm) hu


private theorem prime_of_trial_range {n : Nat} (hn : 2 ≤ n)
    (h : (List.range n).all (fun d => d < 2 || n % d != 0) = true) : n.Prime := by
  refine Nat.prime_def_lt'.mpr ⟨hn, fun d hd hlt hdvd => ?_⟩
  have hmem := List.all_eq_true.mp h d (List.mem_range.mpr hlt)
  have hmod := Nat.mod_eq_zero_of_dvd hdvd
  simp [hmod, Nat.not_lt.mpr hd] at hmem

private theorem smallPrimes_spec : ∀ p ∈ smallPrimes, Nat.Prime p := by
  intro p hp
  simp [smallPrimes] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact prime_of_trial_range (by decide) (by decide +kernel)

private theorem mem_smallPrimes {p : Nat} (hp : p.Prime) (hlt : p < 29) : p ∈ smallPrimes := by
  have hcheck : (List.range 29).all (fun n =>
      n < 2 || smallPrimes.contains n ||
      (List.range n).any (fun d => 2 ≤ d && n % d == 0)) = true := by decide +kernel
  have h := List.all_eq_true.mp hcheck p (List.mem_range.mpr hlt)
  by_contra! hnot
  simp [Nat.not_lt.mpr hp.two_le, hnot] at h
  obtain ⟨d, hd, hd2, hmod⟩ := h
  exact (Nat.prime_def_lt'.mp hp).2 d hd2 hd (Nat.dvd_of_mod_eq_zero hmod)


private theorem roughPrime_sound {u : Nat} (hrough : noSmallPrime u = true)
    (hc : roughPrime u = true) : u.Prime := by
  have h : 29 ≤ u ∧ u < 1681 ∧
      (List.range' 29 12).all (fun d => u < d*d || u % d != 0) = true := by
    simpa [roughPrime, and_assoc] using hc
  refine Nat.prime_def_le_sqrt.mpr ⟨by omega, fun d hd hs hdvd => ?_⟩
  let p := d.minFac
  have hpp : p.Prime := Nat.minFac_prime (by omega)
  have hpdu : p ∣ u := (Nat.minFac_dvd d).trans hdvd
  have hpdp : p ≤ d := Nat.minFac_le_of_dvd hd dvd_rfl
  by_cases hlt : p < 29
  · have hmem := mem_smallPrimes hpp hlt
    have hz := List.all_eq_true.mp hrough p hmem
    simp [Nat.mod_eq_zero_of_dvd hpdu] at hz
  · have hps := Nat.le_sqrt.mp (le_trans hpdp hs)
    have hbound : p ≤ 40 := by
      by_contra! hz
      have hh : 41*41 ≤ p*p := Nat.mul_le_mul hz hz
      omega
    have hmem : p ∈ List.range' 29 12 :=
      List.mem_range'.mpr ⟨p-29, by omega, by simp; omega⟩
    have hh := List.all_eq_true.mp h.2.2 p hmem
    simp [Nat.mod_eq_zero_of_dvd hpdu, Nat.not_lt.mpr hps] at hh

private theorem noSmallPrime_of_large (ps : List Nat)
    (h : ∀ p ∈ ps, Nat.Prime p ∧ 29 ≤ p) : noSmallPrime ps.prod = true := by
  have hpp : 0 < ps.prod := product_pos_of_primes ps (fun p hp => (h p hp).1)
  have hperm := Nat.primeFactorsList_unique (n := ps.prod) rfl
    (fun p hp => (h p hp).1)
  unfold noSmallPrime
  rw [List.all_eq_true]
  intro d hd
  have hsp : d.Prime ∧ d < 29 := by
    simp [smallPrimes] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨prime_of_trial_range (by decide) (by decide +kernel), by decide⟩
  have hnd : ¬d ∣ ps.prod := by
    intro hdvd
    have hmem := (Nat.mem_primeFactorsList_iff_dvd hpp.ne' hsp.1).mpr hdvd
    have hlarge := (h d (hperm.mem_iff.mpr hmem)).2
    omega
  simpa [Nat.dvd_iff_mod_eq_zero] using hnd

private theorem large_range {u b : Nat} (hu : 29 ≤ u) (hb : u ≤ b) :
    u ∈ List.range' 29 (b + 1 - 29) := by
  apply List.mem_range'.mpr
  refine ⟨u - 29, by omega, ?_⟩
  simp
  omega

private theorem scaled_prime_tail {p n q : Nat} (hq : 0 < q) (hpq : q ≤ p) :
    (∑ d ∈ n.divisors, (1 : ℚ) / (p * d : Nat)) ≤ rho n / q := by
  have hqc : (0 : ℚ) < q := by exact_mod_cast hq
  have hpc : (q : ℚ) ≤ p := by exact_mod_cast hpq
  have hInv : (1 : ℚ) / p ≤ 1 / q :=
    div_le_div_of_nonneg_left zero_le_one hqc hpc
  calc
    _ = ((1 : ℚ) / p) * rho n := by
      simp only [rho, Finset.mul_sum, Nat.cast_mul, one_div_mul_one_div]
    _ ≤ (1 / (q : ℚ)) * rho n := mul_le_mul_of_nonneg_right hInv (rho_nonneg n)
    _ = _ := by ring

private theorem prefix_prime_step {p n q : Nat} (hp : p.Prime) (hq : 0 < q)
    (hpq : q ≤ p) (hn : 0 < n) :
    rho (p*n) ≤ rho n * (1 + 1 / (q : ℚ)) ∧
    score (p*n) ≤ score n + rho n / q := by
  have hb := scaled_prime_tail (n := n) hq hpq
  constructor
  · have h := divisor_sum_le hp hn (fun d => (1 : ℚ) / d)
      (fun d => div_nonneg zero_le_one (by exact_mod_cast Nat.zero_le d))
    change rho (p*n) ≤ rho n + _ at h
    exact h.trans ((add_le_add_right hb _).trans_eq (by ring))
  · have h := divisor_sum_le hp hn weight weight_nonneg
    change score (p*n) ≤ score n + _ at h
    exact h.trans (add_le_add_right ((Finset.sum_le_sum (fun d _ => weight_le (p*d))).trans hb) _)


private theorem prime_extension_sound {m s u : Nat} {ds : List Nat} (hm : 0 < m)
    (hc : Covers m ds) (hS : rho m ≤ (s : ℚ) / m) (hu : u.Prime)
    (h : scaled 1414 m ds * u + s < 2*m*u) : score (m*u) < 2 := by
  have hq : (0 : ℚ) < u := by exact_mod_cast hu.pos
  have hr : (0 : ℚ) < m := by exact_mod_cast hm
  have hscore := (prefix_prime_step hu hu.pos le_rfl hm).2
  rw [mul_comm] at hscore
  have hb := hscore.trans (add_le_add (score_le_scaled 1414 hm hc)
    (div_le_div_of_nonneg_right hS hq.le))
  refine hb.trans_lt ?_
  apply (lt_of_mul_lt_mul_right _ (mul_pos hr hq).le)
  calc
    _ = (scaled 1414 m ds : ℚ) * u + s := by field_simp
    _ < _ := by
      have hcast : (scaled 1414 m ds : ℚ) * u + s < 2*m*u := by exact_mod_cast h
      simpa [mul_assoc] using hcast

private theorem cap_sound {m s : Nat} {ds ps : List Nat} (hm : 0 < m)
    (hc : Covers m ds) (hS : rho m ≤ (s : ℚ) / m) (hps : ∀ p ∈ ps, p.Prime ∧ 29 ≤ p)
    (hb : m * ps.prod < bound) :
    let k := maxDepth ((bound-1) / m)
    let a := 29^k
    let b := 30^k
    (s * b < 3*m*a → score (m * ps.prod) < 2) ∧
    ∀ fuel : Nat, scaled fuel m ds * a + s * (b-a) < 2*m*a →
      score (m * ps.prod) < 2 := by
  dsimp only
  let k := maxDepth ((bound-1) / m)
  let a : Nat := 29^k
  let b : Nat := 30^k
  change (s * b < 3*m*a → score (m * ps.prod) < 2) ∧
    ∀ fuel : Nat, scaled fuel m ds * a + s * (b-a) < 2*m*a →
      score (m * ps.prod) < 2
  have huv : ps.prod ≤ (bound-1) / m :=
    (Nat.le_div_iff_mul_le hm).mpr (by rw [Nat.mul_comm]; omega)
  have hlength : ps.length ≤ k :=
    le_trans (length_le_maxDepth ps (positive_divisor_lt_bound hm hb)
      (fun p hp => (hps p hp).2)) (depth_mono huv)
  have hra : (0 : ℚ) < a := by
    have ha : 0 < a := Nat.pow_pos (by decide)
    exact_mod_cast ha
  have hrm : (0 : ℚ) < m := by exact_mod_cast hm
  have ha_le_b : a ≤ b := Nat.pow_le_pow_left (by decide) _
  have hab : (0 : ℚ) ≤ (b : ℚ) / a - 1 := by
    have hcast : (a : ℚ) ≤ b := by exact_mod_cast ha_le_b
    exact sub_nonneg.mpr ((le_div_iff₀ hra).mpr (by simpa using hcast))
  have hbase : (1 : ℚ) ≤ 30 / 29 := by norm_num
  have hpower : (30 / 29 : ℚ)^ps.length ≤ (b : ℚ) / a := by
    calc
      _ ≤ (30 / 29 : ℚ)^k := pow_le_pow_right₀ hbase hlength
      _ = _ := by simp [a,b,div_pow]
  obtain ⟨hr, hf⟩ := rough_bounds ps m hm hps
  rw [mul_comm ps.prod m] at hr hf
  have hSr : rho (m * ps.prod) ≤ ((s : ℚ) / m) * ((b : ℚ) / a) :=
    hr.trans (mul_le_mul hS hpower (by positivity) (le_trans (rho_nonneg m) hS))
  have hpos : 0 < m * ps.prod :=
    Nat.mul_pos hm (product_pos_of_primes ps (fun q hq => (hps q hq).1))
  constructor
  · intro hs
    have hii : ((s : ℚ) / m) * ((b : ℚ) / a) < 3 := by
      rw [div_mul_div_comm]
      apply (div_lt_iff₀ (mul_pos hrm hra)).mpr
      have ht : (s : ℚ) * b < 3 * m * a := by exact_mod_cast hs
      simpa [mul_assoc] using ht
    linarith [score_le_rho_sub_one hpos, hSr]
  · intro fuel h
    have hF := score_le_scaled fuel hm hc
    have hterm : rho m * ((30 / 29 : ℚ)^ps.length - 1) ≤
        ((s : ℚ) / m) * ((b : ℚ) / a - 1) :=
      mul_le_mul hS (sub_le_sub_right hpower 1)
        (sub_nonneg.mpr (one_le_pow₀ hbase)) (le_trans (rho_nonneg m) hS)
    refine lt_of_le_of_lt (hf.trans (add_le_add hF hterm)) ?_
    have hcast : ((b-a : Nat) : ℚ) = (b : ℚ) - a := Nat.cast_sub ha_le_b
    have hrat : (scaled fuel m ds : ℚ) * a + (s : ℚ) * (b-a : Nat) <
        2 * m * a := by exact_mod_cast h
    rw [hcast] at hrat
    apply (lt_of_mul_lt_mul_right _ (le_of_lt (mul_pos hrm hra)))
    calc
      _ = (scaled fuel m ds : ℚ) * a + (s : ℚ) * ((b : ℚ)-a) := by
        field_simp
      _ < _ := by simpa [mul_assoc] using hrat

private theorem checkLeaf_sound {m s : Nat} {ds ps : List Nat} (hm : 0 < m)
    (hc : Covers m ds) (hS : rho m ≤ (s : ℚ) / m) (hps : ∀ p ∈ ps, p.Prime ∧ 29 ≤ p)
    (hb : m * ps.prod < bound) (h : checkLeaf m s ds = true) :
    Good (m * ps.prod) := by
  intro hex
  dsimp [checkLeaf] at h
  have hcap := cap_sound hm hc hS hps hb
  dsimp only at hcap
  split at h
  · rename_i hs
    exact hcap.1 hs
  · split at h
    · rename_i hf
      exact hcap.2 12 hf
    · split at h
      · rename_i hhit
        exfalso
        apply hex
        have hk := product_pos_of_primes ps (fun p hp => (hps p hp).1)
        have hb' : (2*m)*ps.prod < 2*bound := by rw [Nat.mul_assoc]; omega
        simpa only [Nat.mul_assoc] using
          candidate_multiple (candidateHit_sound hhit) hk hb' (by omega)
      · have hh := Bool.and_eq_true_iff.mp h
        have hu0 := product_pos_of_primes ps (fun p hp => (hps p hp).1)
        have huv : ps.prod ≤ (bound - 1) / m :=
          (Nat.le_div_iff_mul_le hm).mpr (by rw [Nat.mul_comm]; omega)
        by_cases hu1 : ps.prod = 1
        · have hex' : 2 * m ∉ candidates := by simpa [hu1] using hex
          have hs : scaled 1414 m ds < 2*m := by simpa [hex'] using hh.1
          have hrm : (0 : ℚ) < m := by exact_mod_cast hm
          rw [hu1, mul_one]
          exact (score_le_scaled 1414 hm hc).trans_lt
            ((div_lt_iff₀ hrm).mpr (by exact_mod_cast hs))
        · rcases Bool.or_eq_true_iff.mp hh.2 with hfast | hcheck
          · exact hcap.2 1414 (of_decide_eq_true hfast)
          · have h29 : 29 ≤ ps.prod := by
              have hlen : 1 ≤ ps.length := by
                cases ps with
                | nil => simp at hu1
                | cons p rest => simp
              exact (Nat.pow_le_pow_right (by decide : 0 < 29) hlen).trans
                (pow_le_prod ps (fun p hp => (hps p hp).2))
            have hx := List.all_eq_true.mp hcheck ps.prod (large_range h29 huv)
            have hrough := noSmallPrime_of_large ps hps
            rw [if_pos hrough] at hx
            rcases Bool.or_eq_true_iff.mp hx with hprime | hdirect
            · obtain ⟨hprime, hsmall⟩ := Bool.and_eq_true_iff.mp hprime
              exact prime_extension_sound hm hc hS (roughPrime_sound hrough hprime)
                (of_decide_eq_true hsmall)
            · exact admissible_sound (Nat.mul_pos hm hu0)
                (products_cover hc (divisorsSmall_cover hu0)) hdirect hex


private theorem prefix_rough_bounds (ps : List Nat) (m q : Nat)
    (hm : 0 < m) (hq : 0 < q) (hps : ∀ p ∈ ps, Nat.Prime p ∧ q ≤ p) :
    rho (ps.prod * m) ≤ rho m * ((1 + 1 / (q : ℚ)) ^ ps.length) ∧
    score (ps.prod * m) ≤ score m + rho m * (((1 + 1 / (q : ℚ)) ^ ps.length) - 1) := by
  have hqcast : (0 : ℚ) ≤ q := by exact_mod_cast Nat.zero_le q
  have hA : (0 : ℚ) ≤ 1 + 1 / (q : ℚ) :=
    add_nonneg zero_le_one (div_nonneg zero_le_one hqcast)
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have hp := hps p (by simp)
    have hrest : ∀ r ∈ ps, Nat.Prime r ∧ q ≤ r := fun r hr => hps r (by simp [hr])
    obtain ⟨hr, hf⟩ := ih hrest
    have hpos := Nat.mul_pos (product_pos_of_primes ps (fun r hr => (hrest r hr).1)) hm
    obtain ⟨hr', hf'⟩ := prefix_prime_step hp.1 hq hp.2 hpos
    simp only [List.prod_cons, List.length_cons, mul_assoc, pow_succ]
    constructor
    · exact hr'.trans ((mul_le_mul_of_nonneg_right hr hA).trans_eq (mul_assoc _ _ _))
    · apply hf'.trans
      apply (add_le_add hf (div_le_div_of_nonneg_right hr hqcast)).trans_eq
      ring

private theorem prefix_pow_le_prod (q : Nat) (ps : List Nat)
    (hps : ∀ p ∈ ps, q ≤ p) : q^ps.length ≤ ps.prod := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.prod_cons, List.length_cons, pow_succ']
    exact Nat.mul_le_mul (hps p (by simp)) (ih (fun r hr => hps r (by simp [hr])))

private theorem prefix_sound {m s q : Nat} {ds ps : List Nat} (hm : 0 < m)
    (hc : Covers m ds) (hS : rho m ≤ (s : ℚ) / m) (hq : 1 < q)
    (hps : ∀ p ∈ ps, p.Prime ∧ q ≤ p) (hb : m * ps.prod < bound)
    (h : prefixBound q m s ds = true) : Good (m * ps.prod) := by
  intro _
  let k := Nat.log q ((bound-1) / m)
  let a : Nat := q^k
  let b : Nat := (q+1)^k
  have hdecision : s * b < 3*m*a ∨
      (13 ≤ q ∧ scaled 12 m ds * a + s * (b-a) < 2*m*a) := by
    simpa [prefixBound,a,b,k] using h
  have huv : ps.prod ≤ (bound-1) / m :=
    (Nat.le_div_iff_mul_le hm).mpr (by rw [Nat.mul_comm]; omega)
  have hlen : ps.length ≤ k := Nat.le_log_of_pow_le hq
    ((prefix_pow_le_prod q ps (fun p hp => (hps p hp).2)).trans huv)
  have hqpos : (0 : ℚ) < q := by exact_mod_cast (show 0 < q by omega)
  have hra : (0 : ℚ) < a := by
    have ha : 0 < a := Nat.pow_pos (by omega)
    exact_mod_cast ha
  have hrm : (0 : ℚ) < m := by exact_mod_cast hm
  have ha_le_b : a ≤ b := Nat.pow_le_pow_left (by omega) _
  have hbase : (1 : ℚ) ≤ 1 + 1 / (q : ℚ) := by
    exact le_add_of_nonneg_right (div_nonneg zero_le_one hqpos.le)
  have hpower : (1 + 1 / (q : ℚ))^ps.length ≤ (b : ℚ) / a := by
    calc
      _ ≤ (1 + 1 / (q : ℚ))^k := pow_le_pow_right₀ hbase hlen
      _ = _ := by
        simp only [a,b, Nat.cast_pow,Nat.cast_add,Nat.cast_one, ← div_pow]
        congr 1
        field_simp
  obtain ⟨hr, hf⟩ := prefix_rough_bounds ps m q hm (by omega) hps
  rw [mul_comm ps.prod m] at hr hf
  have hrs : (0 : ℚ) ≤ (s : ℚ)/m := (rho_nonneg m).trans hS
  have hrbound : rho (m * ps.prod) ≤ ((s : ℚ) / m) * ((b : ℚ) / a) :=
    hr.trans (mul_le_mul hS hpower (pow_nonneg (le_trans zero_le_one hbase) _) hrs)
  have hpos : 0 < m * ps.prod :=
    Nat.mul_pos hm (product_pos_of_primes ps (fun r hr => (hps r hr).1))
  rcases hdecision with hs | ⟨_,hs⟩
  · have hlt : ((s : ℚ) / m) * ((b : ℚ) / a) < 3 := by
      rw [div_mul_div_comm]
      apply (div_lt_iff₀ (mul_pos hrm hra)).mpr
      have ht : (s : ℚ) * b < 3 * m * a := by exact_mod_cast hs
      simpa [mul_assoc] using ht
    linarith [score_le_rho_sub_one hpos, hrbound]
  · have hF := score_le_scaled 12 hm hc
    have htail : rho m * ((1 + 1 / (q : ℚ))^ps.length - 1) ≤
        ((s : ℚ) / m) * ((b : ℚ) / a - 1) :=
      mul_le_mul hS (sub_le_sub_right hpower 1) (sub_nonneg.mpr (one_le_pow₀ hbase)) hrs
    refine lt_of_le_of_lt (hf.trans (add_le_add hF htail)) ?_
    have hcast : ((b-a : Nat) : ℚ) = (b : ℚ) - a := Nat.cast_sub ha_le_b
    have hrat : (scaled 12 m ds : ℚ) * a + (s : ℚ) * (b-a : Nat) <
        2 * m * a := by exact_mod_cast hs
    rw [hcast] at hrat
    apply (lt_of_mul_lt_mul_right _ (le_of_lt (mul_pos hrm hra)))
    calc
      _ = (scaled 12 m ds : ℚ) * a + (s : ℚ) * ((b : ℚ)-a) := by field_simp
      _ < _ := by simpa [mul_assoc] using hrat
private theorem takeWhile_mem_of_earlier {es : List Nat} {e : Nat} {test : Nat → Bool}
    (hs : es.Pairwise (· ≤ ·)) (he : e ∈ es)
    (ht : ∀ i : Nat, i ≤ e → test i = true) : e ∈ es.takeWhile test := by
  induction es with
  | nil => simp at he
  | cons i es ih =>
    rw [List.pairwise_cons] at hs
    rcases List.mem_cons.mp he with rfl | he
    · simp [ht]
    · rw [List.takeWhile_cons_of_pos (ht i (hs.1 _ he))]
      exact List.mem_cons_of_mem _ (ih hs.2 he)

private theorem scan_sound {qs : List Nat} {m s : Nat} {ds ps : List Nat}
    (hm : 0 < m) (hc : Covers m ds) (hS : rho m ≤ (s : ℚ)/m) (hqs : ∀ p ∈ qs, p.Prime)
    (hps : ∀ p ∈ ps, p.Prime)
    (hqs29 : ∀ p ∈ qs, p ≤ 29) (hqsOrd : qs.Pairwise (· ≤ ·))
    (hl : ∀ p ∈ ps, p < 29 → p ∈ qs)
    (hb : m * ps.prod < bound) (h : scan qs m s ds = true) :
    Good (m * ps.prod) := by
  induction qs generalizing m s ds ps with
  | nil =>
    exact checkLeaf_sound hm hc hS (fun p hp =>
      ⟨hps p hp, Nat.le_of_not_gt (fun hp' => by simpa using hl p hp hp')⟩) hb h
  | cons q qs ih =>
    have hq : q.Prime := hqs q (by simp)
    have hq29 := hqs29 q (by simp)
    have hsort := List.pairwise_cons.mp hqsOrd
    rw [scan] at h
    split at h
    · rename_i hcapped
      apply prefix_sound hm hc hS hq.one_lt _ hb hcapped
      intro p hp
      refine ⟨hps p hp, ?_⟩
      by_cases h29 : p < 29
      · rcases List.mem_cons.mp (hl p hp h29) with rfl | hin
        · rfl
        · exact hsort.1 p hin
      · omega
    · let incl := ps.filter (fun p => p == q)
      let rest := ps.filter (fun p => !(p == q))
      let e := incl.length
      have hpq : incl.prod = q^e := by
        refine List.prod_eq_pow_card _ _ (fun p hp => ?_)
        simpa [incl] using (List.mem_filter.mp hp).2
      have hprod : q^e * rest.prod = ps.prod := by
        have hh := (List.filter_append_perm (fun p => p == q) ps).prod_eq
        change (incl ++ rest).prod = ps.prod at hh
        rwa [List.prod_append, hpq] at hh
      have hrest : ∀ p ∈ rest, p.Prime := fun p hp => hps p (List.mem_filter.mp hp).1
      have hR : 0 < rest.prod := product_pos_of_primes rest hrest
      have heprod : m * q^e < bound :=
        lt_of_le_of_lt (Nat.le_mul_of_pos_right (m*q^e) hR)
          (by rwa [mul_assoc, hprod])
      have he : e < 22 := by
        by_contra! hge
        have hlower : 2^22 ≤ m * q^e := calc
          _ ≤ 2^e := Nat.pow_le_pow_right (by decide) hge
          _ ≤ q^e := Nat.pow_le_pow_left hq.two_le _
          _ ≤ _ := Nat.le_mul_of_pos_left _ hm
        change m * q^e < 4000000 at heprod
        norm_num at hlower
        omega
      have he' : e ∈ (List.range 22).takeWhile (fun j => m * q^j < bound) := by
        refine takeWhile_mem_of_earlier ((List.sortedLT_range 22).pairwise.imp (fun h => h.le))
          (List.mem_range.mpr he) (fun i hi => ?_)
        exact decide_eq_true (lt_of_le_of_lt
          (Nat.mul_le_mul_left m (Nat.pow_le_pow_right hq.pos hi)) heprod)
      have hnext := List.all_eq_true.mp h e he'
      have hl' : ∀ p ∈ rest, p < 29 → p ∈ qs := by
        intro p hp hp29
        obtain ⟨hp', hpne⟩ := List.mem_filter.mp hp
        have hne : p ≠ q := by simpa using hpne
        exact (List.mem_cons.mp (hl p hp' hp29)).resolve_left hne
      have hs := ih (Nat.mul_pos hm (Nat.pow_pos hq.pos)) (extend_cover hq hc) (rho_extend_bound hm hq hS)
        (fun p hp => hqs p (List.mem_cons_of_mem q hp)) hrest
        (fun p hp => hqs29 p (List.mem_cons_of_mem q hp)) hsort.2 hl'
        (by rwa [mul_assoc, hprod]) hnext
      rwa [mul_assoc, hprod] at hs

private theorem score_lt_two {n : Nat} (hn : 0 < n) (hb : n < bound)
    (hex : 2*n ∉ candidates) (hcert : scan smallPrimes 1 1 [1] = true) : score n < 2 := by
  have hl := Nat.prod_primeFactorsList hn.ne'
  have hs := scan_sound (m := 1) (ds := [1]) (ps := n.primeFactorsList)
    (by decide) covers_one (by simp [rho]) smallPrimes_spec
    (fun p h => Nat.prime_of_mem_primeFactorsList h)
    (by intro p hp; simp [smallPrimes] at hp; omega) (by decide +kernel)
    (fun p h => mem_smallPrimes (Nat.prime_of_mem_primeFactorsList h))
    (by simpa [hl] using hb) hcert
  have hs' : Good n := by simpa [hl] using hs
  exact hs' hex

private theorem even_denominator {d : Nat} (hp : (d+1).Prime) (hd : 4 ≤ d) :
    2 ∣ d := by
  rcases hp.eq_two_or_odd with h | h
  · omega
  · exact Nat.dvd_of_mod_eq_zero (by omega)

private theorem score_conversion {n : Nat} (hn : 0 < n) :
    (∑ d ∈ (2*n).divisors.filter (fun d => (d+1).Prime ∧ 4 ≤ d), (1 : ℚ) / d) =
      (1 / 2 : ℚ) * score n := by
  have hset : (2*n).divisors.filter (fun d => (d+1).Prime ∧ 4 ≤ d) =
      (n.divisors.filter (fun d => (2*d+1).Prime ∧ 2 ≤ d)).image (2 * ·) := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hd, hp, h4⟩
      obtain ⟨v, rfl⟩ := even_denominator hp h4
      have hv : v ∣ n := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp
        (Nat.dvd_of_mem_divisors hd)
      exact ⟨v, ⟨Nat.mem_divisors.mpr ⟨hv, hn.ne'⟩, hp, by omega⟩, rfl⟩
    · rintro ⟨v, ⟨hv, hp, h2⟩, rfl⟩
      exact ⟨Nat.mem_divisors.mpr ⟨(Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mpr
        (Nat.dvd_of_mem_divisors hv), by omega⟩, hp, by omega⟩
  rw [hset, Finset.sum_image (fun x _ y _ hxy => Nat.eq_of_mul_eq_mul_left (by decide) hxy),
    Finset.sum_filter, score, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun d hd => ?_)
  unfold weight
  split <;> rename_i h
  · norm_num [Nat.cast_mul, one_div_mul_one_div]; ring
  · simp

private theorem from_certificate (hcert : scan smallPrimes 1 1 [1] = true)
    (L : Nat) (hL : L < 8000000) (hC : L ∉ candidates) :
    (∑ d ∈ L.divisors.filter (fun d => (d+1).Prime ∧ 4 ≤ d), (1 : ℚ) / d) < 1 := by
  by_cases h0 : L = 0
  · subst L
    simp
  by_cases he : 2 ∣ L
  · obtain ⟨n, rfl⟩ := he
    have hN : n < bound := by unfold bound; omega
    rw [score_conversion (by omega)]
    linarith [score_lt_two (by omega) hN hC hcert]
  · have hz : L.divisors.filter (fun d => (d+1).Prime ∧ 4 ≤ d) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro d hd
      obtain ⟨hd, hp, h4⟩ := Finset.mem_filter.mp hd
      exact he ((even_denominator hp h4).trans (Nat.dvd_of_mem_divisors hd))
    simp [hz]


private theorem takeWhile_sound {xs : List Nat} {x : Nat} {test : Nat → Bool}
    (h : x ∈ xs.takeWhile test) : x ∈ xs ∧ test x = true := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    by_cases hy : test y = true
    · rw [List.takeWhile_cons_of_pos hy] at h
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨by simp, hy⟩
      · obtain ⟨hm, ht⟩ := ih h
        exact ⟨List.mem_cons_of_mem _ hm, ht⟩
    · simp [hy] at h

private theorem all_from_checks (hc : ∀ e : Nat, e < 22 → scanAtTwo e = true) :
    scan smallPrimes 1 1 [1] = true := by
  change (if prefixBound 2 1 1 [1] then true else
    ((List.range 22).takeWhile (fun e => 1 * 2^e < bound)).all
      (fun e => scan (smallPrimes.drop 1) (1 * 2^e) (1 * sigmaPower 2 e) (extend [1] 2 e))) = true
  split
  · rfl
  · apply List.all_eq_true.mpr
    intro e he
    obtain ⟨he', ht⟩ := takeWhile_sound he
    have hb : 2^e < bound := by simpa using ht
    simpa [scanAtTwo, hb] using hc e (List.mem_range.mp he')

theorem solveWithChecks (hc : ∀ e : Nat, e < 22 → scanAtTwo e = true)
    (L : ℕ) (hL : L < 8000000) (hC : L ∉ candidates) :
    (∑ d ∈ (Nat.divisors L).filter (fun d => (d + 1).Prime ∧ 4 ≤ d), (1 : ℚ) / d) < 1 :=
  from_certificate (all_from_checks hc) L hL hC

private theorem from_pair_checks {e : Nat} (hc : ∀ f : Nat, scanAtTwoThree e f = true) :
    scanAtTwo e = true := by
  dsimp only [scanAtTwo]
  split
  · change (if prefixBound 3 (2^e) (sigmaPower 2 e) (extend [1] 2 e) then true else
      ((List.range 22).takeWhile (fun f => 2^e * 3^f < bound)).all
        (fun f => scan (smallPrimes.drop 2) (2^e * 3^f) (sigmaPower 2 e * sigmaPower 3 f)
          (extend (extend [1] 2 e) 3 f))) = true
    split
    · rfl
    · apply List.all_eq_true.mpr
      intro f hf
      have ht : 2^e * 3^f < bound := of_decide_eq_true (takeWhile_sound hf).2
      simpa [scanAtTwoThree, ht] using hc f
  · rfl

private theorem row_checked {e limit : Nat}
    (h : ¬2^e * 3^limit < bound) (hc : ∀ f : Nat, f < limit → scanAtTwoThree e f = true)
    (f : Nat) : scanAtTwoThree e f = true := by
  by_cases hf : f < limit
  · exact hc f hf
  · have hmon := Nat.mul_le_mul_left (2^e)
      (Nat.pow_le_pow_right (by decide : 0 < 3) (Nat.le_of_not_gt hf))
    simp [scanAtTwoThree, Nat.not_lt.mpr (le_trans (Nat.le_of_not_gt h) hmon)]

private theorem checkedTripleRow {e f limit : Nat}
    (h : ¬2^e * 3^f * 5^limit < certificateBound)
    (hc : ∀ g : Nat, g < limit → tripleCertificate e f g = true)
    (g : Nat) : tripleCertificate e f g = true := by
  by_cases hg : g < limit
  · exact hc g hg
  · have hmon := Nat.mul_le_mul_left (2^e * 3^f)
      (Nat.pow_le_pow_right (by decide : 0 < 5) (Nat.le_of_not_gt hg))
    simp [tripleCertificate, Nat.not_lt.mpr (le_trans (Nat.le_of_not_gt h) hmon)]

private theorem joinTriples {e f : Nat} (hc : ∀ g : Nat, tripleCertificate e f g = true) :
    pairCertificate e f = true := by
  change (if 2^e * 3^f < certificateBound then
    checkedScan (trialBases.drop 2) (2^e * 3^f) (sigmaFor 2 e * sigmaFor 3 f)
      (buildDivisors (buildDivisors [1] 2 e) 3 f) else true) = true
  split
  · change (if stopAt 5 (2^e * 3^f) (sigmaFor 2 e * sigmaFor 3 f)
      (buildDivisors (buildDivisors [1] 2 e) 3 f) then true else
      ((List.range 22).takeWhile (fun g => 2^e * 3^f * 5^g < certificateBound)).all
        (fun g => checkedScan (trialBases.drop 3) (2^e * 3^f * 5^g)
          ((sigmaFor 2 e * sigmaFor 3 f) * sigmaFor 5 g)
          (buildDivisors (buildDivisors (buildDivisors [1] 2 e) 3 f) 5 g))) = true
    split
    · rfl
    · apply List.all_eq_true.mpr
      intro g hg
      have ht : 2^e * 3^f * 5^g < certificateBound :=
        of_decide_eq_true (takeWhile_sound hg).2
      simpa [tripleCertificate, ht] using hc g
  · rfl

private theorem checkedFourthRow {e f g limit : Nat}
    (h : ¬2^e * 3^f * 5^g * 7^limit < certificateBound)
    (hc : ∀ j : Nat, j < limit → fourthCertificate e f g j = true)
    (j : Nat) : fourthCertificate e f g j = true := by
  by_cases hj : j < limit
  · exact hc j hj
  · have hmon := Nat.mul_le_mul_left (2^e * 3^f * 5^g)
      (Nat.pow_le_pow_right (by decide : 0 < 7) (Nat.le_of_not_gt hj))
    simp [fourthCertificate, Nat.not_lt.mpr (le_trans (Nat.le_of_not_gt h) hmon)]

private theorem joinFourth {e f g : Nat} (hc : ∀ h : Nat, fourthCertificate e f g h = true) :
    tripleCertificate e f g = true := by
  change (if 2^e * 3^f * 5^g < certificateBound then
    checkedScan (trialBases.drop 3) (2^e * 3^f * 5^g) (scaleTriple e f g) (divisorsTriple e f g)
    else true) = true
  split
  · change (if stopAt 7 (2^e * 3^f * 5^g) (scaleTriple e f g) (divisorsTriple e f g)
      then true else ((List.range 22).takeWhile
        (fun h => 2^e * 3^f * 5^g * 7^h < certificateBound)).all
        (fun h => checkedScan (trialBases.drop 4) (2^e * 3^f * 5^g * 7^h)
          (scaleTriple e f g * sigmaFor 7 h) (buildDivisors (divisorsTriple e f g) 7 h))) = true
    split
    · rfl
    · apply List.all_eq_true.mpr
      intro j hj
      have ht : 2^e * 3^f * 5^g * 7^j < certificateBound :=
        of_decide_eq_true (takeWhile_sound hj).2
      simpa [fourthCertificate, ht] using hc j
  · rfl

private theorem widenRowPublic {e limit : Nat}
    (h : ¬2^e * 3^limit < certificateBoundPublic)
    (hc : ∀ f : Nat, f < limit → pairCertificatePublic e f = true)
    (f : Nat) : pairCertificatePublic e f = true := row_checked h hc f

private theorem fromPairPublic {e : Nat} (hc : ∀ f : Nat, pairCertificatePublic e f = true) :
    exponentCertificate e = true := from_pair_checks hc

private theorem checked_row_0 : ∀ f : ℕ, pairCertificatePublic 0 f = true :=
  (Erdos273.reciprocal_prefixes_01).1

private theorem checked_row_1 : ∀ f : ℕ, pairCertificatePublic 1 f = true :=
  (Erdos273.reciprocal_prefixes_01).2.1

private theorem checked_pair_2_0 : pairCertificatePublic 2 0 = true :=
  (Erdos273.reciprocal_prefixes_01).2.2.1

private theorem checked_pair_2_1 : pairCertificatePublic 2 1 = true :=
  (Erdos273.reciprocal_prefixes_01).2.2.2.1

private theorem checked_pair_2_2 : pairCertificatePublic 2 2 = true :=
  (Erdos273.reciprocal_prefixes_01).2.2.2.2

private theorem checked_pair_2_3 : pairCertificatePublic 2 3 = true :=
  (Erdos273.reciprocal_prefixes_02).1

private theorem checked_pair_2_4 : pairCertificatePublic 2 4 = true :=
  (Erdos273.reciprocal_prefixes_02).2.1

private theorem checked_pair_2_5 : pairCertificatePublic 2 5 = true :=
  (Erdos273.reciprocal_prefixes_02).2.2.1

private theorem checked_pair_2_6 : pairCertificatePublic 2 6 = true :=
  (Erdos273.reciprocal_prefixes_02).2.2.2.1

private theorem checked_pair_2_7 : pairCertificatePublic 2 7 = true :=
  (Erdos273.reciprocal_prefixes_02).2.2.2.2.1

private theorem checked_pair_2_8 : pairCertificatePublic 2 8 = true :=
  (Erdos273.reciprocal_prefixes_02).2.2.2.2.2.1

private theorem checked_pair_2_9 : pairCertificatePublic 2 9 = true :=
  (Erdos273.reciprocal_prefixes_02).2.2.2.2.2.2.1

private theorem checked_pair_2_10 : pairCertificatePublic 2 10 = true :=
  (Erdos273.reciprocal_prefixes_02).2.2.2.2.2.2.2.1

private theorem checked_pair_2_11 : pairCertificatePublic 2 11 = true :=
  (Erdos273.reciprocal_prefixes_02).2.2.2.2.2.2.2.2.1

private theorem checked_pair_2_12 : pairCertificatePublic 2 12 = true :=
  (Erdos273.reciprocal_prefixes_02).2.2.2.2.2.2.2.2.2.1

private theorem checked_row_2 (f : ℕ) : pairCertificatePublic 2 f = true := by
  refine widenRowPublic (limit := 13) (by decide +kernel) ?_ f
  intro k hk
  interval_cases k
  · exact checked_pair_2_0
  · exact checked_pair_2_1
  · exact checked_pair_2_2
  · exact checked_pair_2_3
  · exact checked_pair_2_4
  · exact checked_pair_2_5
  · exact checked_pair_2_6
  · exact checked_pair_2_7
  · exact checked_pair_2_8
  · exact checked_pair_2_9
  · exact checked_pair_2_10
  · exact checked_pair_2_11
  · exact checked_pair_2_12

private theorem checked_pair_3_0 : pairCertificatePublic 3 0 = true :=
  (Erdos273.reciprocal_prefixes_02).2.2.2.2.2.2.2.2.2.2.1

private theorem checked_pair_3_1 : pairCertificatePublic 3 1 = true :=
  (Erdos273.reciprocal_prefixes_02).2.2.2.2.2.2.2.2.2.2.2.1

private theorem checked_triple_3_2_0 : tripleCertificate 3 2 0 = true :=
  (Erdos273.reciprocal_prefixes_02).2.2.2.2.2.2.2.2.2.2.2.2

private theorem checked_fourth_3_2_1_0 : fourthCertificate 3 2 1 0 = true :=
  (Erdos273.reciprocal_prefixes_03).1

private theorem checked_fourth_3_2_1_1 : fourthCertificate 3 2 1 1 = true :=
  (Erdos273.reciprocal_prefixes_03).2

private theorem checked_fourth_3_2_1_2 : fourthCertificate 3 2 1 2 = true :=
  (Erdos273.reciprocal_prefixes_04).1

private theorem checked_fourth_3_2_1_3 : fourthCertificate 3 2 1 3 = true :=
  (Erdos273.reciprocal_prefixes_04).2.1

private theorem checked_fourth_3_2_1_4 : fourthCertificate 3 2 1 4 = true :=
  (Erdos273.reciprocal_prefixes_04).2.2.1

private theorem checked_triple_3_2_1 : tripleCertificate 3 2 1 = true := by
  apply joinFourth
  intro h
  refine checkedFourthRow (limit := 5) (by decide +kernel) ?_ h
  intro x hx
  interval_cases x
  · exact checked_fourth_3_2_1_0
  · exact checked_fourth_3_2_1_1
  · exact checked_fourth_3_2_1_2
  · exact checked_fourth_3_2_1_3
  · exact checked_fourth_3_2_1_4

private theorem checked_triple_3_2_2 : tripleCertificate 3 2 2 = true :=
  (Erdos273.reciprocal_prefixes_04).2.2.2.1

private theorem checked_triple_3_2_3 : tripleCertificate 3 2 3 = true :=
  (Erdos273.reciprocal_prefixes_04).2.2.2.2.1

private theorem checked_triple_3_2_4 : tripleCertificate 3 2 4 = true :=
  (Erdos273.reciprocal_prefixes_04).2.2.2.2.2.1

private theorem checked_triple_3_2_5 : tripleCertificate 3 2 5 = true :=
  (Erdos273.reciprocal_prefixes_04).2.2.2.2.2.2.1

private theorem checked_triple_3_2_6 : tripleCertificate 3 2 6 = true :=
  (Erdos273.reciprocal_prefixes_04).2.2.2.2.2.2.2

private theorem checked_pair_3_2 : pairCertificatePublic 3 2 = true := by
  apply joinTriples
  intro g
  refine checkedTripleRow (limit := 7) (by decide +kernel) ?_ g
  intro x hx
  interval_cases x
  · exact checked_triple_3_2_0
  · exact checked_triple_3_2_1
  · exact checked_triple_3_2_2
  · exact checked_triple_3_2_3
  · exact checked_triple_3_2_4
  · exact checked_triple_3_2_5
  · exact checked_triple_3_2_6

private theorem checked_pair_3_3 : pairCertificatePublic 3 3 = true :=
  Erdos273.reciprocal_prefixes_05

private theorem checked_pair_3_4 : pairCertificatePublic 3 4 = true :=
  (Erdos273.reciprocal_prefixes_06).1

private theorem checked_pair_3_5 : pairCertificatePublic 3 5 = true :=
  (Erdos273.reciprocal_prefixes_06).2.1

private theorem checked_pair_3_6 : pairCertificatePublic 3 6 = true :=
  (Erdos273.reciprocal_prefixes_06).2.2.1

private theorem checked_pair_3_7 : pairCertificatePublic 3 7 = true :=
  (Erdos273.reciprocal_prefixes_06).2.2.2.1

private theorem checked_pair_3_8 : pairCertificatePublic 3 8 = true :=
  (Erdos273.reciprocal_prefixes_06).2.2.2.2.1

private theorem checked_pair_3_9 : pairCertificatePublic 3 9 = true :=
  (Erdos273.reciprocal_prefixes_06).2.2.2.2.2.1

private theorem checked_pair_3_10 : pairCertificatePublic 3 10 = true :=
  (Erdos273.reciprocal_prefixes_06).2.2.2.2.2.2.1

private theorem checked_pair_3_11 : pairCertificatePublic 3 11 = true :=
  (Erdos273.reciprocal_prefixes_06).2.2.2.2.2.2.2.1

private theorem checked_row_3 (f : ℕ) : pairCertificatePublic 3 f = true := by
  refine widenRowPublic (limit := 12) (by decide +kernel) ?_ f
  intro k hk
  interval_cases k
  · exact checked_pair_3_0
  · exact checked_pair_3_1
  · exact checked_pair_3_2
  · exact checked_pair_3_3
  · exact checked_pair_3_4
  · exact checked_pair_3_5
  · exact checked_pair_3_6
  · exact checked_pair_3_7
  · exact checked_pair_3_8
  · exact checked_pair_3_9
  · exact checked_pair_3_10
  · exact checked_pair_3_11

private theorem checked_pair_4_0 : pairCertificatePublic 4 0 = true :=
  (Erdos273.reciprocal_prefixes_06).2.2.2.2.2.2.2.2.1

private theorem checked_pair_4_1 : pairCertificatePublic 4 1 = true :=
  (Erdos273.reciprocal_prefixes_06).2.2.2.2.2.2.2.2.2

private theorem checked_pair_4_2 : pairCertificatePublic 4 2 = true :=
  Erdos273.reciprocal_prefixes_07

private theorem checked_pair_4_3 : pairCertificatePublic 4 3 = true :=
  (Erdos273.reciprocal_prefixes_08).1

private theorem checked_pair_4_4 : pairCertificatePublic 4 4 = true :=
  (Erdos273.reciprocal_prefixes_08).2.1

private theorem checked_pair_4_5 : pairCertificatePublic 4 5 = true :=
  (Erdos273.reciprocal_prefixes_08).2.2.1

private theorem checked_pair_4_6 : pairCertificatePublic 4 6 = true :=
  (Erdos273.reciprocal_prefixes_08).2.2.2.1

private theorem checked_pair_4_7 : pairCertificatePublic 4 7 = true :=
  (Erdos273.reciprocal_prefixes_08).2.2.2.2.1

private theorem checked_pair_4_8 : pairCertificatePublic 4 8 = true :=
  (Erdos273.reciprocal_prefixes_08).2.2.2.2.2.1

private theorem checked_pair_4_9 : pairCertificatePublic 4 9 = true :=
  (Erdos273.reciprocal_prefixes_08).2.2.2.2.2.2.1

private theorem checked_pair_4_10 : pairCertificatePublic 4 10 = true :=
  (Erdos273.reciprocal_prefixes_08).2.2.2.2.2.2.2.1

private theorem checked_pair_4_11 : pairCertificatePublic 4 11 = true :=
  (Erdos273.reciprocal_prefixes_08).2.2.2.2.2.2.2.2

private theorem checked_row_4 (f : ℕ) : pairCertificatePublic 4 f = true := by
  refine widenRowPublic (limit := 12) (by decide +kernel) ?_ f
  intro k hk
  interval_cases k
  · exact checked_pair_4_0
  · exact checked_pair_4_1
  · exact checked_pair_4_2
  · exact checked_pair_4_3
  · exact checked_pair_4_4
  · exact checked_pair_4_5
  · exact checked_pair_4_6
  · exact checked_pair_4_7
  · exact checked_pair_4_8
  · exact checked_pair_4_9
  · exact checked_pair_4_10
  · exact checked_pair_4_11

private theorem checked_row_5 : ∀ f : ℕ, pairCertificatePublic 5 f = true :=
  Erdos273.reciprocal_prefixes_09

private theorem checked_row_6 : ∀ f : ℕ, pairCertificatePublic 6 f = true :=
  Erdos273.reciprocal_prefixes_10

private theorem checked_row_7 : ∀ f : ℕ, pairCertificatePublic 7 f = true :=
  (Erdos273.reciprocal_prefixes_11).1

private theorem checked_row_8 : ∀ f : ℕ, pairCertificatePublic 8 f = true :=
  (Erdos273.reciprocal_prefixes_11).2.1

private theorem checked_row_9 : ∀ f : ℕ, pairCertificatePublic 9 f = true :=
  (Erdos273.reciprocal_prefixes_11).2.2.1

private theorem checked_row_10 : ∀ f : ℕ, pairCertificatePublic 10 f = true :=
  (Erdos273.reciprocal_prefixes_11).2.2.2.1

private theorem checked_row_11 : ∀ f : ℕ, pairCertificatePublic 11 f = true :=
  (Erdos273.reciprocal_prefixes_11).2.2.2.2.1

private theorem checked_row_12 : ∀ f : ℕ, pairCertificatePublic 12 f = true :=
  (Erdos273.reciprocal_prefixes_11).2.2.2.2.2.1

private theorem checked_row_13 : ∀ f : ℕ, pairCertificatePublic 13 f = true :=
  (Erdos273.reciprocal_prefixes_11).2.2.2.2.2.2.1

private theorem checked_row_14 : ∀ f : ℕ, pairCertificatePublic 14 f = true :=
  (Erdos273.reciprocal_prefixes_11).2.2.2.2.2.2.2.1

private theorem checked_row_15 : ∀ f : ℕ, pairCertificatePublic 15 f = true :=
  (Erdos273.reciprocal_prefixes_11).2.2.2.2.2.2.2.2.1

private theorem checked_row_16 : ∀ f : ℕ, pairCertificatePublic 16 f = true :=
  (Erdos273.reciprocal_prefixes_11).2.2.2.2.2.2.2.2.2.1

private theorem checked_row_17 : ∀ f : ℕ, pairCertificatePublic 17 f = true :=
  (Erdos273.reciprocal_prefixes_11).2.2.2.2.2.2.2.2.2.2.1

private theorem checked_row_18 : ∀ f : ℕ, pairCertificatePublic 18 f = true :=
  (Erdos273.reciprocal_prefixes_11).2.2.2.2.2.2.2.2.2.2.2.1

private theorem checked_row_19 : ∀ f : ℕ, pairCertificatePublic 19 f = true :=
  (Erdos273.reciprocal_prefixes_11).2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem checked_row_20 : ∀ f : ℕ, pairCertificatePublic 20 f = true :=
  (Erdos273.reciprocal_prefixes_11).2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem checked_row_21 : ∀ f : ℕ, pairCertificatePublic 21 f = true :=
  (Erdos273.reciprocal_prefixes_11).2.2.2.2.2.2.2.2.2.2.2.2.2.2

private theorem checked (e : ℕ) (he : e < 22) : exponentCertificate e = true := by
  apply fromPairPublic
  intro f
  interval_cases e
  · exact checked_row_0 f
  · exact checked_row_1 f
  · exact checked_row_2 f
  · exact checked_row_3 f
  · exact checked_row_4 f
  · exact checked_row_5 f
  · exact checked_row_6 f
  · exact checked_row_7 f
  · exact checked_row_8 f
  · exact checked_row_9 f
  · exact checked_row_10 f
  · exact checked_row_11 f
  · exact checked_row_12 f
  · exact checked_row_13 f
  · exact checked_row_14 f
  · exact checked_row_15 f
  · exact checked_row_16 f
  · exact checked_row_17 f
  · exact checked_row_18 f
  · exact checked_row_19 f
  · exact checked_row_20 f
  · exact checked_row_21 f

end Erdos273

theorem solution (L : ℕ) (hL : L < 8000000) (hC : L ∉ candidates) :
    (∑ d ∈ (Nat.divisors L).filter (fun d => (d + 1).Prime ∧ 4 ≤ d), (1 : ℚ) / d) < 1 :=
  Erdos273.solveWithChecks Erdos273.checked L hL hC
