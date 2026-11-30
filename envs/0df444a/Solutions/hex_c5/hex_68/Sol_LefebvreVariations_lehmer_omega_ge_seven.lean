-- Prove2me | solution 1 for LefebvreVariations.lehmer_omega_ge_seven
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-30T13:06:01.816074+00:00
-- url     : https://prove2.me/submissions/8286ce15-e27f-4565-aad0-55fb81f7c024

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum


open scoped BigOperators

private theorem index_two {n : Nat} (hn : 1 < n)
    (hcomp : ¬ Nat.Prime n) (h : Nat.totient n ∣ n - 1)
    (hcard : n.primeFactors.card ≤ 13) :
    Odd n ∧ Squarefree n ∧ 3 ∉ n.primeFactors ∧ n = 2 * n.totient + 1 := by
  have hnpos : 0 < n := by omega
  have hn2 : 2 < n := by
    have : n ≠ 2 := fun he => hcomp (he ▸ Nat.prime_two)
    omega
  have hodd : Odd n := by
    have he := (Nat.totient_even hn2).two_dvd.trans h
    rw [Nat.odd_iff]
    omega
  have noCommon {p : ℕ} (hp : p.Prime) (hd : p ∣ n) : ¬ p ∣ n.totient := by
    intro hpd
    have hdiff := Nat.dvd_sub hd (hpd.trans h)
    rw [show n - (n - 1) = 1 by omega] at hdiff
    exact hp.not_dvd_one hdiff
  have hsq : Squarefree n := by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro p hp hpp
    have hφ := Nat.totient_dvd_of_dvd hpp
    rw [Nat.totient_mul_of_prime_of_dvd hp (dvd_refl p)] at hφ
    exact noCommon hp ((dvd_mul_right p p).trans hpp) ((dvd_mul_right p _).trans hφ)
  have hprod := Nat.prod_primeFactors_of_squarefree hsq
  have hphi : n.totient = ∏ p ∈ n.primeFactors, (p - 1) := by
    rw [Nat.totient_eq_div_primeFactors_mul, hprod, Nat.div_self hnpos, one_mul]
  have hno2 : 2 ∉ n.primeFactors := by
    intro hp
    have := Nat.dvd_of_mem_primeFactors hp
    have := Nat.odd_iff.mp hodd
    omega

  -- The integer quotient lies strictly below the Euler product for n/φ(n).
  let R (p : ℕ) : ℚ := (p : ℚ) / ((p - 1 : ℕ) : ℚ)
  have ratio : (∏ p ∈ n.primeFactors, R p) = (n : ℚ) / n.totient := by
    have hnum : (∏ p ∈ n.primeFactors, (p : ℚ)) = (n : ℚ) :=
      (Nat.cast_prod (R := ℚ) (fun p : ℕ => p) n.primeFactors).symm.trans
        (congrArg (fun m : ℕ => (m : ℚ)) hprod)
    simp only [R, Finset.prod_div_distrib, hnum, ← Nat.cast_prod, ← hphi]
  obtain ⟨k, hk⟩ := h
  have hk2 : 2 ≤ k := by
    have hk0 : k ≠ 0 := by
      rintro rfl
      simp at hk
      omega
    have hk1 : k ≠ 1 := by
      rintro rfl
      exact hcomp ((Nat.totient_eq_iff_prime hnpos).mp (by simpa using hk.symm))
    omega
  have hklt : (k : ℚ) < ∏ p ∈ n.primeFactors, R p := by
    rw [ratio]
    have hpos : (0 : ℚ) < n.totient := by exact_mod_cast Nat.totient_pos.mpr hnpos
    apply (lt_div_iff₀ hpos).mpr
    exact_mod_cast (show k * n.totient < n by rw [Nat.mul_comm, ← hk]; omega)

  -- Remove 3 temporarily. Normalize the other Euler factors at 23/22.
  let small : Finset ℕ := {5, 7, 11, 13, 17, 19}
  let excess (p : ℕ) : ℚ := R p / (23 / 22)
  have excessNonneg (p : ℕ) : 0 ≤ excess p := by
    exact div_nonneg (div_nonneg (Nat.cast_nonneg p) (Nat.cast_nonneg (p - 1))) (by norm_num : (0 : ℚ) ≤ 23 / 22)
  have excessLarge (p : ℕ) (hp : 23 ≤ p) : excess p ≤ 1 := by
    have hpq : (23 : ℚ) ≤ p := by exact_mod_cast hp
    dsimp [excess, R]
    rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
    apply (div_le_iff₀ (by norm_num : (0 : ℚ) < 23 / 22)).mpr
    rw [one_mul]
    apply (div_le_iff₀ (by linarith : (0 : ℚ) < (p : ℚ) - 1)).mpr
    linarith
  have excessSmall (p : ℕ) (hp : p ∈ small) : 1 ≤ excess p := by
    simp only [small, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [excess, R]
  have smallPrimes : ∀ p : Fin 23, p.val.Prime → p.val ≠ 2 → p.val ≠ 3 →
      p.val ∈ small := by decide
  have bound (s : Finset ℕ) (hs : s ⊆ n.primeFactors) (h3 : 3 ∉ s)
      (hc : s.card ≤ 13) : (∏ p ∈ s, R p) < 8 / 3 := by
    have comp : (∏ p ∈ s, excess p) ≤ ∏ p ∈ small, excess p := by
      calc
        _ ≤ ∏ p ∈ s ∩ small, excess p := by
          apply Finset.prod_le_prod_of_subset_of_le_one Finset.inter_subset_left
            (fun p _ => excessNonneg p)
          intro p hp hout
          apply excessLarge
          by_contra! hshort
          have hp2 : p ≠ 2 := fun he => hno2 (he ▸ hs hp)
          have hp3 : p ≠ 3 := fun he => h3 (he ▸ hp)
          exact hout (Finset.mem_inter.mpr ⟨hp, smallPrimes ⟨p, hshort⟩
            (Nat.prime_of_mem_primeFactors (hs hp)) hp2 hp3⟩)
        _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le Finset.inter_subset_right
          (fun p _ => excessNonneg p) (fun p hp _ => excessSmall p hp)
    have normalized : (∏ p ∈ s, R p) / (23 / 22 : ℚ) ^ s.card ≤
        ∏ p ∈ small, excess p := by
      simpa only [excess, Finset.prod_div_distrib, Finset.prod_const, div_pow] using comp
    calc
      _ ≤ (∏ p ∈ small, excess p) * (23 / 22 : ℚ) ^ s.card :=
        (div_le_iff₀ (by positivity)).mp normalized
      _ ≤ (∏ p ∈ small, excess p) * (23 / 22 : ℚ) ^ 13 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hc)
          (Finset.prod_nonneg (fun p _ => excessNonneg p))
      _ < 8 / 3 := by norm_num [small, excess, R, Finset.prod_insert]

  by_cases h3 : 3 ∈ n.primeFactors
  · have hrest := bound (n.primeFactors.erase 3) (Finset.erase_subset _ _)
        (Finset.notMem_erase _ _) (Finset.card_erase_le.trans hcard)
    have hupper : (∏ p ∈ n.primeFactors, R p) < 4 := by
      rw [← Finset.mul_prod_erase _ R h3, show R 3 = 3 / 2 by norm_num [R]]
      linarith
    have hklt4 : k < 4 := by exact_mod_cast hklt.trans hupper

    -- Modulo three, every remaining prime contributes a factor 1 to the totient.
    have hd3 := Nat.dvd_of_mem_primeFactors h3
    have hnot := noCommon Nat.prime_three hd3
    have hmod (p : ℕ) (hp : p ∈ n.primeFactors.erase 3) : (p - 1) % 3 = 1 := by
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hp
      have pp := Nat.prime_of_mem_primeFactors hmem
      have hd := Nat.dvd_of_mem_primeFactors hmem
      have hpred : p - 1 ∣ n.totient := by
        simpa only [Nat.totient_prime pp] using Nat.totient_dvd_of_dvd hd
      have hne0 : ¬ 3 ∣ p := fun hdvd =>
        hne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp hdvd).symm
      have hne1 : ¬ 3 ∣ p - 1 := fun hdvd => hnot (hdvd.trans hpred)
      omega
    have hrestMod : (∏ p ∈ n.primeFactors.erase 3, (p - 1)) % 3 = 1 := by
      rw [Finset.prod_nat_mod, Finset.prod_congr rfl hmod, Finset.prod_const_one]
      decide
    have hphiMod : n.totient % 3 = 2 := by
      rw [hphi, ← Finset.mul_prod_erase _ (fun p : ℕ => p - 1) h3, Nat.mul_mod, hrestMod]
    have hkCase : k = 2 ∨ k = 3 := by omega
    rcases hkCase with rfl | rfl <;> omega
  · have hsmall := bound n.primeFactors (fun _ hp => hp) h3 hcard
    have hklt3 : k < 3 := by
      have hkq := hklt.trans hsmall
      exact_mod_cast (show (k : ℚ) < 3 by linarith)
    have hkeq : k = 2 := by omega
    subst k
    exact ⟨hodd, hsq, h3, by omega⟩

-- Each block covers at most 64 consecutive integers.
private def intervalAll (lo hi : ℕ) (f : ℕ → Bool) : Bool :=
  (List.range ((hi - lo) / 64 + 1)).all fun i =>
    let start := lo + i * 64
    (List.range' start (min 64 (hi + 1 - start))).all f

-- Once 5 divides the prefix, a larger prime and its predecessor are both
-- coprime to 5. Primality also excludes multiples of 2 and 3.
private def primeInterval (a lo hi : ℕ) (f : ℕ → Bool) : Bool :=
  if hi < lo then true
  else if a % 5 == 0 && 5 < lo then
    intervalAll (lo / 30) (hi / 30) fun block =>
      let test := fun offset =>
        let p := 30 * block + offset
        p < lo || hi < p || f p
      [7, 13, 17, 19, 23, 29].all test
  else intervalAll lo hi f

-- A prime passes every trial divisor other than itself.
private def trialPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29]
private def passes (p : ℕ) : Bool :=
  trialPrimes.all fun t => p == t || p % t != 0

-- With one prime q left, (b-a)*q = b-1.
private def singleClear (lo a b : ℕ) : Bool :=
  (b - 1) % (b - a) != 0 || (b - 1) / (b - a) < lo

-- a is the prefix product, b is twice the prefix totient.
-- The length argument bounds the number of factors still available.
private def clear : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | 1, lo, a, b => singleClear lo a b
  | r + 2, lo, a, b =>
    singleClear lo a b &&
      primeInterval a (max lo (b / (b - a) + 1)) ((b * (r + 2) - 1) / (b - a)) fun p =>
        (r != 0 && (!passes p || a.gcd (p - 1) != 1)) ||
          clear (r + 1) (p + 1) (a * p) (b * (p - 1))

private theorem intervalAll_apply {lo hi p : ℕ} {f : ℕ → Bool}
    (h : intervalAll lo hi f = true) (hl : lo ≤ p) (hr : p ≤ hi) : f p = true := by
  let i := (p - lo) / 64
  have hi' : i < (hi - lo) / 64 + 1 := by dsimp [i]; omega
  have hb := List.all_eq_true.mp h i (List.mem_range.mpr hi')
  apply List.all_eq_true.mp hb p
  apply List.mem_range'_1.mpr
  dsimp [i]
  omega


private theorem primeInterval_apply {a lo hi p : ℕ} {f : ℕ → Bool}
    (h : primeInterval a lo hi f = true) (hl : lo ≤ p) (hr : p ≤ hi)
    (hp : Nat.Prime p) (hg : a.gcd (p - 1) = 1) : f p = true := by
  unfold primeInterval at h
  split at h
  · omega
  split at h
  · rename_i hcond
    obtain ⟨ha, hlo⟩ := Bool.and_eq_true_iff.mp hcond
    have ha' : 5 ∣ a := Nat.dvd_of_mod_eq_zero (eq_of_beq ha)
    have hbig : 5 < p := lt_of_lt_of_le (of_decide_eq_true hlo) hl
    have hdvd (d : ℕ) (hd : 2 ≤ d) (hd' : d ≤ 5) : ¬ d ∣ p := by
      intro hm
      rcases (Nat.dvd_prime hp).mp hm with hm | hm <;> omega
    have h₂ := hdvd 2 (by decide) (by decide)
    have h₃ := hdvd 3 (by decide) (by decide)
    have h₅ := hdvd 5 (by decide) (by decide)
    have h₁ : ¬ 5 ∣ p - 1 := by
      intro hh
      have hk := Nat.dvd_gcd ha' hh
      rw [hg] at hk
      omega
    have table : ∀ i : Fin 30, ¬ 2 ∣ i.val → ¬ 3 ∣ i.val → ¬ 5 ∣ i.val →
        i.val % 5 ≠ 1 → i.val ∈ [7, 13, 17, 19, 23, 29] := by decide
    have hclass := table ⟨p % 30, by omega⟩ (by dsimp; omega) (by dsimp; omega)
      (by dsimp; omega) (by dsimp; omega)
    have hh := intervalAll_apply h (p := p / 30) (by omega) (by omega)
    have hit := List.all_eq_true.mp hh (p % 30) hclass
    simpa [Nat.div_add_mod, Nat.not_lt.mpr hl, Nat.not_lt.mpr hr] using hit
  · exact intervalAll_apply h hl hr

private theorem passes_prime {p : ℕ} (hp : p.Prime) : passes p = true := by
  apply List.all_eq_true.mpr
  intro t ht
  have ht' : 2 ≤ t := by
    have h : trialPrimes.all (fun d => decide (2 ≤ d)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp h t ht)
  by_cases heq : p = t
  · simp [heq]
  · have hmod : p % t ≠ 0 := by
      intro h
      rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h) with h | h <;> omega
    simp [hmod]

private def predProd (xs : List ℕ) : ℕ := (xs.map (· - 1)).prod

private theorem predProd_cons (p : ℕ) (xs : List ℕ) :
    predProd (p :: xs) = (p - 1) * predProd xs := rfl

private theorem products_ordered (xs : List ℕ) (hp : ∀ q ∈ xs, 2 ≤ q) :
    0 < xs.prod ∧ predProd xs ≤ xs.prod ∧ (xs ≠ [] → predProd xs < xs.prod) := by
  induction xs with
  | nil => simp [predProd]
  | cons q qs ih =>
    obtain ⟨hpos, hle, _⟩ := ih (fun t ht => hp t (.tail _ ht))
    have hq := hp q (.head _)
    have hstrict : (q - 1) * predProd qs < q * qs.prod :=
      (Nat.mul_le_mul_left _ hle).trans_lt (Nat.mul_lt_mul_of_pos_right (by omega) hpos)
    exact ⟨Nat.mul_pos (by omega) hpos, hstrict.le, fun _ => hstrict⟩

-- A union bound for the factors removed in the Euler product.
private theorem tail_bound (p : ℕ) (hp : 0 < p) (xs : List ℕ)
    (hx : ∀ q ∈ xs, p ≤ q) :
    p * xs.prod ≤ p * predProd xs + xs.length * xs.prod := by
  induction xs with
  | nil => simp [predProd]
  | cons q qs ih =>
    have hq := hx q (.head _)
    have htail := ih (fun t ht => hx t (.tail _ ht))
    have split : q - 1 + 1 = q := by omega
    simp only [List.prod_cons, predProd_cons, List.length_cons]
    calc
      p * (q * qs.prod) = (q - 1) * (p * qs.prod) + p * qs.prod := by
        conv_lhs => rw [← split]
        simp [Nat.add_mul, Nat.mul_add, Nat.mul_left_comm]
      _ ≤ (q - 1) * (p * predProd qs + qs.length * qs.prod) + q * qs.prod :=
        Nat.add_le_add (Nat.mul_le_mul_left _ htail) (Nat.mul_le_mul_right _ hq)
      _ ≤ p * ((q - 1) * predProd qs) + (qs.length + 1) * (q * qs.prod) := by
        nlinarith only [Nat.mul_le_mul_right (qs.length * qs.prod) (Nat.sub_le q 1)]

private theorem next_upper {p r a b : ℕ} {xs : List ℕ}
    (hp : 0 < p) (hab : a < b) (hlen : xs.length ≤ r) (hmin : ∀ q ∈ xs, p ≤ q)
    (eqn : a * xs.prod = b * predProd xs + 1) :
    p ≤ (b * r - 1) / (b - a) := by
  have bound := Nat.mul_le_mul_left b (tail_bound p hp xs hmin)
  have scaled := congrArg (fun z => p * z) eqn
  change p * (a * xs.prod) = p * (b * predProd xs + 1) at scaled
  have strict : b * p * xs.prod < (a * p + b * xs.length) * xs.prod := by
    nlinarith only [bound, scaled, hp]
  have cancel := Nat.lt_of_mul_lt_mul_right strict
  have hx : a * p + (b - a) * p = b * p := by
    rw [← Nat.add_mul, Nat.add_sub_of_le hab.le]
  have hr := Nat.mul_le_mul_left b hlen
  apply (Nat.le_div_iff_mul_le (by omega)).mpr
  rw [Nat.mul_comm]
  omega

private theorem single_fails {a b p lo : ℕ} (hab : a < b) (hp : 2 ≤ p) (hlo : lo ≤ p)
    (heq : a * p = b * (p - 1) + 1) : singleClear lo a b = false := by
  have h₁ : b * (p - 1) + b = b * p := by
    rw [← Nat.mul_succ, show (p - 1).succ = p by omega]
  have h₂ : p * (b - a) + a * p = b * p := by
    rw [Nat.mul_comm p, ← Nat.add_mul, Nat.sub_add_cancel hab.le]
  have hd : 0 < b - a := by omega
  have h : b - 1 = p * (b - a) := by omega
  have hm : (b - 1) % (b - a) = 0 := Nat.mod_eq_zero_of_dvd ⟨p, by simpa [Nat.mul_comm] using h⟩
  have hq := Nat.div_eq_of_eq_mul_left hd h
  simp [singleClear, hm, hq, Nat.not_lt.mpr hlo]

private theorem excludes {r lo a b : ℕ} {xs : List ℕ} (hab : a < b) (hb : 2 ≤ b)
    (hne : xs ≠ []) (hlen : xs.length ≤ r) (hlo : ∀ q ∈ xs, lo ≤ q)
    (hp : ∀ q ∈ xs, Nat.Prime q) (hs : xs.Pairwise (· < ·))
    (heq : a * xs.prod = b * predProd xs + 1) (hc : clear r lo a b = true) : False := by
  induction r generalizing lo a b xs with
  | zero =>
    have : xs.length = 0 := by omega
    exact hne (List.length_eq_zero_iff.mp this)
  | succ r ih =>
    cases xs with
    | nil => exact hne rfl
    | cons p qs =>
      have pp := hp p (.head _)
      have hp2 := pp.two_le
      have headLo := hlo p (.head _)
      have hqpr (q : ℕ) (hq : q ∈ qs) := hp q (.tail _ hq)
      obtain ⟨hlt, hsorted⟩ := List.pairwise_cons.mp hs
      by_cases hempty : qs = []
      · subst qs
        have hfinal := single_fails hab hp2 headLo (by simpa [predProd] using heq)
        cases r <;> simp [clear, hfinal] at hc
      · have hlen' : qs.length ≤ r := by simpa using hlen
        cases r with
        | zero => exact hempty (List.length_eq_zero_iff.mp (by omega))
        | succ k =>
          have hnext : a * p * qs.prod = b * (p - 1) * predProd qs + 1 := by
            simpa only [List.prod_cons, predProd_cons, Nat.mul_assoc] using heq
          have hb' : 2 ≤ b * (p - 1) := hb.trans (Nat.le_mul_of_pos_right _ (by omega))
          obtain ⟨_, _, hprod⟩ := products_ordered qs (fun q hq => (hqpr q hq).two_le)
          have hab' : a * p < b * (p - 1) := by
            by_contra! hle
            have h := Nat.mul_le_mul hle (show predProd qs + 1 ≤ qs.prod from hprod hempty)
            rw [Nat.mul_add, Nat.mul_one] at h
            omega
          have hlow : b / (b - a) < p := by
            apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
            have h₁ : b * (p - 1) + b = b * p := by
              rw [← Nat.mul_succ, show (p - 1).succ = p by omega]
            have h₂ : p * (b - a) + a * p = b * p := by
              rw [Nat.mul_comm p, ← Nat.add_mul, Nat.sub_add_cancel hab.le]
            omega
          have hhigh := next_upper (p := p) (by omega) hab hlen
            (by simpa only [List.forall_mem_cons] using And.intro (le_refl p)
                  (fun q hq => (hlt q hq).le)) heq
          have hcop : a.gcd (p - 1) = 1 := by
            let g := a.gcd (p - 1)
            have hl : g ∣ a * p * qs.prod :=
              dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _) _
            have hr : g ∣ b * (p - 1) * predProd qs :=
              dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _) _
            rw [hnext] at hl
            exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_right hr).mp hl)
          have hall := (Bool.and_eq_true_iff.mp hc).2
          have step := primeInterval_apply hall (max_le headLo hlow) hhigh pp hcop
          have cert : clear (k + 1) (p + 1) (a * p) (b * (p - 1)) = true := by
            simpa [passes_prime pp, hcop] using step
          exact ih hab' hb' hempty hlen' (fun q hq => hlt q hq) hqpr hsorted hnext cert

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
private theorem root_clear : clear 6 5 1 2 = true := by decide +kernel


set_option autoImplicit false
namespace LefebvreVariations

theorem _root_.solution {n : Nat} (hn : 1 < n) (hcomp : ¬ Nat.Prime n)
    (hodd : Odd n) (hsq : Squarefree n) (h : Nat.totient n ∣ n - 1) :
    7 ≤ (Nat.primeFactors n).card := by
  by_contra! hlt
  have hsmall : n.primeFactors.card ≤ 6 := by omega
  have hcard : n.primeFactors.card ≤ 13 := by omega
  obtain ⟨hodd, hsq, hthree, heq⟩ := index_two hn hcomp h hcard
  let xs := n.primeFactors.sort
  have prodMap (f : ℕ → ℕ) : (xs.map f).prod = n.primeFactors.prod f := by
    rw [← List.prod_toFinset f (n.primeFactors.sort_nodup (· ≤ ·)), Finset.sort_toFinset]
  have hprod := Nat.prod_primeFactors_of_squarefree hsq
  have hxs : xs.prod = n := by simpa using (prodMap id).trans hprod
  have hphi : predProd xs = n.totient := by
    rw [predProd, prodMap, Nat.totient_eq_div_primeFactors_mul, hprod,
      Nat.div_self (by omega : 0 < n), one_mul]
  have mem {p : ℕ} (hp : p ∈ xs) : p ∈ n.primeFactors := by
    simpa only [xs, Finset.mem_sort] using hp
  have hmin (p : ℕ) (hp : p ∈ xs) : 5 ≤ p := by
    have hm := mem hp
    have pp := Nat.prime_of_mem_primeFactors hm
    have hd := Nat.dvd_of_mem_primeFactors hm
    have ht := Nat.odd_iff.mp hodd
    have h2 := pp.two_le
    have h4 : p ≠ 4 := by rintro rfl; exact (by decide : ¬ Nat.Prime 4) pp
    have h3 : p ≠ 3 := fun h => hthree (h ▸ hm)
    by_contra! hlt
    have hpeq : p = 2 := by omega
    subst p
    omega
  apply excludes (lo := 5) (a := 1) (b := 2) (xs := xs) (by decide) (by decide)
    (by intro he; rw [he, List.prod_nil] at hxs; omega)
    (by simpa [xs] using hsmall) hmin (fun _ hp => Nat.prime_of_mem_primeFactors (mem hp))
    n.primeFactors.sortedLT_sort.pairwise
    (by rw [hxs, hphi, Nat.one_mul]; exact heq) root_clear


end LefebvreVariations

/-
Adapted from the accepted Prove2.me proof of LehmerTotient.cohen_hagis_bound at https://prove2.me/theorems/640e7d21-d3b9-4f6c-ab0c-d52c0063975b. The finite search bound is reduced to six factors.
-/
