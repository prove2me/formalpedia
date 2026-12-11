-- Prove2me | solution 1 for Prove2MeErdos1095.finite_witness_100001_104000000
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T19:51:55.706282+00:00
-- url     : https://prove2.me/submissions/c0cfdc98-44ef-4a5b-864d-d7d0abe99602

import Mathlib
import Theorems.hex_24.hex_21.Thm_Prove2MeErdos1095_prime_interval_counts_7688952_56527195
import Theorems.hex_0b.hex_8e.Thm_Prove2MeErdos1095_prime_interval_counts_56527195_103999999
set_option linter.all false

/-! Supporting lemmas for the Erdős–Selfridge least common multiple bound. -/

private lemma coprime_factorial_iff (n k : ℕ) :
    k.factorial.Coprime (n.choose k) ↔
      ∀ p : ℕ, p.Prime → p ∣ n.choose k → k < p := by
  constructor
  · intro h p hp hpd
    by_contra! hpk
    exact (Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨p, hp, hp.dvd_factorial.mpr hpk, hpd⟩) h
  · intro h
    apply Nat.coprime_of_dvd
    intro p hp hpf hpd
    exact (not_lt_of_ge (hp.dvd_factorial.mp hpf)) (h p hp hpd)

private lemma small_classification_fin (k : Fin 7) :
    (∃ n : Fin 60, (k : ℕ) + 1 < (n : ℕ) ∧
      (n : ℕ) < Nat.lcmUpto (k : ℕ) ∧
      (k : ℕ).factorial.Coprime (Nat.fast_choose (n : ℕ) (k : ℕ))) ↔
      k = 4 ∨ k = 5 := by
  revert k
  decide +kernel

private lemma small_lcm_le (k : Fin 7) : Nat.lcmUpto (k : ℕ) ≤ 60 := by
  revert k
  decide +kernel

private lemma small_classification (k : ℕ) (hk : k ≤ 6) :
    (∃ n : ℕ, k + 1 < n ∧ n < Nat.lcmUpto k ∧
      ∀ p : ℕ, p.Prime → p ∣ n.choose k → k < p) ↔ k = 4 ∨ k = 5 := by
  let i : Fin 7 := ⟨k, by omega⟩
  have hi : (i : ℕ) = k := rfl
  have hc := small_classification_fin i
  have hb : Nat.lcmUpto k ≤ 60 := small_lcm_le i
  simp only [← Nat.choose_eq_fast_choose, coprime_factorial_iff, hi] at hc
  constructor
  · rintro ⟨n, hkn, hnl, hp⟩
    rcases hc.mp ⟨⟨n, hnl.trans_le hb⟩, hkn, hnl, hp⟩ with h | h
    · exact Or.inl (congrArg Fin.val h)
    · exact Or.inr (congrArg Fin.val h)
  · intro h
    have hij : i = 4 ∨ i = 5 := h.imp (fun h4 => Fin.ext h4) (fun h5 => Fin.ext h5)
    obtain ⟨n, hkn, hnl, hp⟩ := hc.mpr hij
    exact ⟨n, hkn, hnl, hp⟩

private lemma classification_of_large_witnesses
    (large : ∀ k : ℕ, 7 ≤ k → ∃ n : ℕ, k + 1 < n ∧ n < Nat.lcmUpto k ∧
      ∀ p : ℕ, p.Prime → p ∣ n.choose k → k < p)
    (k : ℕ) (hk : 2 ≤ k) :
    (∃ n : ℕ, k + 1 < n ∧ n < (Finset.Icc 1 k).lcm id ∧
      ∀ p : ℕ, p.Prime → p ∣ n.choose k → k < p) ↔ k ≠ 2 ∧ k ≠ 3 ∧ k ≠ 6 := by
  change (∃ n : ℕ, k + 1 < n ∧ n < Nat.lcmUpto k ∧
    ∀ p : ℕ, p.Prime → p ∣ n.choose k → k < p) ↔ _
  by_cases h : k ≤ 6
  · rw [small_classification k h]
    omega
  · exact iff_of_true (large k (by omega)) (by omega)

/-- The sufficient digit comparison in Lucas’s theorem. -/
private lemma not_dvd_choose_of_digits {p n k a : ℕ} (hp : p.Prime)
    (hk : k < p ^ a) (hd : ∀ j < a, k / p ^ j % p ≤ n / p ^ j % p) :
    ¬ p ∣ n.choose k := by
  let _ : Fact p.Prime := ⟨hp⟩
  induction a generalizing n k with
  | zero =>
      have : k = 0 := by simpa using hk
      simp [this, hp.ne_one]
  | succ a ih =>
      have hmod := Choose.choose_modEq_choose_mod_mul_choose_div_nat
        (p := p) (n := n) (k := k)
      have hlo : k % p ≤ n % p := by simpa using hd 0 (by omega)
      have hhi : k / p < p ^ a := by
        apply (Nat.div_lt_iff_lt_mul hp.pos).2
        simpa [pow_succ] using hk
      have hih : ¬ p ∣ (n / p).choose (k / p) := by
        apply ih hhi
        intro j hj
        rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_succ']
        exact hd (j + 1) (by omega)
      have hlow : ¬ p ∣ (n % p).choose (k % p) := by
        intro h
        have hfactor := hp.factorization_pos_of_dvd (Nat.choose_pos hlo).ne' h
        rw [Nat.factorization_choose_eq_zero_of_lt (Nat.mod_lt n hp.pos)] at hfactor
        exact (Nat.lt_irrefl 0) hfactor
      exact fun h => hp.not_dvd_mul hlow hih ((hmod.dvd_iff (dvd_refl p)).mp h)

private def digitCeiling (p u v : ℕ) : ℕ :=
  if u / p = v / p then v % p else p - 1

private lemma mod_le_digitCeiling {p u v x : ℕ} (hp : 0 < p) (hu : u ≤ x) (hv : x ≤ v) :
    x % p ≤ digitCeiling p u v := by
  unfold digitCeiling
  split_ifs with heq
  · have hx : x / p = v / p := le_antisymm (Nat.div_le_div_right hv) (heq ▸ Nat.div_le_div_right hu)
    have hadd := Nat.mod_add_div x p
    rw [hx] at hadd
    have hvadd := Nat.mod_add_div v p
    omega
  · have := Nat.mod_lt x hp
    omega

private lemma witness_interval {a b n k : ℕ} (hak : a ≤ k) (hkb : k ≤ b)
    (hlo : b + 1 < n) (hhi : n < Nat.lcmUpto a)
    (hd : ∀ p ∈ b.primesLE, ∀ j ≤ p.log b,
      digitCeiling p (max a p / p ^ j) (b / p ^ j) ≤ n / p ^ j % p) :
    k + 1 < n ∧ n < Nat.lcmUpto k ∧ ∀ p : ℕ, p.Prime → p ∣ n.choose k → k < p := by
  refine ⟨by omega, hhi.trans_le ?_, ?_⟩
  · apply Nat.le_of_dvd (Nat.lcmUpto_pos k)
    exact Finset.lcm_mono (Finset.Icc_subset_Icc_right hak)
  · intro p hp hpd
    by_contra! hpk
    have hpb : p ∈ b.primesLE := Nat.mem_primesLE.mpr ⟨hpk.trans hkb, hp⟩
    have hpow : k < p ^ (p.log b + 1) :=
      hkb.trans_lt (Nat.lt_pow_succ_log_self hp.one_lt b)
    apply not_dvd_choose_of_digits hp hpow _ hpd
    intro j hj
    refine (mod_le_digitCeiling hp.pos (Nat.div_le_div_right (max_le hak hpk))
      (Nat.div_le_div_right hkb)).trans (hd p hpb j (by omega))

private def certificatePrimes (b : ℕ) : List ℕ :=
  (List.range (b + 1)).filter (fun p => decide p.Prime)

private lemma certificatePrimes_nodup (b : ℕ) : (certificatePrimes b).Nodup :=
  List.nodup_range.filter _

private lemma certificatePrimes_mem {p b : ℕ} : p ∈ certificatePrimes b ↔ p ∈ b.primesLE := by
  simp [certificatePrimes, Nat.mem_primesLE]

private def markIndices (flags : ByteArray) (indices : List ℕ) : ByteArray :=
  indices.foldl (fun flags i => flags.set! i 0) flags

private lemma markIndices_size (flags : ByteArray) (indices : List ℕ) :
    (markIndices flags indices).size = flags.size := by
  induction indices generalizing flags with
  | nil => rfl
  | cons i indices ih =>
    change (markIndices (flags.set! i 0) indices).size = _
    rw [ih, ByteArray.size_set!]

private lemma markIndices_get (flags : ByteArray) (indices : List ℕ) (k : ℕ) (hk : k < flags.size) :
    (markIndices flags indices)[k]! = if k ∈ indices then 0 else flags[k]! := by
  induction indices generalizing flags with
  | nil => simp [markIndices]
  | cons i indices ih =>
    have hk0 : k < (flags.set! i 0).size := by simpa using hk
    change (markIndices (flags.set! i 0) indices)[k]! = _
    rw [ih _ hk0]
    by_cases hi : i = k
    · subst i
      simp [ByteArray.getElem!_set!_self _ _ _ hk]
    · by_cases hmem : k ∈ indices <;> simp [List.mem_cons, Ne.symm hi, hi, hmem]

private lemma fold_range {α : Type} (n : ℕ) (g : α → ℕ → α) (a : α) :
    (List.range n).foldl g a = n.fold (fun i _ acc => g acc i) a := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.foldl_append, Nat.fold_succ, ih]; rfl

private def makeFlags (n : ℕ) : ByteArray :=
  n.fold (fun _ _ flags => flags.push 1) (ByteArray.emptyWithCapacity n)

private lemma makeFlags_data (n : ℕ) : (makeFlags n).data = Array.replicate n 1 := by
  have h (cap k : ℕ) :
      (k.fold (fun _ _ (flags : ByteArray) => flags.push 1) (ByteArray.emptyWithCapacity cap)).data =
        Array.replicate k 1 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Nat.fold_succ, ByteArray.data_push, ih, Array.replicate_succ]
  exact h n n

private lemma makeFlags_size (n : ℕ) : (makeFlags n).size = n := by
  rw [← ByteArray.size_data, makeFlags_data, Array.size_replicate]

private lemma makeFlags_get (n k : ℕ) (h : k < n) : (makeFlags n)[k]! = 1 := by
  rw [getElem!_pos _ _ (by simpa only [makeFlags_size] using h)]
  change (makeFlags n).data[k]'(by simpa only [ByteArray.size_data, makeFlags_size] using h) = 1
  simp [makeFlags_data]

private def oddCompositeCount (B d : ℕ) : ℕ := (B / d + 2 - d) / 2

private def oddCompositeIndex (d j : ℕ) : ℕ := d * d / 2 + d * j

private lemma oddCompositeIndex_eq {d j : ℕ} :
    oddCompositeIndex d j = (d * (d + 2 * j)) / 2 := by
  unfold oddCompositeIndex
  rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm d 2, Nat.mul_assoc]
  omega

private def oddCompositeIndices (B d : ℕ) : List ℕ :=
  (List.range (oddCompositeCount B d)).map (oddCompositeIndex d)

private lemma oddCompositeIndices_mem {B d p : ℕ} (hd : 0 < d) (hdo : d % 2 = 1)
    (hpo : p % 2 = 1) (hpB : p ≤ B) :
    p / 2 ∈ oddCompositeIndices B d ↔ d * d ≤ p ∧ d ∣ p := by
  simp only [oddCompositeIndices, List.mem_map, List.mem_range, oddCompositeIndex_eq]
  constructor
  · rintro ⟨j, _, hj⟩
    have hodd : d * (d + 2 * j) % 2 = 1 := Nat.odd_mul_odd hdo (by omega)
    have heq : d * (d + 2 * j) = p := by omega
    rw [← heq]
    exact ⟨Nat.mul_le_mul_left _ (Nat.le_add_right _ _), dvd_mul_right _ _⟩
  · rintro ⟨hle, ⟨v, rfl⟩⟩
    have hleft : d ≤ v := Nat.le_of_mul_le_mul_left hle hd
    have hright : v ≤ B / d := (Nat.le_div_iff_mul_le hd).mpr (by simpa [Nat.mul_comm] using hpB)
    rw [Nat.mul_mod, hdo, Nat.one_mul, Nat.mod_mod] at hpo
    have heven : v = d + 2 * ((v - d) / 2) := by omega
    refine ⟨(v - d) / 2, ?_, ?_⟩
    · unfold oddCompositeCount
      omega
    · rw [← heven]

private def markOddMultiples (B : ℕ) (flags : ByteArray) (d : ℕ) : ByteArray :=
  (oddCompositeCount B d).fold (fun j _ acc => acc.set! (oddCompositeIndex d j) 0) flags

private lemma markOddMultiples_eq (B : ℕ) (flags : ByteArray) (d : ℕ) :
    markOddMultiples B flags d = markIndices flags (oddCompositeIndices B d) := by
  rw [markIndices, oddCompositeIndices, List.foldl_map, fold_range]
  rfl

private def oddSieveMark (B : ℕ) (flags : ByteArray) (trial : List ℕ) : ByteArray :=
  trial.foldl (markOddMultiples B) flags

private lemma oddSieveMark_get (B : ℕ) (flags : ByteArray) (trial : List ℕ) {k : ℕ}
    (hk : k < flags.size) :
    (oddSieveMark B flags trial)[k]! =
      if ∃ d ∈ trial, k ∈ oddCompositeIndices B d then 0 else flags[k]! := by
  induction trial generalizing flags with
  | nil => simp [oddSieveMark]
  | cons d trial ih =>
    change (oddSieveMark B (markOddMultiples B flags d) trial)[k]! = _
    rw [markOddMultiples_eq, ih _ (by simpa [markIndices_size] using hk), markIndices_get _ _ _ hk]
    simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left]
    by_cases h : k ∈ oddCompositeIndices B d <;> simp [h]

private def collectOddFlags (flags : ByteArray) (n : ℕ) : List ℕ :=
  (n.fold (fun i _ acc =>
    if 1 ≤ i ∧ flags[i]! = 1 then (2 * i + 1) :: acc else acc) ([] : List ℕ)).reverse

private lemma collectOddFlags_eq (flags : ByteArray) (n : ℕ) :
    collectOddFlags flags n =
      ((List.range n).filter (fun i => decide (1 ≤ i ∧ flags[i]! = 1))).map (fun i => 2 * i + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold collectOddFlags at ih ⊢
    rw [Nat.fold_succ, List.range_succ, List.filter_append, List.map_append]
    by_cases h : 1 ≤ n ∧ flags[n]! = 1
    · simp [h, ih]
    · simp [h, ih]

private def oddTrial (B : ℕ) : List ℕ :=
  (certificatePrimes B.sqrt).filter fun p => p % 2 = 1

private lemma oddTrial_mem {d B : ℕ} : d ∈ oddTrial B ↔ d ≤ B.sqrt ∧ d.Prime ∧ d % 2 = 1 := by
  simp [oddTrial, certificatePrimes_mem, Nat.mem_primesLE, and_assoc]

private def sievedPrimes (B : ℕ) : List ℕ :=
  if B < 2 then []
  else
    let n := (B + 1) / 2
    let flags := oddSieveMark B (makeFlags n) (oddTrial B)
    2 :: collectOddFlags flags n

private lemma certPrime_pairwise (B : ℕ) : (certificatePrimes B).Pairwise (· < ·) :=
  (List.pairwise_lt_range (n := B + 1)).filter _

private lemma collectOddFlags_pairwise (flags : ByteArray) (n : ℕ) :
    (collectOddFlags flags n).Pairwise (· < ·) := by
  rw [collectOddFlags_eq, List.pairwise_map]
  exact ((List.pairwise_lt_range (n := n)).filter _).imp (fun {a b} h => by omega)

private lemma sievedPrimes_eq (B : ℕ) : sievedPrimes B = certificatePrimes B := by
  refine List.Pairwise.eq_of_mem_iff ?_ (certPrime_pairwise B) ?_
  · unfold sievedPrimes
    split
    · simp
    · rw [List.pairwise_cons]
      refine ⟨?_, collectOddFlags_pairwise _ _⟩
      simp only [collectOddFlags_eq, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
      rintro _ ⟨i, ⟨_, hi, _⟩, rfl⟩
      omega
  · intro p
    rw [certificatePrimes_mem, Nat.mem_primesLE]
    by_cases hB : B < 2
    · simp only [sievedPrimes, if_pos hB, List.not_mem_nil, false_iff]
      exact fun h => by have := h.2.two_le; omega
    · simp only [sievedPrimes, if_neg hB, List.mem_cons, collectOddFlags_eq,
        List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
      constructor
      · rintro (rfl | ⟨i, ⟨hi, hpos, hf⟩, rfl⟩)
        · exact ⟨by omega, Nat.prime_two⟩
        · have hpB : 2 * i + 1 ≤ B := by omega
          have hpo : (2 * i + 1) % 2 = 1 := by omega
          refine ⟨hpB, ?_⟩
          by_contra hc
          let d := (2 * i + 1).minFac
          have hpr : d.Prime := Nat.minFac_prime (by omega)
          have hdvd : d ∣ 2 * i + 1 := Nat.minFac_dvd _
          have hdtwo : d ≠ 2 := by
            intro he
            rw [he, Nat.dvd_iff_mod_eq_zero] at hdvd
            omega
          have hdo : d % 2 = 1 := Nat.odd_iff.mp (hpr.odd_of_ne_two hdtwo)
          have hsq : d * d ≤ 2 * i + 1 :=
            (Nat.le_div_iff_mul_le hpr.pos).mp (Nat.minFac_le_div (by omega) hc)
          have hmem : d ∈ oddTrial B := oddTrial_mem.mpr ⟨Nat.le_sqrt.mpr (hsq.trans hpB), hpr, hdo⟩
          have hind := (oddCompositeIndices_mem hpr.pos hdo hpo hpB).mpr ⟨hsq, hdvd⟩
          rw [show (2 * i + 1) / 2 = i by omega] at hind
          rw [oddSieveMark_get _ _ _ (by simpa only [makeFlags_size] using hi),
            if_pos ⟨d, hmem, hind⟩] at hf
          exact (by decide : ¬(0 : UInt8) = 1) hf
      · rintro ⟨hpB, hp⟩
        by_cases htwo : p = 2
        · exact Or.inl htwo
        · have hpo : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two htwo)
          let i := p / 2
          have he : 2 * i + 1 = p := by dsimp [i]; omega
          have hi : i < (B + 1) / 2 := by omega
          refine Or.inr ⟨i, ⟨hi, by have := hp.two_le; omega, ?_⟩, he⟩
          rw [oddSieveMark_get _ _ _ (by simpa only [makeFlags_size] using hi),
            if_neg ?_, makeFlags_get _ _ hi]
          rintro ⟨d, hd, hidx⟩
          obtain ⟨_, hdprime, hdo⟩ := oddTrial_mem.mp hd
          obtain ⟨hsq, hdvd⟩ := (oddCompositeIndices_mem hdprime.pos hdo hpo hpB).mp hidx
          have heq := (Nat.prime_dvd_prime_iff_eq hdprime hp).mp hdvd
          subst d
          have hmul := Nat.mul_le_mul_right p hp.two_le
          have := hp.two_le
          omega

@[csimp] private theorem certificatePrimes_csimp : certificatePrimes = sievedPrimes :=
  funext fun b => (sievedPrimes_eq b).symm

private def certificateLcm (b : ℕ) : ℕ :=
  ((certificatePrimes b).map (fun p => p ^ p.log b)).prod

private lemma certificateLcm_eq (b : ℕ) : certificateLcm b = Nat.lcmUpto b := by
  have hs : (certificatePrimes b).toFinset = b.primesLE := by
    ext p; simp [certificatePrimes_mem]
  rw [certificateLcm, ← List.prod_toFinset _ (certificatePrimes_nodup b), hs,
    Nat.lcmUpto_eq_prod_pow_log]

private def witnessDigit (n p j : ℕ) : ℕ := n % (p ^ (j + 1)) / p ^ j

private lemma witnessDigit_eq (n p j : ℕ) : witnessDigit n p j = n / p ^ j % p := by
  rw [witnessDigit, pow_succ, Nat.mod_mul_right_div_self]

private lemma primeDigits_digit (n p b j : ℕ) (hj : j ≤ p.log b) :
    n % (p ^ (p.log b + 1)) / p ^ j % p = n / p ^ j % p := by
  have hpow : p ^ (j + 1) ∣ p ^ (p.log b + 1) := pow_dvd_pow p (by omega)
  rw [← witnessDigit_eq, ← witnessDigit_eq, witnessDigit, witnessDigit,
    Nat.mod_mod_of_dvd _ hpow]

private def checkPrimeDigits (a b n p : ℕ) : Bool :=
  let len := p.log b + 1
  let reduced := n % p ^ len
  (List.range len).all fun j =>
    decide (digitCeiling p (max a p / p ^ j) (b / p ^ j) ≤ reduced / p ^ j % p)

/-- One reduction of the witness modulo a product of prime powers per group. -/
private def checkPrimeChunks (a b n : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | 0, _ :: _ => false
  | fuel + 1, p :: ps =>
      let primes := p :: ps.take 127
      let modulus := (primes.map (fun q => q ^ (q.log b + 1))).prod
      primes.all (checkPrimeDigits a b (n % modulus)) && checkPrimeChunks a b n fuel (ps.drop 127)

private lemma dvd_product_of_mem (x : ℕ) (xs : List ℕ) (h : x ∈ xs) : x ∣ xs.prod := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (ih h) _

private lemma checkPrimeChunks_sound (a b n fuel : ℕ) (ps : List ℕ)
    (h : checkPrimeChunks a b n fuel ps = true) :
    ∀ p ∈ ps, checkPrimeDigits a b n p = true := by
  induction fuel generalizing ps with
  | zero => cases ps <;> simp [checkPrimeChunks] at h ⊢
  | succ fuel ih =>
    cases ps with
    | nil => simp
    | cons q qs =>
      simp only [checkPrimeChunks, Bool.and_eq_true, List.all_eq_true] at h
      intro p hp
      have hm : p ∈ (q :: qs.take 127) ++ qs.drop 127 := by simpa using hp
      rcases List.mem_append.mp hm with hpart | hrest
      · have hdvd := dvd_product_of_mem _ _ (List.mem_map_of_mem (f := fun t : ℕ => t ^ (t.log b + 1)) hpart)
        simpa only [checkPrimeDigits, Nat.mod_mod_of_dvd _ hdvd] using h.1 p hpart
      · exact ih _ h.2 _ hrest

private def checkInterval (a b n : ℕ) : Bool :=
  let primes := certificatePrimes b
  decide (b + 1 < n) && decide (n < certificateLcm a) && checkPrimeChunks a b n b primes

private lemma checkInterval_sound {a b n k : ℕ} (hak : a ≤ k) (hkb : k ≤ b)
    (h : checkInterval a b n = true) :
    k + 1 < n ∧ n < Nat.lcmUpto k ∧ ∀ p : ℕ, p.Prime → p ∣ n.choose k → k < p := by
  simp only [checkInterval, Bool.and_eq_true, decide_eq_true_eq, certificateLcm_eq] at h
  refine witness_interval hak hkb h.1.1 h.1.2 ?_
  intro p hp j hj
  have hd := checkPrimeChunks_sound a b n b _ h.2 p (certificatePrimes_mem.mpr hp)
  have hcheck := of_decide_eq_true (List.all_eq_true.mp hd j (List.mem_range.mpr (by omega)))
  simpa only [primeDigits_digit n p b j hj] using hcheck

/-- Adjust the exponent of each prime in the least common multiple before multiplying. -/
private def reconstructWitness (b s h t : ℕ) : ℕ :=
  let factors := (certificatePrimes b).map fun p =>
    p ^ (p.log b + (if p ≤ s then 1 else 0) - (if h ≤ p then 1 else 0))
  t * factors.prod - 1

private structure WitnessRow where
  lo : ℕ
  hi : ℕ
  witness : ℕ

private def checkRows (finish : ℕ) : ℕ → List WitnessRow → Bool
  | start, [] => decide (finish ≤ start)
  | start, row :: rows =>
      decide (row.lo = start) && decide (start ≤ row.hi) &&
        checkInterval row.lo row.hi row.witness && checkRows finish (row.hi + 1) rows

private lemma checkRows_sound {finish start k : ℕ} {rows : List WitnessRow}
    (h : checkRows finish start rows = true) (hstart : start ≤ k) (hfinish : k < finish) :
    ∃ n : ℕ, k + 1 < n ∧ n < Nat.lcmUpto k ∧ ∀ p : ℕ, p.Prime → p ∣ n.choose k → k < p := by
  induction rows generalizing start with
  | nil =>
      simp [checkRows] at h
      omega
  | cons row rows ih =>
      simp only [checkRows, Bool.and_eq_true, decide_eq_true_eq] at h
      by_cases hrow : k ≤ row.hi
      · exact ⟨row.witness, checkInterval_sound (h.1.1.1 ▸ hstart) hrow h.1.2⟩
      · exact ih h.2 (by omega)

private def WitnessRow.ofCompressed (a b s h t : ℕ) : WitnessRow :=
  ⟨a, b, reconstructWitness b s h t⟩


/-! The following residue sieve is adapted from Ethan Yang, erdos-1095-lean,
    Erdos1095/Sieve. Copyright 2026 Ethan Yang under Apache-2.0.
    Imports are consolidated for the platform, and the code is ported to Lean 4.33.1. -/

/-!
# Finite Bonferroni inequalities

This module proves the odd lower truncation needed by the finite sieve for
Erdős 1095.  The result is deliberately stated for an arbitrary finite
universe and an arbitrary finite family of predicates.  In particular, no
probability space and no independence assumption are hidden in the theorem.
-/

open scoped BigOperators

namespace Erdos1095.Sieve

open Finset

private lemma sum_range_choose_eq_sum_range_of_le {m J : ℕ} (h : m ≤ J) :
    (∑ j ∈ range (J + 1), ((-1 : ℤ) ^ j * m.choose j)) =
      ∑ j ∈ range (m + 1), ((-1 : ℤ) ^ j * m.choose j) := by
  rw [← sum_subset (range_mono (Nat.add_le_add_right h 1))]
  intro j hjJ hjm
  rw [mem_range] at hjJ
  rw [mem_range, Nat.not_lt] at hjm
  simp [Nat.choose_eq_zero_of_lt hjm]

/-- The pointwise numerical form of the odd Bonferroni inequality.

For a point lying in exactly `m` events, the left side is its contribution to
the inclusion--exclusion sum truncated after degree `J`. -/
lemma alternating_choose_sum_le_indicator_zero {m J : ℕ} (hJ : Odd J) :
    (∑ j ∈ range (J + 1), ((-1 : ℤ) ^ j * m.choose j)) ≤
      if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst m
    rw [show (∑ j ∈ range (J + 1), ((-1 : ℤ) ^ j * Nat.choose 0 j)) = 1 by
      rw [sum_eq_single 0]
      · simp
      · intro j hj hj0
        have : 0 < j := Nat.pos_of_ne_zero hj0
        simp [Nat.choose_eq_zero_of_lt this]
      · simp]
    simp
  rw [if_neg hm]
  by_cases hmJ : m ≤ J
  · rw [sum_range_choose_eq_sum_range_of_le hmJ,
      Int.alternating_sum_range_choose_of_ne hm]
  · have hJm : J < m := Nat.lt_of_not_ge hmJ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    rw [Int.alternating_sum_range_choose_eq_choose]
    rw [Odd.neg_one_pow hJ]
    exact neg_nonpos.mpr (Int.natCast_nonneg _)

/-- The pointwise numerical form of the even Bonferroni inequality. -/
lemma indicator_zero_le_alternating_choose_sum {m J : ℕ} (hJ : Even J) :
    (if m = 0 then 1 else 0) ≤
      ∑ j ∈ range (J + 1), ((-1 : ℤ) ^ j * m.choose j) := by
  by_cases hm : m = 0
  · subst m
    rw [show (∑ j ∈ range (J + 1), ((-1 : ℤ) ^ j * Nat.choose 0 j)) = 1 by
      rw [sum_eq_single 0]
      · simp
      · intro j hj hj0
        have : 0 < j := Nat.pos_of_ne_zero hj0
        simp [Nat.choose_eq_zero_of_lt this]
      · simp]
    simp
  rw [if_neg hm]
  by_cases hmJ : m ≤ J
  · rw [sum_range_choose_eq_sum_range_of_le hmJ,
      Int.alternating_sum_range_choose_of_ne hm]
  · have hJm : J < m := Nat.lt_of_not_ge hmJ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    rw [Int.alternating_sum_range_choose_eq_choose]
    rw [Even.neg_one_pow hJ]
    exact Int.natCast_nonneg _

/-- The indices of events which contain `x`. -/
def hitIndices {iota alpha : Type*} [DecidableEq iota]
    (indices : Finset iota) (event : iota → alpha → Prop)
    [DecidableRel event] (x : alpha) : Finset iota :=
  indices.filter fun i ↦ event i x

@[simp] lemma mem_hitIndices {iota alpha : Type*} [DecidableEq iota]
    (indices : Finset iota) (event : iota → alpha → Prop)
    [DecidableRel event]
    {i : iota} {x : alpha} :
    i ∈ hitIndices indices event x ↔ i ∈ indices ∧ event i x := by
  simp [hitIndices]

/-- Number of points of `universe` lying in every event indexed by `S`.
For `S = ∅`, this is the cardinality of the whole universe. -/
def intersectionCount {iota alpha : Type*} [DecidableEq alpha]
    (U : Finset alpha) (event : iota → alpha → Prop)
    [DecidableRel event] (S : Finset iota) : ℕ :=
  #(U.filter fun x ↦ ∀ i ∈ S, event i x)

/-- Number of points of `universe` avoiding every indexed event. -/
def avoidanceCount {iota alpha : Type*} [DecidableEq alpha]
    (U : Finset alpha) (indices : Finset iota)
    (event : iota → alpha → Prop)
    [DecidableRel event] : ℕ :=
  #(U.filter fun x ↦ ∀ i ∈ indices, ¬ event i x)

private lemma truncated_subsets_at_point {iota alpha : Type*} [DecidableEq iota]
    (indices : Finset iota) (event : iota → alpha → Prop)
    [DecidableRel event]
    (x : alpha) (J : ℕ) :
    (∑ S ∈ indices.powerset.filter fun S ↦ #S ≤ J,
        if ∀ i ∈ S, event i x then (-1 : ℤ) ^ #S else 0) =
      ∑ j ∈ range (J + 1), (-1 : ℤ) ^ j * (hitIndices indices event x).card.choose j := by
  classical
  let h := hitIndices indices event x
  calc
    (∑ S ∈ indices.powerset.filter fun S ↦ #S ≤ J,
        if ∀ i ∈ S, event i x then (-1 : ℤ) ^ #S else 0) =
        ∑ S ∈ (indices.powerset.filter fun S ↦ #S ≤ J).filter
          (fun S ↦ ∀ i ∈ S, event i x), (-1 : ℤ) ^ #S := by
            simp only [sum_filter]
    _ = ∑ S ∈ h.powerset.filter fun S ↦ #S ≤ J, (-1 : ℤ) ^ #S := by
      congr 1
      ext S
      simp only [mem_filter, mem_powerset]
      constructor
      · rintro ⟨⟨hSind, hcard⟩, hall⟩
        refine ⟨?hSh, hcard⟩
        intro i hi
        exact (mem_hitIndices indices event).2 ⟨hSind hi, hall i hi⟩
      · rintro ⟨hSh, hcard⟩
        have hSind : S ⊆ indices := fun i hi ↦ ((mem_hitIndices indices event).1 (hSh hi)).1
        have hall : ∀ i ∈ S, event i x :=
          fun i hi ↦ ((mem_hitIndices indices event).1 (hSh hi)).2
        exact ⟨⟨hSind, hcard⟩, hall⟩
    _ = ∑ j ∈ range (J + 1), (-1 : ℤ) ^ j * h.card.choose j := by
      calc
        (∑ S ∈ h.powerset.filter fun S ↦ #S ≤ J, (-1 : ℤ) ^ #S) =
            ∑ j ∈ range (J + 1),
              ∑ S ∈ h.powersetCard j, (-1 : ℤ) ^ #S := by
                rw [← sum_biUnion]
                · apply sum_congr
                  · ext S
                    simp only [mem_filter, mem_powerset, mem_biUnion, mem_range,
                      Nat.lt_succ_iff, mem_powersetCard]
                    constructor
                    · rintro ⟨hSh, hcard⟩
                      exact ⟨#S, hcard, hSh, rfl⟩
                    · rintro ⟨j, hj, hSh, hcard⟩
                      exact ⟨hSh, hcard ▸ hj⟩
                  · intro S hS
                    rfl
                · intro j hj j' hj' hjne
                  apply disjoint_left.2
                  intro S hS hS'
                  have hc := (mem_powersetCard.1 hS).2
                  have hc' := (mem_powersetCard.1 hS').2
                  omega
        _ = _ := by
          apply sum_congr rfl
          intro j hj
          calc
            (∑ S ∈ h.powersetCard j, (-1 : ℤ) ^ #S) =
                ∑ _S ∈ h.powersetCard j, (-1 : ℤ) ^ j := by
                  apply sum_congr rfl
                  intro S hS
                  rw [(mem_powersetCard.1 hS).2]
            _ = (-1 : ℤ) ^ j * h.card.choose j := by
              rw [sum_const, nsmul_eq_mul, card_powersetCard]
              ring

/-- Odd Bonferroni lower bound for a finite family of predicates.

This is the exact combinatorial statement used by the sieve: the casted
avoidance count dominates the alternating sum of intersection counts through
an odd degree. -/
theorem odd_bonferroni_lower {iota alpha : Type*} [DecidableEq iota]
    [DecidableEq alpha] (U : Finset alpha) (indices : Finset iota)
    (event : iota → alpha → Prop)
    [DecidableRel event]
    {J : ℕ} (hJ : Odd J) :
    (∑ S ∈ indices.powerset.filter fun S ↦ #S ≤ J,
        (-1 : ℤ) ^ #S * intersectionCount U event S) ≤
      avoidanceCount U indices event := by
  classical
  calc
    (∑ S ∈ indices.powerset.filter fun S ↦ #S ≤ J,
        (-1 : ℤ) ^ #S * (intersectionCount U event S : ℤ)) =
        ∑ x ∈ U, ∑ S ∈ indices.powerset.filter fun S ↦ #S ≤ J,
          if ∀ i ∈ S, event i x then (-1 : ℤ) ^ #S else 0 := by
            calc
              _ = ∑ S ∈ indices.powerset.filter (fun S ↦ #S ≤ J), ∑ x ∈ U,
                  if ∀ i ∈ S, event i x then (-1 : ℤ) ^ #S else 0 := by
                    apply sum_congr rfl
                    intro S hS
                    simp only [intersectionCount, card_eq_sum_ones, Nat.cast_sum, mul_sum,
                      sum_filter]
                    apply sum_congr rfl
                    intro x hx
                    split_ifs <;> simp
              _ = _ := by
                rw [sum_comm]
    _ ≤ ∑ x ∈ U, if ∀ i ∈ indices, ¬ event i x then (1 : ℤ) else 0 := by
      apply sum_le_sum
      intro x hxU
      rw [truncated_subsets_at_point indices event x J]
      refine (alternating_choose_sum_le_indicator_zero
        (m := (hitIndices indices event x).card) hJ).trans_eq ?_
      by_cases hh : (hitIndices indices event x).card = 0
      · rw [if_pos hh]
        have hnone : ∀ i ∈ indices, ¬ event i x := by
          intro i hi hei
          have hi' : i ∈ hitIndices indices event x :=
            (mem_hitIndices indices event).2 ⟨hi, hei⟩
          rw [card_eq_zero.mp hh] at hi'
          simp at hi'
        rw [if_pos hnone]
      · rw [if_neg hh]
        have hsome : ¬ (∀ i ∈ indices, ¬ event i x) := by
          intro hnone
          apply hh
          exact Nat.eq_zero_of_not_pos fun hpos ↦ by
            obtain ⟨i, hi⟩ := card_pos.mp hpos
            exact (hnone i ((mem_hitIndices indices event).1 hi).1)
              ((mem_hitIndices indices event).1 hi).2
        rw [if_neg hsome]
    _ = (avoidanceCount U indices event : ℤ) := by
      simp only [avoidanceCount, card_eq_sum_ones, Nat.cast_sum, sum_filter]
      apply sum_congr rfl
      intro x hx
      split_ifs <;> simp

/-- Even Bonferroni upper bound for a finite family of predicates. -/
theorem even_bonferroni_upper {iota alpha : Type*} [DecidableEq iota]
    [DecidableEq alpha] (U : Finset alpha) (indices : Finset iota)
    (event : iota → alpha → Prop)
    [DecidableRel event]
    {J : ℕ} (hJ : Even J) :
    avoidanceCount U indices event ≤
      ∑ S ∈ indices.powerset.filter fun S ↦ #S ≤ J,
        (-1 : ℤ) ^ #S * intersectionCount U event S := by
  classical
  calc
    (avoidanceCount U indices event : ℤ) =
        ∑ x ∈ U, if ∀ i ∈ indices, ¬ event i x then (1 : ℤ) else 0 := by
      simp only [avoidanceCount, card_eq_sum_ones, Nat.cast_sum, sum_filter]
      apply sum_congr rfl
      intro x hx
      split_ifs <;> simp
    _ ≤ ∑ x ∈ U, ∑ S ∈ indices.powerset.filter fun S ↦ #S ≤ J,
          if ∀ i ∈ S, event i x then (-1 : ℤ) ^ #S else 0 := by
      apply sum_le_sum
      intro x hxU
      rw [truncated_subsets_at_point indices event x J]
      calc
        (if ∀ i ∈ indices, ¬ event i x then (1 : ℤ) else 0) =
            if (hitIndices indices event x).card = 0 then 1 else 0 := by
          by_cases hh : (hitIndices indices event x).card = 0
          · rw [if_pos hh]
            have hnone : ∀ i ∈ indices, ¬ event i x := by
              intro i hi hei
              have hi' : i ∈ hitIndices indices event x :=
                (mem_hitIndices indices event).2 ⟨hi, hei⟩
              rw [card_eq_zero.mp hh] at hi'
              simp at hi'
            rw [if_pos hnone]
          · rw [if_neg hh]
            have hsome : ¬ (∀ i ∈ indices, ¬ event i x) := by
              intro hnone
              apply hh
              exact Nat.eq_zero_of_not_pos fun hpos ↦ by
                obtain ⟨i, hi⟩ := card_pos.mp hpos
                exact (hnone i ((mem_hitIndices indices event).1 hi).1)
                  ((mem_hitIndices indices event).1 hi).2
            rw [if_neg hsome]
        _ ≤ _ := indicator_zero_le_alternating_choose_sum
          (m := (hitIndices indices event x).card) hJ
    _ = ∑ S ∈ indices.powerset.filter fun S ↦ #S ≤ J,
        (-1 : ℤ) ^ #S * (intersectionCount U event S : ℤ) := by
      calc
        _ = ∑ S ∈ indices.powerset.filter (fun S ↦ #S ≤ J), ∑ x ∈ U,
            if ∀ i ∈ S, event i x then (-1 : ℤ) ^ #S else 0 := by
              rw [sum_comm]
        _ = _ := by
          apply sum_congr rfl
          intro S hS
          simp only [intersectionCount, card_eq_sum_ones, Nat.cast_sum, mul_sum, sum_filter]
          apply sum_congr rfl
          intro x hx
          split_ifs <;> simp

end Erdos1095.Sieve


/-!
# Pairwise-coprime residue systems

This module packages the exact finite Chinese-remainder calculation used by
the sieve.  Forbidden residues are stored as `Fin (q i)`, so canonicality is
part of their type.  This representation is convenient for the later
prime-indexed systems (whose moduli are `p` or `p ^ 2`) and prevents hidden
assumptions about representatives.

The central contract is `card_combinedResidues`: for a finite set `S` of
pairwise-coprime positive moduli, the simultaneous forbidden conditions give
exactly the product of the individual forbidden-set cardinalities modulo the
product modulus.
-/

open scoped BigOperators Function

namespace Erdos1095.Sieve

open Finset

/-- A finite-sieve residue system.  Pairwise coprimality is global; all
theorems may then restrict it to an arbitrary finite set of indices. -/
structure ResidueSystem (iota : Type*) where
  modulus : iota → ℕ
  modulus_pos : ∀ i, 0 < modulus i
  forbidden : (i : iota) → Finset (Fin (modulus i))
  pairwise_coprime : Pairwise (Nat.Coprime on modulus)

namespace ResidueSystem

variable {iota : Type*} [DecidableEq iota] (sys : ResidueSystem iota)

/-- Product modulus attached to a finite set of sieve conditions. -/
def combinedModulus (S : Finset iota) : ℕ := ∏ i ∈ S, sys.modulus i

/-- Product of the forbidden-set cardinalities on `S`. -/
def forbiddenProduct (S : Finset iota) : ℕ := ∏ i ∈ S, #(sys.forbidden i)

/-- All choices of one forbidden residue at every index in `S`. -/
def forbiddenAssignments (S : Finset iota) :
    Finset (∀ i, i ∈ S → Fin (sys.modulus i)) :=
  S.pi sys.forbidden

omit [DecidableEq iota] in
private lemma moduli_ne_zero (S : Finset iota) :
    ∀ i ∈ S, sys.modulus i ≠ 0 :=
  fun i _ ↦ (sys.modulus_pos i).ne'

omit [DecidableEq iota] in
private lemma moduli_pairwise (S : Finset iota) :
    Set.Pairwise (S : Set iota) (Nat.Coprime on sys.modulus) := by
  intro i hi j hj hij
  exact sys.pairwise_coprime hij

/-- The canonical simultaneous representative supplied by the Chinese
remainder theorem.  The assignment is only defined on `S`; it is extended by
zero outside `S` solely to match Mathlib's CRT interface. -/
noncomputable def crtValue (S : Finset iota)
    (a : ∀ i, i ∈ S → Fin (sys.modulus i)) : ℕ := by
  classical
  let values : iota → ℕ := fun i ↦ if hi : i ∈ S then (a i hi : ℕ) else 0
  exact (Nat.chineseRemainderOfFinset values sys.modulus S
    (sys.moduli_ne_zero S) (sys.moduli_pairwise S) : ℕ)

lemma crtValue_modEq (S : Finset iota)
    (a : ∀ i, i ∈ S → Fin (sys.modulus i)) {i : iota} (hi : i ∈ S) :
    sys.crtValue S a ≡ (a i hi : ℕ) [MOD sys.modulus i] := by
  classical
  unfold crtValue
  simpa [hi] using
    (Nat.chineseRemainderOfFinset
      (fun i ↦ if hi : i ∈ S then (a i hi : ℕ) else 0)
      sys.modulus S (sys.moduli_ne_zero S) (sys.moduli_pairwise S)).property i hi

lemma crtValue_lt (S : Finset iota)
    (a : ∀ i, i ∈ S → Fin (sys.modulus i)) :
    sys.crtValue S a < sys.combinedModulus S := by
  classical
  unfold crtValue combinedModulus
  exact Nat.chineseRemainderOfFinset_lt_prod
    (fun i ↦ if hi : i ∈ S then (a i hi : ℕ) else 0)
    sys.modulus (sys.moduli_ne_zero S) (sys.moduli_pairwise S)

omit [DecidableEq iota] in
lemma combinedModulus_pos (S : Finset iota) : 0 < sys.combinedModulus S := by
  classical
  simp only [combinedModulus]
  exact Finset.prod_pos fun i _ ↦ sys.modulus_pos i

/-- Componentwise congruence implies congruence modulo the product. -/
lemma modEq_combined (S : Finset iota) {a b : ℕ}
    (h : ∀ i ∈ S, a ≡ b [MOD sys.modulus i]) :
    a ≡ b [MOD sys.combinedModulus S] := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [combinedModulus, Nat.modEq_one]
  | @insert i S hi ih =>
      rw [combinedModulus, prod_insert hi]
      apply (Nat.modEq_and_modEq_iff_modEq_mul ?_).mp
      · exact ⟨h i (mem_insert_self i S), ih fun j hj ↦ h j (mem_insert_of_mem hj)⟩
      · rw [Nat.coprime_prod_right_iff]
        intro j hj
        exact sys.pairwise_coprime (ne_of_mem_of_not_mem hj hi).symm

lemma crtValue_injective (S : Finset iota) :
    Function.Injective (sys.crtValue S) := by
  classical
  intro a b hab
  funext i hi
  apply Fin.ext
  have ha := (sys.crtValue_modEq S a hi).symm
  have hb := sys.crtValue_modEq S b hi
  rw [hab] at ha
  exact (ha.trans hb).eq_of_lt_of_lt (a i hi).isLt (b i hi).isLt

/-- The simultaneous forbidden residue classes, represented canonically
modulo `combinedModulus S`. -/
noncomputable def combinedResidues (S : Finset iota) : Finset ℕ :=
  (sys.forbiddenAssignments S).image (sys.crtValue S)

lemma card_forbiddenAssignments (S : Finset iota) :
    #(sys.forbiddenAssignments S) = sys.forbiddenProduct S := by
  classical
  simp [forbiddenAssignments, forbiddenProduct]

/-- Exact CRT cardinality: simultaneous forbidden choices neither collide nor
disappear modulo the product modulus. -/
lemma card_combinedResidues (S : Finset iota) :
    #(sys.combinedResidues S) = sys.forbiddenProduct S := by
  classical
  rw [combinedResidues, card_image_of_injective _ (sys.crtValue_injective S),
    sys.card_forbiddenAssignments S]

lemma combinedResidues_lt {S : Finset iota} {r : ℕ}
    (hr : r ∈ sys.combinedResidues S) : r < sys.combinedModulus S := by
  classical
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hr
  exact sys.crtValue_lt S a

/-- `t` hits every forbidden condition indexed by `S`. -/
def Hits (S : Finset iota) (t : ℕ) : Prop :=
  ∀ i ∈ S, (⟨t % sys.modulus i, Nat.mod_lt _ (sys.modulus_pos i)⟩ :
    Fin (sys.modulus i)) ∈ sys.forbidden i

noncomputable instance instDecidableHits (S : Finset iota) (t : ℕ) : Decidable (sys.Hits S t) :=
  Classical.propDecidable _

lemma crtValue_mem_combinedResidues {S : Finset iota}
    {a : ∀ i, i ∈ S → Fin (sys.modulus i)}
    (ha : a ∈ sys.forbiddenAssignments S) :
    sys.crtValue S a ∈ sys.combinedResidues S := by
  classical
  exact mem_image.mpr ⟨a, ha, rfl⟩

lemma hits_crtValue {S : Finset iota}
    {a : ∀ i, i ∈ S → Fin (sys.modulus i)}
    (ha : a ∈ sys.forbiddenAssignments S) :
    sys.Hits S (sys.crtValue S a) := by
  classical
  intro i hi
  have hmod : sys.crtValue S a % sys.modulus i = (a i hi : ℕ) := by
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt (a i hi).isLt] using
      sys.crtValue_modEq S a hi
  change a ∈ S.pi sys.forbidden at ha
  rw [Finset.mem_pi] at ha
  simpa only [Fin.mk.injEq, hmod] using ha i hi

/-- Below the product modulus, membership in `combinedResidues` is equivalent
to satisfying all the component forbidden conditions. -/
lemma mem_combinedResidues_iff {S : Finset iota} {r : ℕ}
    (hr : r < sys.combinedModulus S) :
    r ∈ sys.combinedResidues S ↔ sys.Hits S r := by
  classical
  constructor
  · intro h
    obtain ⟨a, ha, rfl⟩ := mem_image.mp h
    exact sys.hits_crtValue ha
  · intro hhit
    let a : ∀ i, i ∈ S → Fin (sys.modulus i) :=
      fun i _ ↦ ⟨r % sys.modulus i, Nat.mod_lt _ (sys.modulus_pos i)⟩
    have ha : a ∈ sys.forbiddenAssignments S := by
      rw [forbiddenAssignments, mem_pi]
      intro i hi
      exact hhit i hi
    have hmod : r ≡ sys.crtValue S a [MOD sys.combinedModulus S] := by
      apply sys.modEq_combined S
      intro i hi
      exact (Nat.mod_modEq r (sys.modulus i)).symm.trans
        (sys.crtValue_modEq S a hi).symm
    have heq : r = sys.crtValue S a :=
      hmod.eq_of_lt_of_lt hr (sys.crtValue_lt S a)
    rw [heq]
    exact sys.crtValue_mem_combinedResidues ha

/-- Simultaneous hits depend only on the residue modulo the combined modulus. -/
lemma hits_iff_mod_mem_combinedResidues (S : Finset iota) (t : ℕ) :
    sys.Hits S t ↔ t % sys.combinedModulus S ∈ sys.combinedResidues S := by
  classical
  have hQ := sys.combinedModulus_pos S
  rw [sys.mem_combinedResidues_iff (Nat.mod_lt _ hQ)]
  constructor
  · intro h i hi
    have hdiv : sys.modulus i ∣ sys.combinedModulus S := by
      exact Finset.dvd_prod_of_mem sys.modulus hi
    have hm : t % sys.combinedModulus S ≡ t [MOD sys.modulus i] :=
      (Nat.mod_modEq t (sys.combinedModulus S)).of_dvd hdiv
    have hm' : (t % sys.combinedModulus S) % sys.modulus i = t % sys.modulus i := hm
    convert h i hi using 1
    apply Fin.ext
    exact hm'
  · intro h i hi
    have hdiv : sys.modulus i ∣ sys.combinedModulus S := by
      exact Finset.dvd_prod_of_mem sys.modulus hi
    have hm : t % sys.combinedModulus S ≡ t [MOD sys.modulus i] :=
      (Nat.mod_modEq t (sys.combinedModulus S)).of_dvd hdiv
    have hm' : (t % sys.combinedModulus S) % sys.modulus i = t % sys.modulus i := hm
    convert h i hi using 1
    apply Fin.ext
    exact hm'.symm

end ResidueSystem

section IntervalCounts

open Finset

/-- The number of representatives in `1, ..., T` belonging to one residue
class modulo `q`. -/
def intervalResidueCount (q r T : ℕ) : ℕ :=
  #{t ∈ Finset.Icc 1 T | t ≡ r [MOD q]}

/-- Every single residue class in an interval of length `T` has discrepancy
at most one from `T / q`.  The representative `r` need not be canonical. -/
lemma intervalResidueCount_discrepancy (q r T : ℕ) (hq : 0 < q) :
    |(intervalResidueCount q r T : ℝ) - (T : ℝ) / q| ≤ 1 := by
  let a : ℚ := ((T : ℚ) - r) / q
  let b : ℚ := ((0 : ℚ) - r) / q
  have hba : b ≤ a := by
    dsimp [a, b]
    apply (div_le_div_iff_of_pos_right (by exact_mod_cast hq)).2
    have hT : (0 : ℚ) ≤ T := by positivity
    linarith
  have hfloor : ⌊b⌋ ≤ ⌊a⌋ := Int.floor_mono hba
  have hcard := Nat.Ioc_filter_modEq_card 0 T hq r
  have hIcc : Finset.Icc 1 T = Finset.Ioc 0 T := by
    ext n
    simp only [mem_Icc, mem_Ioc]
    omega
  have hcard' : (intervalResidueCount q r T : ℤ) = ⌊a⌋ - ⌊b⌋ := by
    rw [intervalResidueCount, hIcc]
    change (↑(#({x ∈ Finset.Ioc 0 T | x ≡ r [MOD q]})) : ℤ) =
      max (⌊a⌋ - ⌊b⌋) 0 at hcard
    simpa only [max_eq_left (sub_nonneg.mpr hfloor)] using hcard
  have hlen : a - b = (T : ℚ) / q := by
    dsimp [a, b]
    field_simp
    ring
  have hloQ : (-1 : ℚ) ≤ ((intervalResidueCount q r T : ℤ) : ℚ) - (T : ℚ) / q := by
    rw [hcard', Int.cast_sub, ← hlen]
    have ha : a - 1 < (⌊a⌋ : ℚ) := Int.sub_one_lt_floor a
    have hb : (⌊b⌋ : ℚ) ≤ b := Int.floor_le b
    linarith
  have hhiQ : (((intervalResidueCount q r T : ℤ) : ℚ) - (T : ℚ) / q) ≤ 1 := by
    rw [hcard', Int.cast_sub, ← hlen]
    have ha : (⌊a⌋ : ℚ) ≤ a := Int.floor_le a
    have hb : b - 1 < (⌊b⌋ : ℚ) := Int.sub_one_lt_floor b
    linarith
  rw [abs_le]
  constructor
  · have hloR : ((-1 : ℚ) : ℝ) ≤
        (((((intervalResidueCount q r T : ℤ) : ℚ) - (T : ℚ) / q) : ℚ) : ℝ) :=
      Rat.cast_le.2 hloQ
    norm_num at hloR
    simpa using hloR
  · have hhiR :
        (((((intervalResidueCount q r T : ℤ) : ℚ) - (T : ℚ) / q) : ℚ) : ℝ) ≤
          ((1 : ℚ) : ℝ) := Rat.cast_le.2 hhiQ
    norm_num at hhiR
    simpa using hhiR

/-- Number of members of `1, ..., T` whose canonical residue lies in `R`. -/
def intervalResidueSetCount (q T : ℕ) (R : Finset ℕ) : ℕ :=
  #{t ∈ Finset.Icc 1 T | t % q ∈ R}

private lemma intervalResidueSet_eq_biUnion (q T : ℕ) (R : Finset ℕ)
    (hR : ∀ r ∈ R, r < q) :
    {t ∈ Finset.Icc 1 T | t % q ∈ R} =
      R.biUnion fun r ↦ {t ∈ Finset.Icc 1 T | t ≡ r [MOD q]} := by
  classical
  ext t
  simp only [mem_filter, mem_Icc, mem_biUnion]
  constructor
  · rintro ⟨ht, hmem⟩
    exact ⟨t % q, hmem, ht, (Nat.mod_modEq t q).symm⟩
  · rintro ⟨r, hr, ht, hmod⟩
    refine ⟨ht, ?_⟩
    have heq : t % q = r := by
      simpa only [Nat.ModEq, Nat.mod_eq_of_lt (hR r hr)] using hmod
    rwa [heq]

private lemma intervalResidueClasses_pairwise (q T : ℕ) (R : Finset ℕ)
    (hR : ∀ r ∈ R, r < q) :
    (R : Set ℕ).PairwiseDisjoint
      (fun r ↦ {t ∈ Finset.Icc 1 T | t ≡ r [MOD q]}) := by
  classical
  intro r hr s hs hrs
  change Disjoint {t ∈ Finset.Icc 1 T | t ≡ r [MOD q]}
    {t ∈ Finset.Icc 1 T | t ≡ s [MOD q]}
  rw [disjoint_left]
  intro t htr hts
  simp only [mem_filter] at htr hts
  have hrsMod : r ≡ s [MOD q] := htr.2.symm.trans hts.2
  exact hrs (hrsMod.eq_of_lt_of_lt (hR r hr) (hR s hs))

/-- A union of `b` canonical residue classes has discrepancy at most `b`
over the interval `1, ..., T`. -/
lemma intervalResidueSetCount_discrepancy (q T : ℕ) (R : Finset ℕ)
    (hq : 0 < q) (hR : ∀ r ∈ R, r < q) :
    |(intervalResidueSetCount q T R : ℝ) - (T : ℝ) * #R / q| ≤ #R := by
  classical
  have hcount : intervalResidueSetCount q T R =
      ∑ r ∈ R, intervalResidueCount q r T := by
    rw [intervalResidueSetCount, intervalResidueSet_eq_biUnion q T R hR,
      card_biUnion (intervalResidueClasses_pairwise q T R hR)]
    rfl
  rw [hcount, Nat.cast_sum]
  calc
    |(∑ r ∈ R, (intervalResidueCount q r T : ℝ)) - (T : ℝ) * #R / q| =
        |∑ r ∈ R, ((intervalResidueCount q r T : ℝ) - (T : ℝ) / q)| := by
          congr 1
          rw [sum_sub_distrib]
          simp only [sum_const, nsmul_eq_mul]
          ring
    _ ≤ ∑ r ∈ R, |(intervalResidueCount q r T : ℝ) - (T : ℝ) / q| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r ∈ R, (1 : ℝ) := by
      exact sum_le_sum fun r _ ↦ intervalResidueCount_discrepancy q r T hq
    _ = (#R : ℝ) := by simp

end IntervalCounts

namespace ResidueSystem

variable {iota : Type*} [DecidableEq iota] (sys : ResidueSystem iota)

/-- Number of `t` in `1, ..., T` hitting every condition indexed by `S`. -/
noncomputable def simultaneousCount (S : Finset iota) (T : ℕ) : ℕ :=
  #{t ∈ Finset.Icc 1 T | sys.Hits S t}

lemma simultaneousCount_eq_residueCount (S : Finset iota) (T : ℕ) :
    sys.simultaneousCount S T =
      intervalResidueSetCount (sys.combinedModulus S) T (sys.combinedResidues S) := by
  classical
  apply congrArg Finset.card
  ext t
  simp only [mem_filter, mem_Icc]
  exact and_congr_right fun _ ↦ sys.hits_iff_mod_mem_combinedResidues S t

/-- Exact CRT plus interval counting: the simultaneous-hit count differs from
`T * (number of combined residues) / (product modulus)` by at most the number
of combined residues. -/
lemma simultaneousCount_discrepancy (S : Finset iota) (T : ℕ) :
    |(sys.simultaneousCount S T : ℝ) -
        (T : ℝ) * sys.forbiddenProduct S / sys.combinedModulus S| ≤
      sys.forbiddenProduct S := by
  classical
  rw [sys.simultaneousCount_eq_residueCount S T, ← sys.card_combinedResidues S]
  exact intervalResidueSetCount_discrepancy (sys.combinedModulus S) T
    (sys.combinedResidues S) (sys.combinedModulus_pos S)
    (fun r hr ↦ sys.combinedResidues_lt hr)

end ResidueSystem

end Erdos1095.Sieve


/-!
# The unconditional finite sieve

This module assembles the combinatorial Bonferroni inequality and the exact
CRT count into the finite sieve used in the proof of Erdős 1095.  Its public
quantities mirror the manuscript:

* `density sys i = b_i / q_i`;
* `totalDensity sys I = λ`;
* `avoidanceProduct sys I = ∏ (1 - δ_i)`;
* `elementaryDensity sys I j = e_j(δ)`;
* `sieveError sys I J = E_J`.

All theorems are finite and unconditional.  In particular, the module assumes
neither a sieve theorem nor a probabilistic independence result.
-/

open scoped BigOperators

namespace Erdos1095.Sieve

open Finset

namespace ResidueSystem

variable {iota : Type*} [DecidableEq iota] (sys : ResidueSystem iota)

/-- Forbidden density `b_i / q_i`. -/
noncomputable def density (i : iota) : ℝ :=
  #(sys.forbidden i) / sys.modulus i

/-- Total forbidden density on the active index set. -/
noncomputable def totalDensity (I : Finset iota) : ℝ :=
  ∑ i ∈ I, sys.density i

/-- Product of the complementary densities. -/
noncomputable def avoidanceProduct (I : Finset iota) : ℝ :=
  ∏ i ∈ I, (1 - sys.density i)

/-- The `j`th elementary symmetric function of the active densities. -/
noncomputable def elementaryDensity (I : Finset iota) (j : ℕ) : ℝ :=
  ∑ S ∈ I.powersetCard j, ∏ i ∈ S, sys.density i

/-- Odd/even inclusion--exclusion truncation through degree `J`. -/
noncomputable def densityTruncation (I : Finset iota) (J : ℕ) : ℝ :=
  ∑ S ∈ I.powerset.filter fun S ↦ #S ≤ J,
    (-1 : ℝ) ^ #S * ∏ i ∈ S, sys.density i

/-- Sum of the CRT discrepancy weights through degree `J`. -/
def sieveError (I : Finset iota) (J : ℕ) : ℕ :=
  ∑ S ∈ I.powerset.filter fun S ↦ #S ≤ J, sys.forbiddenProduct S

/-- Number of multipliers `1 ≤ t ≤ T` which avoid every active forbidden
set. -/
noncomputable def survivorCount (I : Finset iota) (T : ℕ) : ℕ :=
  #{t ∈ Finset.Icc 1 T | ∀ i ∈ I, ¬ sys.Hits {i} t}

omit [DecidableEq iota] in
lemma density_nonneg (i : iota) : 0 ≤ sys.density i := by
  unfold density
  positivity

omit [DecidableEq iota] in
lemma card_forbidden_le_modulus (i : iota) : #(sys.forbidden i) ≤ sys.modulus i := by
  calc
    #(sys.forbidden i) ≤ #(Finset.univ : Finset (Fin (sys.modulus i))) :=
      Finset.card_le_card (subset_univ _)
    _ = sys.modulus i := by simp

omit [DecidableEq iota] in
lemma density_le_one (i : iota) : sys.density i ≤ 1 := by
  unfold density
  have hq : (0 : ℝ) < sys.modulus i := by exact_mod_cast sys.modulus_pos i
  rw [div_le_one hq]
  exact_mod_cast sys.card_forbidden_le_modulus i

omit [DecidableEq iota] in
lemma one_sub_density_nonneg (i : iota) : 0 ≤ 1 - sys.density i :=
  sub_nonneg.mpr (sys.density_le_one i)

omit [DecidableEq iota] in
lemma totalDensity_nonneg (I : Finset iota) : 0 ≤ sys.totalDensity I := by
  exact sum_nonneg fun i _ ↦ sys.density_nonneg i

lemma totalDensity_insert {i : iota} {I : Finset iota} (hi : i ∉ I) :
    sys.totalDensity (insert i I) = sys.density i + sys.totalDensity I := by
  simp [totalDensity, hi]

omit [DecidableEq iota] in
lemma densityProduct_eq (S : Finset iota) :
    (∏ i ∈ S, sys.density i) =
      (sys.forbiddenProduct S : ℝ) / sys.combinedModulus S := by
  classical
  simp only [density, forbiddenProduct, combinedModulus, prod_div_distrib]
  push_cast
  rfl

lemma densityTruncation_eq_elementary (I : Finset iota) (J : ℕ) :
    sys.densityTruncation I J =
      ∑ j ∈ Finset.range (J + 1), (-1 : ℝ) ^ j * sys.elementaryDensity I j := by
  classical
  unfold densityTruncation elementaryDensity
  calc
    (∑ S ∈ I.powerset.filter fun S ↦ #S ≤ J,
        (-1 : ℝ) ^ #S * ∏ i ∈ S, sys.density i) =
        ∑ j ∈ Finset.range (J + 1),
          ∑ S ∈ I.powersetCard j,
            (-1 : ℝ) ^ #S * ∏ i ∈ S, sys.density i := by
              rw [← sum_biUnion]
              · apply sum_congr
                · ext S
                  simp only [mem_filter, mem_powerset, mem_biUnion, mem_range,
                    Nat.lt_succ_iff, mem_powersetCard]
                  constructor
                  · rintro ⟨hSI, hcard⟩
                    exact ⟨#S, hcard, hSI, rfl⟩
                  · rintro ⟨j, hj, hSI, hcard⟩
                    exact ⟨hSI, hcard ▸ hj⟩
                · intro S hS
                  rfl
              · intro j hj j' hj' hjne
                exact disjoint_left.2 fun S hS hS' ↦ hjne
                  ((mem_powersetCard.1 hS).2.symm.trans (mem_powersetCard.1 hS').2)
    _ = _ := by
      apply sum_congr rfl
      intro j hj
      rw [mul_sum]
      apply sum_congr rfl
      intro S hS
      rw [(mem_powersetCard.1 hS).2]

omit [DecidableEq iota] in
@[simp] lemma elementaryDensity_zero (I : Finset iota) :
    sys.elementaryDensity I 0 = 1 := by
  simp [elementaryDensity]

lemma elementaryDensity_succ_insert {i : iota} {I : Finset iota} (hi : i ∉ I) (j : ℕ) :
    sys.elementaryDensity (insert i I) (j + 1) =
      sys.elementaryDensity I (j + 1) +
        sys.density i * sys.elementaryDensity I j := by
  classical
  unfold elementaryDensity
  rw [powersetCard_succ_insert hi j]
  have hdisj : Disjoint (I.powersetCard (j + 1))
      ((I.powersetCard j).image (insert i)) := by
    apply disjoint_left.2
    intro A hA hA'
    obtain ⟨B, hB, rfl⟩ := mem_image.mp hA'
    exact hi ((mem_powersetCard.mp hA).1 (mem_insert_self i B))
  rw [sum_union hdisj]
  have hinj : Set.InjOn (insert i) (↑(I.powersetCard j) : Set (Finset iota)) := by
    intro A hA B hB hAB
    have hiA : i ∉ A := fun hii ↦ hi ((mem_powersetCard.mp hA).1 hii)
    have hiB : i ∉ B := fun hii ↦ hi ((mem_powersetCard.mp hB).1 hii)
    have := congrArg (fun S : Finset iota ↦ S.erase i) hAB
    simpa [hiA, hiB] using this
  rw [sum_image hinj, mul_sum]
  apply congrArg (sys.elementaryDensity I (j + 1) + ·)
  apply sum_congr rfl
  intro S hS
  have hiS : i ∉ S := fun hii ↦ hi ((mem_powersetCard.mp hS).1 hii)
  rw [prod_insert hiS]

@[simp] lemma densityTruncation_zero (I : Finset iota) :
    sys.densityTruncation I 0 = 1 := by
  rw [sys.densityTruncation_eq_elementary]
  simp

lemma densityTruncation_succ_insert {i : iota} {I : Finset iota} (hi : i ∉ I) (J : ℕ) :
    sys.densityTruncation (insert i I) (J + 1) =
      sys.densityTruncation I (J + 1) - sys.density i * sys.densityTruncation I J := by
  classical
  let left : Finset (Finset iota) := I.powerset.filter fun S ↦ #S ≤ J + 1
  let right : Finset (Finset iota) :=
    (I.powerset.filter fun S ↦ #S ≤ J).image (insert i)
  have himage :
      (I.powerset.image (insert i)).filter (fun S ↦ #S ≤ J + 1) = right := by
    ext A
    simp only [right, mem_filter, mem_image]
    constructor
    · rintro ⟨⟨B, hBI, rfl⟩, hcard⟩
      have hiB : i ∉ B := fun hii ↦ hi ((mem_powerset.mp hBI) hii)
      refine ⟨B, ⟨hBI, ?_⟩, rfl⟩
      simpa [card_insert_of_notMem hiB] using hcard
    · rintro ⟨B, ⟨hBI, hcard⟩, rfl⟩
      have hiB : i ∉ B := fun hii ↦ hi ((mem_powerset.mp hBI) hii)
      exact ⟨⟨B, hBI, rfl⟩, by simpa [card_insert_of_notMem hiB] using hcard⟩
  have hdisj : Disjoint left right := by
    apply disjoint_left.2
    intro A hA hA'
    obtain ⟨B, hB, rfl⟩ := mem_image.mp hA'
    exact hi ((mem_powerset.mp (mem_filter.mp hA).1) (mem_insert_self i B))
  have hinj : Set.InjOn (insert i)
      (↑(I.powerset.filter fun S ↦ #S ≤ J) : Set (Finset iota)) := by
    intro A hA B hB hAB
    have hiA : i ∉ A := fun hii ↦ hi ((mem_powerset.mp (mem_filter.mp hA).1) hii)
    have hiB : i ∉ B := fun hii ↦ hi ((mem_powerset.mp (mem_filter.mp hB).1) hii)
    have := congrArg (fun S : Finset iota ↦ S.erase i) hAB
    simpa [hiA, hiB] using this
  unfold densityTruncation
  rw [powerset_insert, filter_union, himage, sum_union hdisj, sum_image hinj]
  congr 1
  calc
    (∑ S ∈ I.powerset.filter (fun S ↦ #S ≤ J),
        (-1 : ℝ) ^ #(insert i S) * ∏ a ∈ insert i S, sys.density a) =
        ∑ S ∈ I.powerset.filter (fun S ↦ #S ≤ J),
          -(sys.density i * ((-1 : ℝ) ^ #S * ∏ a ∈ S, sys.density a)) := by
      apply sum_congr rfl
      intro S hS
      have hiS : i ∉ S := fun hii ↦ hi ((mem_powerset.mp (mem_filter.mp hS).1) hii)
      rw [card_insert_of_notMem hiS, prod_insert hiS, pow_succ]
      ring
    _ = -(sys.density i *
        ∑ S ∈ I.powerset.filter (fun S ↦ #S ≤ J),
          (-1 : ℝ) ^ #S * ∏ a ∈ S, sys.density a) := by
      rw [mul_sum, ← sum_neg_distrib]

lemma avoidanceProduct_insert {i : iota} {I : Finset iota} (hi : i ∉ I) :
    sys.avoidanceProduct (insert i I) =
      (1 - sys.density i) * sys.avoidanceProduct I := by
  simp [avoidanceProduct, hi]

omit [DecidableEq iota] in
@[simp] lemma avoidanceProduct_empty : sys.avoidanceProduct ∅ = 1 := by
  simp [avoidanceProduct]

omit [DecidableEq iota] in
@[simp] lemma densityTruncation_empty (J : ℕ) : sys.densityTruncation ∅ J = 1 := by
  unfold densityTruncation
  rw [powerset_empty]
  have hfilter : ({∅} : Finset (Finset iota)).filter (fun S ↦ #S ≤ J) = {∅} := by
    ext S
    simp only [mem_filter, mem_singleton]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ Nat.zero_le J⟩⟩
  rw [hfilter]
  simp

omit [DecidableEq iota] in
@[simp] lemma elementaryDensity_empty_succ (J : ℕ) :
    sys.elementaryDensity ∅ (J + 1) = 0 := by
  unfold elementaryDensity
  rw [powersetCard_eq_empty.mpr]
  · simp
  · simp

omit [DecidableEq iota] in
lemma avoidanceProduct_nonneg (I : Finset iota) : 0 ≤ sys.avoidanceProduct I := by
  unfold avoidanceProduct
  exact Finset.prod_nonneg fun i _ ↦ sys.one_sub_density_nonneg i

omit [DecidableEq iota] in
lemma avoidanceProduct_le_one (I : Finset iota) : sys.avoidanceProduct I ≤ 1 := by
  unfold avoidanceProduct
  apply Finset.prod_le_one
  · exact fun i _ ↦ sys.one_sub_density_nonneg i
  · intro i hi
    linarith [sys.density_nonneg i]

/-- Signed error between the complementary product and its truncation.  The
sign makes this nonnegative for both parities of `J`. -/
noncomputable def bonferroniRemainder (I : Finset iota) (J : ℕ) : ℝ :=
  (-1 : ℝ) ^ (J + 1) *
    (sys.avoidanceProduct I - sys.densityTruncation I J)

lemma bonferroniRemainder_zero_insert {i : iota} {I : Finset iota} (hi : i ∉ I) :
    sys.bonferroniRemainder (insert i I) 0 =
      sys.bonferroniRemainder I 0 + sys.density i * sys.avoidanceProduct I := by
  rw [bonferroniRemainder, bonferroniRemainder, sys.avoidanceProduct_insert hi]
  simp only [sys.densityTruncation_zero]
  ring

lemma bonferroniRemainder_succ_insert {i : iota} {I : Finset iota} (hi : i ∉ I)
    (J : ℕ) :
    sys.bonferroniRemainder (insert i I) (J + 1) =
      sys.bonferroniRemainder I (J + 1) +
        sys.density i * sys.bonferroniRemainder I J := by
  rw [bonferroniRemainder, bonferroniRemainder, bonferroniRemainder,
    sys.avoidanceProduct_insert hi, sys.densityTruncation_succ_insert hi]
  simp only [pow_succ]
  ring

/-- Algebraic Bonferroni remainder: for every degree, the signed gap between
the product and its truncation lies between zero and the next elementary
symmetric function. -/
lemma bonferroniRemainder_bounds (I : Finset iota) (J : ℕ) :
    0 ≤ sys.bonferroniRemainder I J ∧
      sys.bonferroniRemainder I J ≤ sys.elementaryDensity I (J + 1) := by
  classical
  induction I using Finset.induction_on generalizing J with
  | empty =>
      simp [bonferroniRemainder]
  | @insert i I hi ih =>
      cases J with
      | zero =>
          rw [sys.bonferroniRemainder_zero_insert hi,
            sys.elementaryDensity_succ_insert hi 0]
          have hrem := ih 0
          have hx := sys.density_nonneg i
          have hp0 := sys.avoidanceProduct_nonneg I
          have hp1 := sys.avoidanceProduct_le_one I
          constructor
          · exact add_nonneg hrem.1 (mul_nonneg hx hp0)
          · calc
              sys.bonferroniRemainder I 0 + sys.density i * sys.avoidanceProduct I ≤
                  sys.elementaryDensity I 1 + sys.density i := by
                    exact add_le_add (by simpa using hrem.2)
                      (by simpa using mul_le_mul_of_nonneg_left hp1 hx)
              _ = sys.elementaryDensity I 1 +
                  sys.density i * sys.elementaryDensity I 0 := by simp
      | succ J =>
          rw [sys.bonferroniRemainder_succ_insert hi J,
            sys.elementaryDensity_succ_insert hi (J + 1)]
          have hnext := ih (J + 1)
          have hprev := ih J
          have hx := sys.density_nonneg i
          exact ⟨add_nonneg hnext.1 (mul_nonneg hx hprev.1),
            add_le_add hnext.2 (mul_le_mul_of_nonneg_left hprev.2 hx)⟩

/-- Odd truncations lie below the product, with gap at most `e_(J+1)`. -/
lemma odd_densityTruncation_bounds (I : Finset iota) {J : ℕ} (hJ : Odd J) :
    sys.avoidanceProduct I - sys.elementaryDensity I (J + 1) ≤
        sys.densityTruncation I J ∧
      sys.densityTruncation I J ≤ sys.avoidanceProduct I := by
  have hrem := sys.bonferroniRemainder_bounds I J
  have hsign : (-1 : ℝ) ^ (J + 1) = 1 := by
    rw [Even.neg_one_pow hJ.add_one]
  rw [bonferroniRemainder, hsign, one_mul] at hrem
  constructor <;> linarith

/-- Factorial form of the standard elementary-symmetric bound. -/
lemma factorial_mul_elementaryDensity_le_pow_totalDensity (I : Finset iota) (m : ℕ) :
    (m.factorial : ℝ) * sys.elementaryDensity I m ≤ sys.totalDensity I ^ m := by
  classical
  induction I using Finset.induction_on generalizing m with
  | empty =>
      cases m with
      | zero => simp [totalDensity]
      | succ m => simp [totalDensity]
  | @insert i I hi ih =>
      cases m with
      | zero => simp
      | succ m =>
          rw [sys.elementaryDensity_succ_insert hi m, sys.totalDensity_insert hi]
          have hnext := ih (m + 1)
          have hprev := ih m
          have hx := sys.density_nonneg i
          have hlam := sys.totalDensity_nonneg I
          calc
            ((m + 1).factorial : ℝ) *
                (sys.elementaryDensity I (m + 1) +
                  sys.density i * sys.elementaryDensity I m) =
                ((m + 1).factorial : ℝ) * sys.elementaryDensity I (m + 1) +
                  ((m + 1 : ℕ) : ℝ) * sys.density i *
                    ((m.factorial : ℕ) : ℝ) * sys.elementaryDensity I m := by
                      rw [Nat.factorial_succ]
                      push_cast
                      ring
            _ ≤ sys.totalDensity I ^ (m + 1) +
                ((m + 1 : ℕ) : ℝ) * sys.density i * sys.totalDensity I ^ m := by
              apply add_le_add hnext
              have hcoef : 0 ≤ ((m + 1 : ℕ) : ℝ) * sys.density i :=
                mul_nonneg (by positivity) hx
              calc
                ((m + 1 : ℕ) : ℝ) * sys.density i *
                    ((m.factorial : ℕ) : ℝ) * sys.elementaryDensity I m =
                    (((m + 1 : ℕ) : ℝ) * sys.density i) *
                      ((m.factorial : ℕ) : ℝ) * sys.elementaryDensity I m := by ring
                _ ≤ (((m + 1 : ℕ) : ℝ) * sys.density i) *
                    sys.totalDensity I ^ m := by
                      simpa only [mul_assoc] using
                        mul_le_mul_of_nonneg_left hprev hcoef
                _ = ((m + 1 : ℕ) : ℝ) * sys.density i *
                    sys.totalDensity I ^ m := by ring
            _ ≤ (sys.totalDensity I + sys.density i) ^ (m + 1) := by
              have hbern := pow_add_mul_le_add_pow (a := sys.totalDensity I)
                (b := sys.density i) hlam (by positivity) (m + 1)
              simpa [Nat.add_sub_cancel, mul_assoc, mul_left_comm, mul_comm] using hbern
            _ = (sys.density i + sys.totalDensity I) ^ (m + 1) := by
              rw [add_comm]

/-- `e_m(δ) ≤ λ^m / m!`. -/
lemma elementaryDensity_le_pow_div_factorial (I : Finset iota) (m : ℕ) :
    sys.elementaryDensity I m ≤ sys.totalDensity I ^ m / m.factorial := by
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < m.factorial)]
  simpa [mul_comm] using sys.factorial_mul_elementaryDensity_le_pow_totalDensity I m

lemma sieveError_eq_sum_degrees (I : Finset iota) (J : ℕ) :
    sys.sieveError I J =
      ∑ j ∈ Finset.range (J + 1),
        ∑ S ∈ I.powersetCard j, sys.forbiddenProduct S := by
  classical
  unfold sieveError
  rw [← sum_biUnion]
  · apply sum_congr
    · ext S
      simp only [mem_filter, mem_powerset, mem_biUnion, mem_range, Nat.lt_succ_iff,
        mem_powersetCard]
      constructor
      · rintro ⟨hSI, hcard⟩
        exact ⟨#S, hcard, hSI, rfl⟩
      · rintro ⟨j, hj, hSI, hcard⟩
        exact ⟨hSI, hcard ▸ hj⟩
    · intro S hS
      rfl
  · intro j hj j' hj' hjne
    exact disjoint_left.2 fun S hS hS' ↦ hjne
      ((mem_powersetCard.1 hS).2.symm.trans (mem_powersetCard.1 hS').2)

omit [DecidableEq iota] in
lemma forbiddenProduct_le_pow {I S : Finset iota} {k : ℕ} (hSI : S ⊆ I)
    (hcard : ∀ i ∈ I, #(sys.forbidden i) ≤ k ^ 2) :
    sys.forbiddenProduct S ≤ k ^ (2 * #S) := by
  classical
  unfold forbiddenProduct
  calc
    (∏ i ∈ S, #(sys.forbidden i)) ≤ ∏ _i ∈ S, k ^ 2 := by
      gcongr with i hi
      exact hcard i (hSI hi)
    _ = (k ^ 2) ^ #S := by simp
    _ = k ^ (2 * #S) := by rw [pow_mul]

omit [DecidableEq iota] in
lemma degreeSieveError_le {I : Finset iota} {k j : ℕ} (hIk : #I ≤ k)
    (hcard : ∀ i ∈ I, #(sys.forbidden i) ≤ k ^ 2) :
    (∑ S ∈ I.powersetCard j, sys.forbiddenProduct S) ≤ k ^ (3 * j) := by
  classical
  calc
    (∑ S ∈ I.powersetCard j, sys.forbiddenProduct S) ≤
        ∑ _S ∈ I.powersetCard j, k ^ (2 * j) := by
      apply sum_le_sum
      intro S hS
      have hm := mem_powersetCard.mp hS
      simpa [hm.2] using sys.forbiddenProduct_le_pow hm.1 hcard
    _ = #(I.powersetCard j) * k ^ (2 * j) := by simp
    _ ≤ k ^ j * k ^ (2 * j) := by
      gcongr
      rw [card_powersetCard]
      exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left hIk j)
    _ = k ^ (3 * j) := by rw [← pow_add]; congr 1; omega

/-- Coarse specialization `E_J ≤ (J+1) k^(3J)` from the manuscript. -/
lemma sieveError_le_coarse {I : Finset iota} {k J : ℕ} (hk : 2 ≤ k)
    (hIk : #I ≤ k) (hcard : ∀ i ∈ I, #(sys.forbidden i) ≤ k ^ 2) :
    sys.sieveError I J ≤ (J + 1) * k ^ (3 * J) := by
  rw [sys.sieveError_eq_sum_degrees]
  calc
    (∑ j ∈ range (J + 1), ∑ S ∈ I.powersetCard j, sys.forbiddenProduct S) ≤
        ∑ _j ∈ range (J + 1), k ^ (3 * J) := by
      apply sum_le_sum
      intro j hj
      have hjJ : j ≤ J := Nat.lt_succ_iff.mp (mem_range.mp hj)
      exact (sys.degreeSieveError_le hIk hcard).trans
        (pow_le_pow_right' (Nat.one_le_iff_ne_zero.mpr (by omega)) (Nat.mul_le_mul_left 3 hjJ))
    _ = (J + 1) * k ^ (3 * J) := by simp

omit [DecidableEq iota] in
lemma hits_singleton_iff (i : iota) (t : ℕ) :
    sys.Hits {i} t ↔
      (⟨t % sys.modulus i, Nat.mod_lt _ (sys.modulus_pos i)⟩ :
        Fin (sys.modulus i)) ∈ sys.forbidden i := by
  simp [Hits]

omit [DecidableEq iota] in
lemma hits_iff_forall_singleton (S : Finset iota) (t : ℕ) :
    sys.Hits S t ↔ ∀ i ∈ S, sys.Hits {i} t := by
  simp only [Hits, mem_singleton, forall_eq]

omit [DecidableEq iota] in
lemma intersectionCount_eq_simultaneous (S : Finset iota) (T : ℕ) :
    intersectionCount (Finset.Icc 1 T) (fun i t ↦ sys.Hits {i} t) S =
      sys.simultaneousCount S T := by
  classical
  unfold intersectionCount simultaneousCount
  congr 1
  ext t
  simp only [mem_filter, mem_Icc]
  exact and_congr_right fun _ ↦ (sys.hits_iff_forall_singleton S t).symm

omit [DecidableEq iota] in
lemma avoidanceCount_eq_survivorCount (I : Finset iota) (T : ℕ) :
    avoidanceCount (Finset.Icc 1 T) I (fun i t ↦ sys.Hits {i} t) =
      sys.survivorCount I T := by
  rfl

/-- The elementary logarithmic estimate used in the product lower bound. -/
lemma neg_two_mul_le_log_one_sub {x : ℝ} (hx : 0 ≤ x) (hxhalf : x ≤ 1 / 2) :
    -2 * x ≤ Real.log (1 - x) := by
  have hpos : 0 < 1 - x := by linarith
  apply le_trans ?_ (Real.one_sub_inv_le_log_of_pos hpos)
  have hid : 1 - (1 - x)⁻¹ = -x / (1 - x) := by
    field_simp [hpos.ne']
    ring
  rw [hid]
  apply (le_div_iff₀ hpos).2
  nlinarith

omit [DecidableEq iota] in
/-- If every forbidden density is at most one half, the complementary product
is at least `exp (-2 λ)`. -/
lemma exp_neg_two_totalDensity_le_avoidanceProduct (I : Finset iota)
    (hhalf : ∀ i ∈ I, sys.density i ≤ 1 / 2) :
    Real.exp (-2 * sys.totalDensity I) ≤ sys.avoidanceProduct I := by
  classical
  have hfactor : ∀ i ∈ I, 0 < 1 - sys.density i := by
    intro i hi
    have := hhalf i hi
    linarith
  have hlog : -2 * sys.totalDensity I ≤
      ∑ i ∈ I, Real.log (1 - sys.density i) := by
    rw [totalDensity, mul_sum]
    exact sum_le_sum fun i hi ↦
      neg_two_mul_le_log_one_sub (sys.density_nonneg i) (hhalf i hi)
  rw [← Real.log_prod (fun i hi ↦ (hfactor i hi).ne'), ← avoidanceProduct] at hlog
  exact (Real.exp_le_exp.mpr hlog).trans_eq
    (Real.exp_log (Finset.prod_pos hfactor))

/-- Bonferroni plus the exact CRT discrepancies, before estimating the
elementary-symmetric tail. -/
lemma densityTruncation_sub_error_le_survivorCount (I : Finset iota)
    (T J : ℕ) (hJ : Odd J) :
    (T : ℝ) * sys.densityTruncation I J - sys.sieveError I J ≤
      sys.survivorCount I T := by
  classical
  let trunc : Finset (Finset iota) := I.powerset.filter fun S ↦ #S ≤ J
  have hbonfZ := odd_bonferroni_lower (Finset.Icc 1 T) I
    (fun i t ↦ sys.Hits {i} t) hJ
  rw [sys.avoidanceCount_eq_survivorCount I T] at hbonfZ
  have hbonfR :
      (∑ S ∈ trunc, (-1 : ℝ) ^ #S *
        (intersectionCount (Finset.Icc 1 T) (fun i t ↦ sys.Hits {i} t) S : ℝ)) ≤
        (sys.survivorCount I T : ℝ) := by
    dsimp [trunc]
    exact_mod_cast hbonfZ
  calc
    (T : ℝ) * sys.densityTruncation I J - sys.sieveError I J =
        ∑ S ∈ trunc, ((-1 : ℝ) ^ #S * (T : ℝ) *
          (∏ i ∈ S, sys.density i) - sys.forbiddenProduct S) := by
            simp only [densityTruncation, sieveError, trunc, Nat.cast_sum, mul_sum,
              sum_sub_distrib]
            ring_nf
    _ ≤ ∑ S ∈ trunc, (-1 : ℝ) ^ #S *
        (intersectionCount (Finset.Icc 1 T) (fun i t ↦ sys.Hits {i} t) S : ℝ) := by
      apply sum_le_sum
      intro S hS
      have hd := sys.simultaneousCount_discrepancy S T
      rw [← sys.intersectionCount_eq_simultaneous S T] at hd
      have hd' :
          |(intersectionCount (Finset.Icc 1 T) (fun i t ↦ sys.Hits {i} t) S : ℝ) -
              (T : ℝ) * ∏ i ∈ S, sys.density i| ≤ sys.forbiddenProduct S := by
        calc
          |(intersectionCount (Finset.Icc 1 T) (fun i t ↦ sys.Hits {i} t) S : ℝ) -
              (T : ℝ) * ∏ i ∈ S, sys.density i| =
              |(intersectionCount (Finset.Icc 1 T) (fun i t ↦ sys.Hits {i} t) S : ℝ) -
                (T : ℝ) * sys.forbiddenProduct S / sys.combinedModulus S| := by
                  rw [sys.densityProduct_eq S, mul_div_assoc]
          _ ≤ sys.forbiddenProduct S := hd
      have habs :
          |(-1 : ℝ) ^ #S *
            ((intersectionCount (Finset.Icc 1 T) (fun i t ↦ sys.Hits {i} t) S : ℝ) -
              (T : ℝ) * ∏ i ∈ S, sys.density i)| ≤ sys.forbiddenProduct S := by
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        exact hd'
      have hlower := (abs_le.mp habs).1
      nlinarith
    _ ≤ (sys.survivorCount I T : ℝ) := hbonfR

/-- Lemma 1 in reusable finite-index form. -/
theorem finiteSieve_lower (I : Finset iota) (T : ℕ) {J : ℕ} (hJ : Odd J) :
    (T : ℝ) * (sys.avoidanceProduct I -
        sys.totalDensity I ^ (J + 1) / (J + 1).factorial) - sys.sieveError I J ≤
      sys.survivorCount I T := by
  have hodd := sys.odd_densityTruncation_bounds I hJ
  have he := sys.elementaryDensity_le_pow_div_factorial I (J + 1)
  have htrunc : sys.avoidanceProduct I -
      sys.totalDensity I ^ (J + 1) / (J + 1).factorial ≤
        sys.densityTruncation I J := by
    linarith
  calc
    (T : ℝ) * (sys.avoidanceProduct I -
        sys.totalDensity I ^ (J + 1) / (J + 1).factorial) - sys.sieveError I J ≤
        (T : ℝ) * sys.densityTruncation I J - sys.sieveError I J := by
          gcongr
    _ ≤ (sys.survivorCount I T : ℝ) :=
      sys.densityTruncation_sub_error_le_survivorCount I T J hJ

/-- Convenient specialization using `P ≥ exp (-2λ)`. -/
theorem finiteSieve_exp_lower (I : Finset iota) (T : ℕ) {J : ℕ} (hJ : Odd J)
    (hhalf : ∀ i ∈ I, sys.density i ≤ 1 / 2) :
    (T : ℝ) * (Real.exp (-2 * sys.totalDensity I) -
        sys.totalDensity I ^ (J + 1) / (J + 1).factorial) - sys.sieveError I J ≤
      sys.survivorCount I T := by
  calc
    (T : ℝ) * (Real.exp (-2 * sys.totalDensity I) -
        sys.totalDensity I ^ (J + 1) / (J + 1).factorial) - sys.sieveError I J ≤
        (T : ℝ) * (sys.avoidanceProduct I -
          sys.totalDensity I ^ (J + 1) / (J + 1).factorial) - sys.sieveError I J := by
            gcongr
            exact sys.exp_neg_two_totalDensity_le_avoidanceProduct I hhalf
    _ ≤ (sys.survivorCount I T : ℝ) := sys.finiteSieve_lower I T hJ

end ResidueSystem

end Erdos1095.Sieve


/-! Adapted from Ethan Yang, erdos-1095-lean, Erdos1095/Arithmetic.
    Copyright 2026 Ethan Yang under Apache-2.0. Imports consolidated. -/

/-!
# Exact Lucas criteria used by Erdős 1095

This file packages Lucas's theorem in the two forms used by the construction.
The main statement, `prime_not_dvd_choose_of_lt_sq`, says that when the lower
entry has only two base-`p` digits, divisibility is decided by the two
corresponding digits of the upper entry.  There is no bound on the upper entry.
-/

namespace Erdos1095

open Finset

/-- A binomial coefficient whose upper entry is a base-`p` digit is nonzero
modulo `p` exactly when the lower digit is no larger. -/
theorem prime_not_dvd_choose_digit {p a b : ℕ} (hp : p.Prime) (ha : a < p) :
    ¬ p ∣ a.choose b ↔ b ≤ a := by
  constructor
  · contrapose!
    exact fun hab ↦ by simp [Nat.choose_eq_zero_of_lt hab]
  · intro hba hdvd
    have hpos : 0 < a.choose b := Nat.choose_pos hba
    have hfac : 0 < (a.choose b).factorization p :=
      hp.factorization_pos_of_dvd hpos.ne' hdvd
    rw [Nat.factorization_choose_eq_zero_of_lt ha] at hfac
    exact (Nat.not_lt_zero _ hfac)

/-- Full Lucas digit criterion, stated without an artificial upper bound on
`n`.  It is enough to bound `k` by `p ^ a`: all higher digits of `k` vanish,
and the leading binomial coefficient in the iterated Lucas congruence is one. -/
theorem prime_not_dvd_choose_iff_digits {p n k a : ℕ} (hp : p.Prime)
    (hk : k < p ^ a) :
    ¬ p ∣ n.choose k ↔
      ∀ i < a, k / p ^ i % p ≤ n / p ^ i % p := by
  letI : Fact p.Prime := ⟨hp⟩
  have hLucas := Choose.choose_modEq_choose_mul_prod_range_choose
    (n := n) (k := k) (p := p) a
  have hLucasNat :
      n.choose k ≡
        (n / p ^ a).choose (k / p ^ a) *
          ∏ i ∈ Finset.range a, (n / p ^ i % p).choose (k / p ^ i % p) [MOD p] := by
    exact_mod_cast hLucas
  have hkdiv : k / p ^ a = 0 := Nat.div_eq_of_lt hk
  have hmod :
      n.choose k ≡
        ∏ i ∈ Finset.range a, (n / p ^ i % p).choose (k / p ^ i % p) [MOD p] := by
    simpa [hkdiv] using hLucasNat
  have hprod :
      ¬ p ∣ ∏ i ∈ Finset.range a, (n / p ^ i % p).choose (k / p ^ i % p) ↔
        ∀ i ∈ Finset.range a, ¬ p ∣ (n / p ^ i % p).choose (k / p ^ i % p) := by
    rw [hp.prime.dvd_finset_prod_iff]
    push_neg
    constructor <;> intro h <;> exact h
  rw [not_iff_not.mpr (hmod.dvd_iff dvd_rfl), hprod]
  simp only [Finset.mem_range]
  apply forall_congr'
  intro i
  apply imp_congr_right
  intro _hi
  exact prime_not_dvd_choose_digit hp (Nat.mod_lt _ hp.pos)

/-- Two-digit Lucas criterion.  If `k < p²`, then `p` does not divide
`n.choose k` iff both base-`p` digits of `k` are bounded by the matching
digits of `n`.  Higher digits of `n` are irrelevant. -/
theorem prime_not_dvd_choose_of_lt_sq {p n k : ℕ} (hp : p.Prime) (hk : k < p ^ 2) :
    ¬ p ∣ n.choose k ↔
      k % p ≤ n % p ∧ k / p % p ≤ n / p % p := by
  letI : Fact p.Prime := ⟨hp⟩
  have hLucas := Choose.choose_modEq_choose_mul_prod_range_choose
    (n := n) (k := k) (p := p) 2
  have hLucasNat :
      n.choose k ≡
        (n / p ^ 2).choose (k / p ^ 2) *
          ∏ i ∈ Finset.range 2, (n / p ^ i % p).choose (k / p ^ i % p) [MOD p] := by
    exact_mod_cast hLucas
  have hmod :
      n.choose k ≡
        (n % p).choose (k % p) * (n / p % p).choose (k / p % p) [MOD p] := by
    have hkdiv : k / (p * p) = 0 := Nat.div_eq_of_lt (by simpa [pow_two] using hk)
    simpa [Finset.prod_range_succ, Nat.div_eq_of_lt hk, pow_two,
      Nat.div_div_eq_div_mul, hkdiv, mul_comm] using hLucasNat
  rw [not_iff_not.mpr (hmod.dvd_iff dvd_rfl)]
  rw [hp.dvd_mul, not_or]
  constructor
  · intro h
    exact ⟨(prime_not_dvd_choose_digit hp (Nat.mod_lt _ hp.pos)).mp h.1,
      (prime_not_dvd_choose_digit hp (Nat.mod_lt _ hp.pos)).mp h.2⟩
  · rintro ⟨h₀, h₁⟩
    exact ⟨(prime_not_dvd_choose_digit hp (Nat.mod_lt _ hp.pos)).mpr h₀,
      (prime_not_dvd_choose_digit hp (Nat.mod_lt _ hp.pos)).mpr h₁⟩

/-- The middle-prime specialization.  Its units digit is automatically
maximal, so only the coefficient of `p` matters. -/
theorem prime_not_dvd_choose_middle {p n k u : ℕ} (hp : p.Prime)
    (hk : k < p ^ 2) (hku : k / p = u) (hn₀ : n % p = p - 1) :
    ¬ p ∣ n.choose k ↔ u ≤ n / p % p := by
  have hu : u < p := by
    rw [← hku, Nat.div_lt_iff_lt_mul hp.pos]
    simpa [pow_two] using hk
  rw [prime_not_dvd_choose_of_lt_sq hp hk, hku]
  rw [Nat.mod_eq_of_lt hu]
  have hkmod : k % p < p := Nat.mod_lt _ hp.pos
  have hp0 : 0 < p := hp.pos
  constructor
  · exact fun h ↦ h.2
  · intro h
    exact ⟨by simpa [hn₀] using (Nat.le_pred_of_lt hkmod), h⟩

/-- The removed-prime specialization for `k = p + v`, with `v < p`.
The acceptable residues are precisely those whose units digit is at least
`v` and whose next digit is nonzero. -/
theorem prime_not_dvd_choose_removed {p n k v : ℕ} (hp : p.Prime)
    (hv : v < p) (hk : k = p + v) :
    ¬ p ∣ n.choose k ↔ v ≤ n % p ∧ 1 ≤ n / p % p := by
  have hklt : k < p ^ 2 := by
    rw [hk, pow_two]
    have hp2 : 2 ≤ p := hp.two_le
    nlinarith
  rw [prime_not_dvd_choose_of_lt_sq hp hklt]
  have hp0 : 0 < p := hp.pos
  have hmod : (p + v) % p = v := by
    simp [Nat.mod_eq_of_lt hv]
  have hdiv : (p + v) / p = 1 := by
    rw [Nat.add_div_of_dvd_right (dvd_refl p), Nat.div_self hp.pos,
      Nat.div_eq_of_lt hv, add_zero]
  rw [hk, hmod, hdiv, Nat.mod_eq_of_lt hp.one_lt]

end Erdos1095


/-!
# Exact forbidden-residue counts

The sieve for Erdős 1095 uses one residue space for each relevant prime.
For middle primes there are `u` forbidden classes modulo `p`.  For removed
primes, the acceptable base-`p` digit pairs number `(p-v)(p-1)`, so the
complement has `p² - (p-v)(p-1)` classes modulo `p²`.  The definitions below
also incorporate the invertible linear/affine changes of variable used by the
construction, rather than merely counting an unrelated model set.
-/

namespace Erdos1095

open Finset

/-- The middle-prime forbidden multipliers: multiplication by `c` lands in
the ordinary representatives `1, ..., u` modulo `p`. -/
noncomputable def middleForbidden (p u : ℕ) (c : (ZMod p)ˣ) : Finset (ZMod p) :=
  (Finset.Icc 1 u).image fun (r : ℕ) ↦ (↑(c⁻¹) : ZMod p) * (r : ZMod p)

/-- Multiplication by a unit and reduction modulo `p` do not change the
`u`-element count. -/
theorem card_middleForbidden {p u : ℕ} (hu : u < p)
    (c : (ZMod p)ˣ) : (middleForbidden p u c).card = u := by
  rw [middleForbidden, Finset.card_image_iff.mpr]
  · simp
  intro a ha b hb hab
  have hab' : (a : ZMod p) = (b : ZMod p) := by
    calc
      (a : ZMod p) = (↑c : ZMod p) * ((↑(c⁻¹) : ZMod p) * (a : ZMod p)) := by
        simp
      _ = (↑c : ZMod p) * ((↑(c⁻¹) : ZMod p) * (b : ZMod p)) :=
        congrArg (fun z : ZMod p ↦ (↑c : ZMod p) * z) hab
      _ = (b : ZMod p) := by simp
  have ha_lt : a < p := lt_of_le_of_lt (Finset.mem_Icc.mp ha).2 hu
  have hb_lt : b < p := lt_of_le_of_lt (Finset.mem_Icc.mp hb).2 hu
  have hval := congrArg ZMod.val hab'
  simpa [ZMod.val_natCast_of_lt ha_lt, ZMod.val_natCast_of_lt hb_lt] using hval

/-- Membership form of the middle-prime construction. -/
theorem mem_middleForbidden_iff {p u : ℕ} (hp : p.Prime) (hu : u < p)
    (c : (ZMod p)ˣ) (t : ZMod p) :
    t ∈ middleForbidden p u c ↔ ((↑c : ZMod p) * t).val ∈ Finset.Icc 1 u := by
  classical
  letI : NeZero p := ⟨hp.ne_zero⟩
  constructor
  · rw [middleForbidden, Finset.mem_image]
    rintro ⟨r, hr, rfl⟩
    have hr_lt : r < p := lt_of_le_of_lt (Finset.mem_Icc.mp hr).2 hu
    simpa [ZMod.val_natCast_of_lt hr_lt] using hr
  · intro ht
    rw [middleForbidden, Finset.mem_image]
    let r := ((↑c : ZMod p) * t).val
    have hr_lt : r < p := ZMod.val_lt ((↑c : ZMod p) * t)
    refine ⟨r, ht, ?_⟩
    have hrCast : (r : ZMod p) = (↑c : ZMod p) * t := by
      exact ZMod.natCast_zmod_val ((↑c : ZMod p) * t)
    rw [hrCast]
    simp

/-- The two independent digit intervals that describe acceptable residues for
a removed prime. -/
def topDigitPairs (p v : ℕ) : Finset (ℕ × ℕ) :=
  Finset.Icc v (p - 1) ×ˢ Finset.Icc 1 (p - 1)

/-- Encode the units and `p`-digits as a residue modulo `p²`. -/
def topEncode (p : ℕ) (ab : ℕ × ℕ) : ZMod (p ^ 2) :=
  (ab.1 + p * ab.2 : ℕ)

/-- Acceptable residues for the upper binomial entry, before the affine
change from `n` to the multiplier `t`. -/
noncomputable def topAllowedResidues (p v : ℕ) : Finset (ZMod (p ^ 2)) :=
  (topDigitPairs p v).image (topEncode p)

theorem card_topDigitPairs {p v : ℕ} (hp : 0 < p) (hv : v < p) :
    (topDigitPairs p v).card = (p - v) * (p - 1) := by
  simp [topDigitPairs, Finset.card_product, Nat.card_Icc]
  omega

/-- Distinct bounded digit pairs give distinct residues modulo `p²`. -/
theorem topEncode_injOn {p v : ℕ} (hp : 0 < p) :
    Set.InjOn (topEncode p) (topDigitPairs p v) := by
  intro a ha b hb hab
  rcases Finset.mem_product.mp ha with ⟨ha₀mem, ha₁mem⟩
  rcases Finset.mem_product.mp hb with ⟨hb₀mem, hb₁mem⟩
  have hpred : p - 1 < p := Nat.sub_lt hp zero_lt_one
  have ha₀ : a.1 < p := (Finset.mem_Icc.mp ha₀mem).2.trans_lt hpred
  have ha₁ : a.2 < p := (Finset.mem_Icc.mp ha₁mem).2.trans_lt hpred
  have hb₀ : b.1 < p := (Finset.mem_Icc.mp hb₀mem).2.trans_lt hpred
  have hb₁ : b.2 < p := (Finset.mem_Icc.mp hb₁mem).2.trans_lt hpred
  have bound (x y : ℕ) (hx : x < p) (hy : y < p) : x + p * y < p ^ 2 := by
    calc
      x + p * y < p + p * y := Nat.add_lt_add_right hx _
      _ = p * (y + 1) := by ring
      _ ≤ p * p := Nat.mul_le_mul_left p (Nat.succ_le_iff.mpr hy)
      _ = p ^ 2 := by ring
  have haBound : a.1 + p * a.2 < p ^ 2 := bound _ _ ha₀ ha₁
  have hbBound : b.1 + p * b.2 < p ^ 2 := bound _ _ hb₀ hb₁
  have hval := congrArg ZMod.val hab
  simp only [topEncode, ZMod.val_natCast_of_lt haBound,
    ZMod.val_natCast_of_lt hbBound] at hval
  have hfirst := congrArg (fun z : ℕ ↦ z % p) hval
  have hsecond := congrArg (fun z : ℕ ↦ z / p) hval
  simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha₀,
    Nat.mod_eq_of_lt hb₀] at hfirst
  simp [Nat.add_mul_div_left, Nat.div_eq_of_lt ha₀,
    Nat.div_eq_of_lt hb₀, hp] at hsecond
  apply Prod.ext
  · exact hfirst
  · exact hsecond

theorem card_topAllowedResidues {p v : ℕ} (hp : 0 < p) (hv : v < p) :
    (topAllowedResidues p v).card = (p - v) * (p - 1) := by
  rw [topAllowedResidues, Finset.card_image_iff.mpr (topEncode_injOn hp),
    card_topDigitPairs hp hv]

/-- Pull the acceptable residues back through `n = m*t - 1`.  The unit `m`
is the residue class of the construction modulus modulo `p²`. -/
noncomputable def topAllowedMultipliers (p v : ℕ) (m : (ZMod (p ^ 2))ˣ) :
    Finset (ZMod (p ^ 2)) :=
  (topAllowedResidues p v).image fun n ↦ (↑(m⁻¹) : ZMod (p ^ 2)) * (n + 1)

theorem card_topAllowedMultipliers {p v : ℕ} (hp : 0 < p) (hv : v < p)
    (m : (ZMod (p ^ 2))ˣ) :
    (topAllowedMultipliers p v m).card = (p - v) * (p - 1) := by
  rw [topAllowedMultipliers, Finset.card_image_iff.mpr, card_topAllowedResidues hp hv]
  intro a _ha b _hb hab
  have habplus : a + 1 = b + 1 := by
    calc
      a + 1 = (↑m : ZMod (p ^ 2)) * ((↑(m⁻¹) : ZMod (p ^ 2)) * (a + 1)) := by
        simp
      _ = (↑m : ZMod (p ^ 2)) * ((↑(m⁻¹) : ZMod (p ^ 2)) * (b + 1)) :=
        congrArg (fun z : ZMod (p ^ 2) ↦ (↑m : ZMod (p ^ 2)) * z) hab
      _ = b + 1 := by simp
  exact add_right_cancel habplus

/-- The actual forbidden multipliers modulo `p²`. -/
noncomputable def topForbidden (p v : ℕ) (hp : 0 < p) (m : (ZMod (p ^ 2))ˣ) :
    Finset (ZMod (p ^ 2)) := by
  letI : NeZero p := ⟨hp.ne'⟩
  exact Finset.univ \ topAllowedMultipliers p v m

/-- Exact removed-prime count from the prose proof. -/
theorem card_topForbidden {p v : ℕ} (hp : 0 < p) (hv : v < p)
    (m : (ZMod (p ^ 2))ˣ) :
    (topForbidden p v hp m).card = p ^ 2 - (p - v) * (p - 1) := by
  letI : NeZero p := ⟨hp.ne'⟩
  simp [topForbidden, Finset.card_sdiff, card_topAllowedMultipliers hp hv, ZMod.card]

/-- Algebraic form of the count used in the density calculation. -/
theorem card_topForbidden_eq {p v : ℕ} (hp : 0 < p) (hv : v < p)
    (m : (ZMod (p ^ 2))ˣ) :
    (topForbidden p v hp m).card = p * v + p - v := by
  rw [card_topForbidden hp hv]
  have hprod : (p - v) * (p - 1) ≤ p ^ 2 := by
    simpa [pow_two] using Nat.mul_le_mul (Nat.sub_le p v) (Nat.sub_le p 1)
  apply (Nat.sub_eq_iff_eq_add' hprod).2
  symm
  calc
    (p - v) * (p - 1) + (p * v + p - v)
        = (p - v) * (p - 1) + (p * v + (p - v)) := by
            rw [Nat.add_sub_assoc hv.le]
    _ = p * v + ((p - v) * (p - 1) + (p - v)) := by ac_rfl
    _ = p * v + (p - v) * ((p - 1) + 1) := by rw [mul_add, mul_one]
    _ = p * v + (p - v) * p := by rw [Nat.sub_add_cancel hp]
    _ = (p - v) * p + p * v := by ac_rfl
    _ = p * ((p - v) + v) := by ring
    _ = p * p := by rw [Nat.sub_add_cancel hv.le]
    _ = p ^ 2 := by ring

end Erdos1095


/-!
# Adapters from the construction to the forbidden residue sets

The counting lemmas in `ResidueCounts` are useful to the sieve only after the
model residue sets are identified with actual divisibility of
`Nat.choose (M*t-1) k`.  This file supplies those load-bearing iff bridges.
-/

namespace Erdos1095

open Finset

/-- Dividing `p*c*t-1` by `p` removes the maximal units digit. -/
theorem mul_sub_one_div {p c t : ℕ} (hp : 0 < p) (hct : 0 < c * t) :
    (p * c * t - 1) / p = c * t - 1 := by
  have hp1 : 1 ≤ p := hp
  have hdecomp : p * c * t - 1 = p * (c * t - 1) + (p - 1) := by
    calc
      p * c * t - 1 = p * (c * t) - 1 := by simp [mul_assoc]
      _ = p * ((c * t - 1) + 1) - 1 := by rw [Nat.sub_add_cancel hct]
      _ = (p * (c * t - 1) + p) - 1 := by rw [mul_add, mul_one]
      _ = p * (c * t - 1) + (p - 1) := Nat.add_sub_assoc hp1 _
  rw [hdecomp, Nat.add_div_of_dvd_right (dvd_mul_right p (c * t - 1)),
    Nat.mul_div_cancel_left _ hp, Nat.div_eq_of_lt (Nat.sub_lt hp zero_lt_one), add_zero]

/-- The units digit of `p*c*t-1` is maximal. -/
theorem mul_sub_one_mod {p c t : ℕ} (hp : 0 < p) (hct : 0 < c * t) :
    (p * c * t - 1) % p = p - 1 := by
  have hp1 : 1 ≤ p := hp
  have hdecomp : p * c * t - 1 = p * (c * t - 1) + (p - 1) := by
    calc
      p * c * t - 1 = p * (c * t) - 1 := by simp [mul_assoc]
      _ = p * ((c * t - 1) + 1) - 1 := by rw [Nat.sub_add_cancel hct]
      _ = (p * (c * t - 1) + p) - 1 := by rw [mul_add, mul_one]
      _ = p * (c * t - 1) + (p - 1) := Nat.add_sub_assoc hp1 _
  rw [hdecomp, Nat.add_mod]
  simp [Nat.mod_eq_of_lt (Nat.sub_lt hp zero_lt_one)]

/-- If `p^a` divides `M`, all the first `a` base-`p` digits of `M*t-1`
are maximal. -/
theorem max_digits_of_pow_dvd {p M t n a : ℕ} (hp : p.Prime)
    (hpow : p ^ a ∣ M) (hpos : 0 < M * t) (hn : n = M * t - 1) :
    ∀ i < a, n / p ^ i % p = p - 1 := by
  induction a generalizing M n with
  | zero => simp
  | succ a ih =>
      obtain ⟨d, hd⟩ := hpow
      let c := p ^ a * d
      have hM : M = p * c := by
        rw [hd]
        simp only [c, pow_succ]
        ring
      have hct : 0 < c * t := by
        apply Nat.pos_of_mul_pos_left
        simpa [hM, mul_assoc] using hpos
      have hn₀ : n % p = p - 1 := by
        rw [hn, hM]
        exact mul_sub_one_mod hp.pos hct
      have hndiv : n / p = c * t - 1 := by
        rw [hn, hM]
        exact mul_sub_one_div hp.pos hct
      have hcPow : p ^ a ∣ c := dvd_mul_right _ _
      intro i hi
      cases i with
      | zero => simpa using hn₀
      | succ i =>
          have hi' : i < a := Nat.succ_lt_succ_iff.mp hi
          have hrec := ih hcPow hct rfl i hi'
          rw [pow_succ, mul_comm (p ^ i) p, ← Nat.div_div_eq_div_mul, hndiv]
          exact hrec

/-- Concrete small-prime adapter: the extra prime power in the modified
modulus makes `p` automatically absent from the binomial coefficient. -/
theorem prime_not_dvd_choose_mul_sub_one {p M t n k a : ℕ} (hp : p.Prime)
    (hk : k < p ^ a) (hpow : p ^ a ∣ M) (hpos : 0 < M * t)
    (hn : n = M * t - 1) :
    ¬ p ∣ n.choose k := by
  apply (prime_not_dvd_choose_iff_digits hp hk).2
  intro i hi
  rw [max_digits_of_pow_dvd hp hpow hpos hn i hi]
  exact Nat.le_pred_of_lt (Nat.mod_lt _ hp.pos)

/-- Subtracting one modulo `p` turns the strict upper bound on the resulting
representative into the interval `{1,…,u}` for the original representative. -/
theorem val_sub_one_lt_iff_mem_Icc {p u : ℕ} (hp : p.Prime) (hu : u < p)
    (z : ZMod p) :
    (z - 1).val < u ↔ z.val ∈ Finset.Icc 1 u := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  letI : Fact (1 < p) := ⟨hp.one_lt⟩
  by_cases hz : z = 0
  · subst z
    have hneg : ((0 : ZMod p) - 1).val = p - 1 := by
      rw [zero_sub, ZMod.neg_val]
      simp [ZMod.val_one p]
    rw [hneg]
    simp only [ZMod.val_zero, Finset.mem_Icc]
    omega
  · have hzpos : 0 < z.val := ZMod.val_pos.mpr hz
    have hone : (1 : ZMod p).val ≤ z.val := by
      rw [ZMod.val_one p]
      omega
    rw [ZMod.val_sub hone, ZMod.val_one p]
    simp only [Finset.mem_Icc]
    omega

/-- Abstract middle-prime adapter.  The two hypotheses state the units digit
and next digit of the actual natural upper entry. -/
theorem prime_dvd_choose_iff_middleForbidden {p n k u t : ℕ}
    (hp : p.Prime) (hk : k < p ^ 2) (hku : k / p = u) (hu : u < p)
    (c : (ZMod p)ˣ) (hn₀ : n % p = p - 1)
    (hn₁ : n / p % p = (((↑c : ZMod p) * (t : ZMod p)) - 1).val) :
    p ∣ n.choose k ↔ (t : ZMod p) ∈ middleForbidden p u c := by
  have hLucas := prime_not_dvd_choose_middle hp hk hku hn₀
  have hdvd : p ∣ n.choose k ↔ n / p % p < u := by
    simpa only [not_not, not_le] using not_congr hLucas
  rw [hdvd, hn₁, val_sub_one_lt_iff_mem_Icc hp hu]
  exact (mem_middleForbidden_iff hp hu c (t : ZMod p)).symm

/-- The first two digits of `p*c*t-1`, with no modular abstraction left. -/
theorem mul_sub_one_digits {p c t : ℕ} (hp : 0 < p) (hct : 0 < c * t) :
    (p * c * t - 1) % p = p - 1 ∧
      (p * c * t - 1) / p % p = (c * t - 1) % p := by
  exact ⟨mul_sub_one_mod hp hct, by rw [mul_sub_one_div hp hct]⟩

/-- Fully concrete middle-prime bridge for `n = M*t-1` and `M = p*c₀`.
The supplied unit is exactly the nonzero residue of `c₀` modulo `p`. -/
theorem prime_dvd_choose_iff_middleForbidden_mul {p M c₀ t n k u : ℕ}
    (hp : p.Prime) (hk : k < p ^ 2) (hku : k / p = u) (hu : u < p)
    (c : (ZMod p)ˣ) (hM : M = p * c₀) (hpos : 0 < M * t)
    (hn : n = M * t - 1) (hc : (c₀ : ZMod p) = (c : ZMod p)) :
    p ∣ n.choose k ↔ (t : ZMod p) ∈ middleForbidden p u c := by
  have hct : 0 < c₀ * t := by
    apply Nat.pos_of_mul_pos_left
    simpa [hM, mul_assoc] using hpos
  have hdigits := mul_sub_one_digits hp.pos hct
  have hn₀ : n % p = p - 1 := by
    rw [hn, hM]
    simpa [mul_assoc] using hdigits.1
  have hn₁ : n / p % p = (((↑c : ZMod p) * (t : ZMod p)) - 1).val := by
    rw [hn, hM]
    rw [show (p * c₀ * t - 1) / p % p = (c₀ * t - 1) % p from hdigits.2]
    rw [← ZMod.val_natCast]
    congr 1
    rw [Nat.cast_sub hct]
    push_cast
    rw [hc]
  exact prime_dvd_choose_iff_middleForbidden hp hk hku hu c hn₀ hn₁

/-- The lowest two base-`p` digits reconstruct reduction modulo `p²`. -/
theorem mod_sq_eq_twoDigits {p n : ℕ} :
    n % p ^ 2 = n % p + p * (n / p % p) := by
  rw [pow_two]
  calc
    n % (p * p) = n % (p * p) % p + p * (n % (p * p) / p) :=
      (Nat.mod_add_div (n % (p * p)) p).symm
    _ = n % p + p * (n / p % p) := by
      rw [Nat.mod_mod_of_dvd n (dvd_mul_right p p), Nat.mod_mul_right_div_self]

/-- Equality with an encoded residue is equivalent to equality of both
base-`p` digits. -/
theorem natCast_eq_topEncode_iff {p n a b : ℕ} (hp : 0 < p)
    (ha : a < p) (hb : b < p) :
    (n : ZMod (p ^ 2)) = topEncode p (a, b) ↔
      n % p = a ∧ n / p % p = b := by
  letI : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne'⟩
  have hab : a + p * b < p ^ 2 := by
    calc
      a + p * b < p + p * b := Nat.add_lt_add_right ha _
      _ = p * (b + 1) := by ring
      _ ≤ p * p := Nat.mul_le_mul_left p (Nat.succ_le_iff.mpr hb)
      _ = p ^ 2 := by ring
  constructor
  · intro h
    have hval := congrArg ZMod.val h
    simp only [topEncode, ZMod.val_natCast, ZMod.val_natCast_of_lt hab] at hval
    constructor
    · calc
        n % p = n % p ^ 2 % p := by
          symm
          exact Nat.mod_mod_of_dvd n (dvd_pow_self p (by norm_num))
        _ = (a + p * b) % p := by rw [hval]
        _ = a := by simp [Nat.mod_eq_of_lt ha]
    · calc
        n / p % p = n % (p * p) / p :=
          (Nat.mod_mul_right_div_self n p p).symm
        _ = n % p ^ 2 / p := by rw [pow_two]
        _ = (a + p * b) / p := by rw [hval]
        _ = b := by simp [Nat.add_mul_div_left, Nat.div_eq_of_lt ha, hp]
  · rintro ⟨h₀, h₁⟩
    apply ZMod.val_injective (p ^ 2)
    simp only [topEncode, ZMod.val_natCast, ZMod.val_natCast_of_lt hab]
    rw [mod_sq_eq_twoDigits, h₀, h₁]

/-- Explicit witness form for membership in the affine pullback of the
acceptable top-prime digit pairs. -/
theorem mem_topAllowedMultipliers_iff {p v : ℕ} (m : (ZMod (p ^ 2))ˣ)
    (t : ZMod (p ^ 2)) :
    t ∈ topAllowedMultipliers p v m ↔
      ∃ a ∈ Finset.Icc v (p - 1), ∃ b ∈ Finset.Icc 1 (p - 1),
        t = (↑(m⁻¹) : ZMod (p ^ 2)) * (topEncode p (a, b) + 1) := by
  constructor
  · rw [topAllowedMultipliers, Finset.mem_image]
    rintro ⟨r, hr, rfl⟩
    rw [topAllowedResidues, Finset.mem_image] at hr
    rcases hr with ⟨⟨a, b⟩, hab, rfl⟩
    rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
    exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    rw [topAllowedMultipliers, Finset.mem_image]
    refine ⟨topEncode p (a, b), ?_, rfl⟩
    rw [topAllowedResidues, Finset.mem_image]
    exact ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩

theorem not_mem_topForbidden_iff {p v : ℕ} (hp : 0 < p)
    (m : (ZMod (p ^ 2))ˣ) (t : ZMod (p ^ 2)) :
    t ∉ topForbidden p v hp m ↔ t ∈ topAllowedMultipliers p v m := by
  simp [topForbidden]

/-- Fully concrete removed-prime bridge.  `m` is the unit represented by the
construction modulus `M` modulo `p²`. -/
theorem prime_dvd_choose_iff_topForbidden_mul {p M t n k v : ℕ}
    (hp : p.Prime) (hv : v < p) (hk : k = p + v)
    (m : (ZMod (p ^ 2))ˣ) (hM : (M : ZMod (p ^ 2)) = (m : ZMod (p ^ 2)))
    (hpos : 0 < M * t) (hn : n = M * t - 1) :
    p ∣ n.choose k ↔ (t : ZMod (p ^ 2)) ∈ topForbidden p v hp.pos m := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  have hncast : (n : ZMod (p ^ 2)) = (m : ZMod (p ^ 2)) * (t : ZMod (p ^ 2)) - 1 := by
    rw [hn, Nat.cast_sub hpos]
    push_cast
    rw [hM]
  have hnondiv : ¬ p ∣ n.choose k ↔ (t : ZMod (p ^ 2)) ∉ topForbidden p v hp.pos m := by
    rw [prime_not_dvd_choose_removed hp hv hk, not_mem_topForbidden_iff hp.pos]
    constructor
    · rintro ⟨h₀, h₁⟩
      rw [mem_topAllowedMultipliers_iff]
      let a := n % p
      let b := n / p % p
      have ha : a ∈ Finset.Icc v (p - 1) := by
        refine Finset.mem_Icc.mpr ⟨h₀, ?_⟩
        exact Nat.le_pred_of_lt (Nat.mod_lt _ hp.pos)
      have hb : b ∈ Finset.Icc 1 (p - 1) := by
        refine Finset.mem_Icc.mpr ⟨h₁, ?_⟩
        exact Nat.le_pred_of_lt (Nat.mod_lt _ hp.pos)
      have hencode : (n : ZMod (p ^ 2)) = topEncode p (a, b) :=
        (natCast_eq_topEncode_iff hp.pos (Nat.mod_lt _ hp.pos)
          (Nat.mod_lt _ hp.pos)).mpr ⟨rfl, rfl⟩
      refine ⟨a, ha, b, hb, ?_⟩
      have hplus : (m : ZMod (p ^ 2)) * (t : ZMod (p ^ 2)) =
          topEncode p (a, b) + 1 := by
        rw [← hencode, hncast]
        ring
      calc
        (t : ZMod (p ^ 2)) = (↑(m⁻¹) : ZMod (p ^ 2)) *
            ((m : ZMod (p ^ 2)) * (t : ZMod (p ^ 2))) := by simp
        _ = (↑(m⁻¹) : ZMod (p ^ 2)) * (topEncode p (a, b) + 1) := by rw [hplus]
    · intro ht
      rw [mem_topAllowedMultipliers_iff] at ht
      rcases ht with ⟨a, ha, b, hb, ht⟩
      have hmt : (m : ZMod (p ^ 2)) * (t : ZMod (p ^ 2)) =
          topEncode p (a, b) + 1 := by
        rw [ht]
        simp
      have hnencode : (n : ZMod (p ^ 2)) = topEncode p (a, b) := by
        rw [hncast, hmt]
        ring
      have hdigits := (natCast_eq_topEncode_iff hp.pos
        (lt_of_le_of_lt (Finset.mem_Icc.mp ha).2 (Nat.sub_lt hp.pos zero_lt_one))
        (lt_of_le_of_lt (Finset.mem_Icc.mp hb).2 (Nat.sub_lt hp.pos zero_lt_one))).mp hnencode
      exact ⟨hdigits.1.symm ▸ (Finset.mem_Icc.mp ha).1,
        hdigits.2.symm ▸ (Finset.mem_Icc.mp hb).1⟩
  simpa only [not_not] using not_congr hnondiv

end Erdos1095

namespace Erdos1095.Effective

open Finset Sieve

noncomputable section

private def primeProduct (P : Finset ℕ) : ℕ := ∏ p ∈ P, p

private lemma primeProduct_pos {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p) :
    0 < primeProduct P :=
  Finset.prod_pos fun p hp => (hP p hp).pos

private lemma primeProduct_dvd_lcm {k : ℕ} {P : Finset ℕ} (hP : P ⊆ k.primesLE) :
    primeProduct P ∣ Nat.lcmUpto k := by
  apply Finset.prod_dvd_of_isRelPrime
  · intro p hp q hq hpq
    change IsRelPrime p q
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes
      (Nat.mem_primesLE.mp (hP hp)).2 (Nat.mem_primesLE.mp (hP hq)).2).mpr hpq)
  · intro p hp
    have hp' := Nat.mem_primesLE.mp (hP hp)
    exact Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hp'.2.one_le, hp'.1⟩)

private lemma factorization_primeProduct {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p)
    (p : ℕ) : (primeProduct P).factorization p = if p ∈ P then 1 else 0 := by
  rw [primeProduct, Nat.factorization_prod_apply (fun q hq => (hP q hq).ne_zero)]
  calc
    _ = ∑ q ∈ P, if q = p then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro q hq
      rw [(hP q hq).factorization]
      simp [Finsupp.single_apply]
    _ = _ := by simp [eq_comm]

private def sievePrimes (k y : ℕ) : Finset ℕ := k.primesLE \ y.primesLE

private structure Ready (k y : ℕ) (P : Finset ℕ) : Prop where
  removed_active : P ⊆ sievePrimes k y
  removed_top : ∀ p ∈ P, k < 2 * p
  active_square : ∀ p ∈ sievePrimes k y, k < p * p

private def modifiedModulus (k y : ℕ) (P : Finset ℕ) : ℕ :=
  (Nat.lcmUpto k * primeProduct y.primesLE) / primeProduct P

variable {k y : ℕ} {P : Finset ℕ}

private lemma removed_prime (h : Ready k y P) {p : ℕ} (hp : p ∈ P) : p.Prime :=
  (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp (h.removed_active hp)).1).2

private lemma removedProduct_dvd (h : Ready k y P) :
    primeProduct P ∣ Nat.lcmUpto k :=
  primeProduct_dvd_lcm (fun _ hp => (Finset.mem_sdiff.mp (h.removed_active hp)).1)

private lemma smallProduct_pos (y : ℕ) : 0 < primeProduct y.primesLE :=
  primeProduct_pos fun _ hp => (Nat.mem_primesLE.mp hp).2

private lemma modifiedModulus_mul (h : Ready k y P) :
    modifiedModulus k y P * primeProduct P = Nat.lcmUpto k * primeProduct y.primesLE :=
  Nat.div_mul_cancel ((removedProduct_dvd h).trans (dvd_mul_right _ _))

private lemma modifiedModulus_pos (h : Ready k y P) : 0 < modifiedModulus k y P := by
  by_contra! he
  have hmul := modifiedModulus_mul h
  rw [Nat.le_zero.mp he, zero_mul] at hmul
  exact (Nat.mul_pos (Nat.lcmUpto_pos k) (smallProduct_pos y)).ne' hmul.symm

private lemma factorization_modifiedModulus (h : Ready k y P) {p : ℕ} (hp : p.Prime) :
    (modifiedModulus k y P).factorization p =
      p.log k + (if p ∈ y.primesLE then 1 else 0) - (if p ∈ P then 1 else 0) := by
  rw [modifiedModulus, Nat.factorization_div ((removedProduct_dvd h).trans (dvd_mul_right _ _)),
    Nat.factorization_mul (Nat.lcmUpto_ne_zero k) (smallProduct_pos y).ne',
    Finsupp.coe_tsub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply, Nat.factorization_lcmUpto k hp,
    factorization_primeProduct (fun _ hq => (Nat.mem_primesLE.mp hq).2),
    factorization_primeProduct (fun _ hq => removed_prime h hq)]

private lemma small_pow_dvd_modulus (h : Ready k y P) {p : ℕ} (hp : p ∈ y.primesLE) :
    p ^ (p.log k + 1) ∣ modifiedModulus k y P := by
  have hprime := (Nat.mem_primesLE.mp hp).2
  have hnP : p ∉ P := fun hmem => (Finset.mem_sdiff.mp (h.removed_active hmem)).2 hp
  rw [hprime.pow_dvd_iff_le_factorization (modifiedModulus_pos h).ne',
    factorization_modifiedModulus h hprime, if_pos hp, if_neg hnP, Nat.sub_zero]

private lemma factorization_active (h : Ready k y P) {p : ℕ} (hp : p ∈ sievePrimes k y) :
    (modifiedModulus k y P).factorization p = if p ∈ P then 0 else 1 := by
  have hp' := Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1
  rw [factorization_modifiedModulus h hp'.2, if_neg (Finset.mem_sdiff.mp hp).2,
    Nat.log_eq_one_iff'.mpr ⟨hp'.1, h.active_square p hp⟩]
  split <;> decide


/-- Active sieve primes, above the small-prime cutoff. -/
private abbrev SieveIndex (k y : ℕ) := {p : ℕ // p ∈ sievePrimes k y}

private instance (k y : ℕ) : DecidableEq (SieveIndex k y) := Classical.decEq _

private theorem SieveIndex.prime (i : SieveIndex k y) : i.1.Prime :=
  (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp i.2).1).2

private theorem SieveIndex.le_k (i : SieveIndex k y) : i.1 ≤ k :=
  (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp i.2).1).1

private theorem removed_v_lt (h : Ready k y P) (i : SieveIndex k y) (hi : i.1 ∈ P) :
    k - i.1 < i.1 := by
  have htop := h.removed_top i.1 hi
  omega

/-! The residue construction below generalizes Yang’s Erdos1095/Construction/ForbiddenSystem.lean
    (Copyright 2026 Ethan Yang, Apache-2.0) to arbitrary small and removed prime sets. -/

/-- Translate a set of `ZMod q` residues to the canonical `Fin q`
representation used by the finite sieve. -/
def finResidues {q : ℕ} (hq : 0 < q) (s : Finset (ZMod q)) : Finset (Fin q) := by
  letI : NeZero q := ⟨hq.ne'⟩
  exact s.image fun z ↦ ⟨z.val, z.val_lt⟩

theorem card_finResidues {q : ℕ} (hq : 0 < q) (s : Finset (ZMod q)) :
    #(finResidues hq s) = #s := by
  letI : NeZero q := ⟨hq.ne'⟩
  rw [finResidues, Finset.card_image_iff.mpr]
  intro a _ b _ hab
  exact ZMod.val_injective q (Fin.ext_iff.mp hab)

theorem mem_finResidues_mod_iff {q t : ℕ} (hq : 0 < q) (s : Finset (ZMod q)) :
    (⟨t % q, Nat.mod_lt _ hq⟩ : Fin q) ∈ finResidues hq s ↔ (t : ZMod q) ∈ s := by
  letI : NeZero q := ⟨hq.ne'⟩
  constructor
  · rw [finResidues, Finset.mem_image]
    rintro ⟨z, hz, heq⟩
    have hval : z.val = t % q := Fin.ext_iff.mp heq
    have : z = (t : ZMod q) := by
      apply ZMod.val_injective q
      simpa [ZMod.val_natCast] using hval
    simpa [this] using hz
  · intro ht
    rw [finResidues, Finset.mem_image]
    refine ⟨(t : ZMod q), ht, ?_⟩
    apply Fin.ext
    simp [ZMod.val_natCast]

/-- Split a residue modulo `p²` into its high and low base-`p` digits. -/
def finSquareEquiv (p : ℕ) : Fin p × Fin p ≃ Fin (p ^ 2) :=
  (finProdFinEquiv : Fin p × Fin p ≃ Fin (p * p)).trans
    (finCongr (pow_two p).symm)

@[simp] theorem finSquareEquiv_symm_snd_val {p : ℕ} (x : Fin (p ^ 2)) :
    ((finSquareEquiv p).symm x).2.val = x.val % p := by
  simp [finSquareEquiv, finProdFinEquiv]

/-- Lift a set modulo `p` to all of its residue classes modulo `p²`.
The second coordinate is the low digit, so reduction modulo `p` recovers the
original set. -/
def middleLift {p : ℕ} (hp : 0 < p) (s : Finset (ZMod p)) :
    Finset (Fin (p ^ 2)) :=
  ((Finset.univ : Finset (Fin p)) ×ˢ finResidues hp s).map
    (finSquareEquiv p).toEmbedding

theorem card_middleLift {p : ℕ} (hp : 0 < p) (s : Finset (ZMod p)) :
    #(middleLift hp s) = p * #s := by
  rw [middleLift, Finset.card_map, Finset.card_product, card_finResidues]
  simp

theorem mem_middleLift_mod_iff {p t : ℕ} (hp : 0 < p) (s : Finset (ZMod p)) :
    (⟨t % p ^ 2, Nat.mod_lt _ (pow_pos hp 2)⟩ : Fin (p ^ 2)) ∈ middleLift hp s ↔
      (t : ZMod p) ∈ s := by
  letI : NeZero p := ⟨hp.ne'⟩
  let x : Fin (p ^ 2) := ⟨t % p ^ 2, Nat.mod_lt _ (pow_pos hp 2)⟩
  let ab : Fin p × Fin p := (finSquareEquiv p).symm x
  have hmem : x ∈ middleLift hp s ↔ ab.2 ∈ finResidues hp s := by
    change x ∈ ((Finset.univ : Finset (Fin p)) ×ˢ finResidues hp s).map
      (finSquareEquiv p).toEmbedding ↔ _
    constructor
    · intro hx
      obtain ⟨y, hy, hey⟩ := Finset.mem_map.mp hx
      have hyeq : y = ab := by
        apply (finSquareEquiv p).injective
        simpa [ab] using hey
      rw [hyeq] at hy
      exact (Finset.mem_product.mp hy).2
    · intro hb
      apply Finset.mem_map.mpr
      refine ⟨ab, Finset.mem_product.mpr ⟨Finset.mem_univ _, hb⟩, ?_⟩
      simp [ab]
  have hab : ab.2.val = t % p := by
    rw [show ab.2.val = x.val % p from finSquareEquiv_symm_snd_val x]
    dsimp [x]
    exact Nat.mod_mod_of_dvd t (dvd_pow_self p (by norm_num))
  have hbase : ab.2 ∈ finResidues hp s ↔ (ab.2.val : ZMod p) ∈ s := by
    have hm := mem_finResidues_mod_iff (t := ab.2.val) hp s
    simpa [Nat.mod_eq_of_lt ab.2.isLt] using hm
  rw [show (⟨t % p ^ 2, Nat.mod_lt _ (pow_pos hp 2)⟩ : Fin (p ^ 2)) = x from rfl,
    hmem, hbase]
  have hz : (ab.2.val : ZMod p) = (t : ZMod p) := by
    apply ZMod.val_injective p
    simp [ZMod.val_natCast, hab]
  rw [hz]

private theorem middle_factorization (h : Ready k y P)
    (i : SieveIndex k y) (hrem : i.1 ∉ P) :
    (modifiedModulus k y P).factorization i.1 = 1 := by
  rw [factorization_active h i.2, if_neg hrem]

private theorem middle_dvd (h : Ready k y P)
    (i : SieveIndex k y) (hrem : i.1 ∉ P) :
    i.1 ∣ modifiedModulus k y P := by
  rw [i.prime.dvd_iff_one_le_factorization (modifiedModulus_pos h).ne',
    middle_factorization h i hrem]

/-- The natural cofactor `M/p` for a middle prime. -/
def middleCofactor (P : Finset ℕ) (i : SieveIndex k y) : ℕ :=
  modifiedModulus k y P / i.1

theorem modifiedModulus_eq_mul_middleCofactor (h : Ready k y P)
    (i : SieveIndex k y) (hrem : i.1 ∉ P) :
    modifiedModulus k y P = i.1 * middleCofactor P i := by
  exact (Nat.mul_div_cancel' (middle_dvd h i hrem)).symm

private theorem middle_not_dvd_cofactor (h : Ready k y P)
    (i : SieveIndex k y) (hrem : i.1 ∉ P) :
    ¬ i.1 ∣ middleCofactor P i := by
  intro hdvd
  have hp2 : i.1 ^ 2 ∣ modifiedModulus k y P := by
    obtain ⟨d, hd⟩ := hdvd
    refine ⟨d, ?_⟩
    rw [modifiedModulus_eq_mul_middleCofactor h i hrem, hd, pow_two]
    ring
  have := (i.prime.pow_dvd_iff_le_factorization (modifiedModulus_pos h).ne').1 hp2
  rw [middle_factorization h i hrem] at this
  omega

private theorem middleCofactor_coprime (h : Ready k y P)
    (i : SieveIndex k y) (hrem : i.1 ∉ P) :
    Nat.Coprime (middleCofactor P i) i.1 := by
  rw [Nat.coprime_comm, i.prime.coprime_iff_not_dvd]
  exact middle_not_dvd_cofactor h i hrem

/-- The nonzero middle cofactor as a unit modulo `p`. -/
def middleUnit (h : Ready k y P) (i : SieveIndex k y)
    (hrem : i.1 ∉ P) : (ZMod i.1)ˣ :=
  ZMod.unitOfCoprime (middleCofactor P i) (middleCofactor_coprime h i hrem)

@[simp] theorem coe_middleUnit (h : Ready k y P) (i : SieveIndex k y)
    (hrem : i.1 ∉ P) :
    ((middleUnit h i hrem : (ZMod i.1)ˣ) : ZMod i.1) = middleCofactor P i :=
  ZMod.coe_unitOfCoprime _ _

private theorem removed_not_dvd (h : Ready k y P)
    (i : SieveIndex k y) (hrem : i.1 ∈ P) :
    ¬ i.1 ∣ modifiedModulus k y P := by
  rw [i.prime.dvd_iff_one_le_factorization (modifiedModulus_pos h).ne',
    factorization_active h i.2, if_pos hrem]
  decide

private theorem modified_coprime_removed_sq (h : Ready k y P)
    (i : SieveIndex k y) (hrem : i.1 ∈ P) :
    Nat.Coprime (modifiedModulus k y P) (i.1 ^ 2) := by
  have hp : Nat.Coprime (modifiedModulus k y P) i.1 := by
    rw [Nat.coprime_comm, i.prime.coprime_iff_not_dvd]
    exact removed_not_dvd h i hrem
  exact hp.pow_right 2

/-- The modified modulus as a unit modulo `p²` for a removed prime. -/
def removedUnit (h : Ready k y P) (i : SieveIndex k y)
    (hrem : i.1 ∈ P) : (ZMod (i.1 ^ 2))ˣ :=
  ZMod.unitOfCoprime (modifiedModulus k y P) (modified_coprime_removed_sq h i hrem)

@[simp] theorem coe_removedUnit (h : Ready k y P) (i : SieveIndex k y)
    (hrem : i.1 ∈ P) :
    ((removedUnit h i hrem : (ZMod (i.1 ^ 2))ˣ) : ZMod (i.1 ^ 2)) =
      modifiedModulus k y P :=
  ZMod.coe_unitOfCoprime _ _

/-- The modulus attached to an active prime. -/
abbrev sieveModulus (i : SieveIndex k y) : ℕ :=
  i.1 ^ 2

/-- The actual forbidden multiplier classes. -/
def sieveForbidden (h : Ready k y P) (i : SieveIndex k y) :
    Finset (Fin (sieveModulus i)) := by
  classical
  by_cases hrem : i.1 ∈ P
  · simp only [sieveModulus]
    exact finResidues (pow_pos i.prime.pos 2)
      (topForbidden i.1 (k - i.1) i.prime.pos (removedUnit h i hrem))
  · simp only [sieveModulus]
    exact middleLift i.prime.pos
      (middleForbidden i.1 (k / i.1) (middleUnit h i hrem))

/-- The residue system consumed by the unconditional finite sieve. -/
def residueSystem (h : Ready k y P) :
    ResidueSystem (SieveIndex k y) where
  modulus := sieveModulus
  modulus_pos i := pow_pos i.prime.pos 2
  forbidden := sieveForbidden h
  pairwise_coprime := by
    intro i j hij
    have hijv : i.1 ≠ j.1 := fun heq ↦ hij (Subtype.ext heq)
    have hcop := (Nat.coprime_primes i.prime j.prime).2 hijv
    dsimp only [Function.onFun, sieveModulus]
    exact hcop.pow 2 2

/-- All indices are active; `attach` is the finite sieve index set. -/
def sieveIndices (k y : ℕ) : Finset (SieveIndex k y) := (sievePrimes k y).attach

@[simp] theorem mem_sieveIndices (i : SieveIndex k y) :
    i ∈ sieveIndices k y := Finset.mem_attach _ _

@[simp] theorem card_sieveIndices (k y : ℕ) :
    #(sieveIndices k y) = #(sievePrimes k y) := Finset.card_attach

theorem card_sieveIndices_le (k : ℕ) : #(sieveIndices k y) ≤ k := by
  rw [card_sieveIndices]
  apply (Finset.card_le_card ?_).trans_eq
    (show #(Finset.Icc 1 k) = k by simp)
  intro p hp
  have hdata := Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1
  exact Finset.mem_Icc.mpr ⟨hdata.2.one_le, hdata.1⟩

theorem middle_u_lt (h : Ready k y P) (i : SieveIndex k y) :
    k / i.1 < i.1 := by
  rw [Nat.div_lt_iff_lt_mul i.prime.pos]
  exact h.active_square i.1 i.2

theorem card_sieveForbidden_middle (h : Ready k y P)
    (i : SieveIndex k y) (hrem : i.1 ∉ P) :
    #(sieveForbidden h i) = i.1 * (k / i.1) := by
  unfold sieveForbidden
  split
  · contradiction
  · simp only [id_eq]
    rw [card_middleLift, card_middleForbidden (middle_u_lt h i)]

theorem card_sieveForbidden_removed (h : Ready k y P)
    (i : SieveIndex k y) (hrem : i.1 ∈ P) :
    #(sieveForbidden h i) =
      i.1 * (k - i.1) + i.1 - (k - i.1) := by
  unfold sieveForbidden
  split
  · simp only [id_eq]
    rw [card_finResidues,
      card_topForbidden_eq i.prime.pos (removed_v_lt h i hrem)]
  · contradiction

theorem sieveDensity_middle (h : Ready k y P)
    (i : SieveIndex k y) (hrem : i.1 ∉ P) :
    (residueSystem h).density i = (k / i.1 : ℕ) / (i.1 : ℝ) := by
  rw [ResidueSystem.density]
  change (#(sieveForbidden h i) : ℝ) / sieveModulus i = _
  rw [card_sieveForbidden_middle h i hrem, sieveModulus]
  push_cast
  field_simp

theorem sieveDensity_removed (h : Ready k y P)
    (i : SieveIndex k y) (hrem : i.1 ∈ P) :
    (residueSystem h).density i =
      (i.1 * (k - i.1) + i.1 - (k - i.1) : ℕ) / (i.1 ^ 2 : ℝ) := by
  rw [ResidueSystem.density]
  change (#(sieveForbidden h i) : ℝ) / sieveModulus i = _
  rw [card_sieveForbidden_removed h i hrem, sieveModulus]
  norm_cast

theorem card_sieveForbidden_le_sq (_hk : 1 ≤ k)
    (h : Ready k y P) (i : SieveIndex k y) :
    #(sieveForbidden h i) ≤ k ^ 2 := by
  have hcard := (residueSystem h).card_forbidden_le_modulus i
  change #(sieveForbidden h i) ≤ k ^ 2
  apply hcard.trans
  change sieveModulus i ≤ k ^ 2
  exact Nat.pow_le_pow_left i.le_k 2

/-- A singleton sieve hit is exactly divisibility by its active prime. -/
theorem hits_singleton_iff_dvd_choose {t : ℕ} (h : Ready k y P)
    (ht : 0 < t) (i : SieveIndex k y) :
    (residueSystem h).Hits {i} t ↔
      i.1 ∣ (modifiedModulus k y P * t - 1).choose k := by
  rw [(residueSystem h).hits_singleton_iff]
  change (⟨t % sieveModulus i, Nat.mod_lt _ (by
      exact (residueSystem h).modulus_pos i)⟩ : Fin (sieveModulus i)) ∈
        sieveForbidden h i ↔ _
  have hMt : 0 < modifiedModulus k y P * t := Nat.mul_pos (modifiedModulus_pos h) ht
  by_cases hrem : i.1 ∈ P
  · simp only [sieveModulus, sieveForbidden, hrem, id_eq]
    change (⟨t % (i.1 ^ 2), Nat.mod_lt _ (pow_pos i.prime.pos 2)⟩ : Fin (i.1 ^ 2)) ∈
        finResidues (pow_pos i.prime.pos 2)
          (topForbidden i.1 (k - i.1) i.prime.pos (removedUnit h i hrem)) ↔ _
    rw [mem_finResidues_mod_iff]
    have hipk : i.1 ≤ k := i.le_k
    exact (prime_dvd_choose_iff_topForbidden_mul i.prime (removed_v_lt h i hrem)
      (by omega) (removedUnit h i hrem)
      (by simp) hMt rfl).symm
  · simp only [sieveModulus, sieveForbidden, hrem, id_eq]
    change (⟨t % (i.1 ^ 2), Nat.mod_lt _ (pow_pos i.prime.pos 2)⟩ : Fin (i.1 ^ 2)) ∈
        middleLift i.prime.pos
          (middleForbidden i.1 (k / i.1) (middleUnit h i hrem)) ↔ _
    rw [mem_middleLift_mod_iff]
    exact (prime_dvd_choose_iff_middleForbidden_mul i.prime
      (by simpa [pow_two] using h.active_square i.1 i.2) rfl (middle_u_lt h i)
      (middleUnit h i hrem) (modifiedModulus_eq_mul_middleCofactor h i hrem)
      hMt rfl (by simp)).symm

private lemma small_witness_bound (h : Ready k y P) (hy : 3 ≤ y) (hk : 3 ≤ k) :
    k + 2 < modifiedModulus k y P := by
  have hp2 : 2 ∈ y.primesLE := Nat.mem_primesLE.mpr ⟨by omega, Nat.prime_two⟩
  have hp3 : 3 ∈ y.primesLE := Nat.mem_primesLE.mpr ⟨hy, Nat.prime_three⟩
  have hd2 := small_pow_dvd_modulus h hp2
  have hd3 := small_pow_dvd_modulus h hp3
  have hcop := ((Nat.coprime_primes Nat.prime_two Nat.prime_three).mpr (by decide)).pow
    ((2 : ℕ).log k + 1) ((3 : ℕ).log k + 1)
  have hsize := Nat.le_of_dvd (modifiedModulus_pos h) (hcop.mul_dvd_of_dvd_of_dvd hd2 hd3)
  have hpow2 : k < 2 ^ ((2 : ℕ).log k + 1) := Nat.lt_pow_succ_log_self (by decide) k
  have hpow3 : 3 ≤ 3 ^ ((3 : ℕ).log k + 1) := by
    rw [pow_succ]; have : 0 < 3 ^ (3 : ℕ).log k := by positivity
    omega
  have htimes := Nat.mul_le_mul_left (2 ^ ((2 : ℕ).log k + 1)) hpow3
  omega

private lemma witness_of_survivor {T : ℕ} (h : Ready k y P) (hy : 3 ≤ y) (hk : 3 ≤ k)
    (hT : T * primeProduct y.primesLE ≤ primeProduct P)
    (hs : 0 < (residueSystem h).survivorCount (sieveIndices k y) T) :
    ∃ n : ℕ, k + 1 < n ∧ n < Nat.lcmUpto k ∧ ∀ p : ℕ, p.Prime → p ∣ n.choose k → k < p := by
  classical
  rw [ResidueSystem.survivorCount] at hs
  have hnonempty := Finset.card_pos.mp hs
  obtain ⟨t, ht⟩ := hnonempty
  simp only [Finset.mem_filter, Finset.mem_Icc] at ht
  let B := modifiedModulus k y P
  have htpos : 0 < t := ht.1.1
  have hBpos : 0 < B := modifiedModulus_pos h
  have hBtpos : 0 < B * t := Nat.mul_pos hBpos htpos
  refine ⟨B * t - 1, ?_, ?_, ?_⟩
  · have hB := small_witness_bound h hy hk
    have hmul : B ≤ B * t := by simpa using Nat.mul_le_mul_left B htpos
    change k + 2 < B at hB
    omega
  · have hprod : B * (t * primeProduct y.primesLE) ≤ B * primeProduct P :=
      Nat.mul_le_mul_left B ((Nat.mul_le_mul_right _ ht.1.2).trans hT)
    rw [← Nat.mul_assoc, show B * primeProduct P = _ from modifiedModulus_mul h] at hprod
    have hsize : B * t ≤ Nat.lcmUpto k := Nat.le_of_mul_le_mul_right hprod (smallProduct_pos y)
    omega
  · intro p hp hpd
    by_contra! hpk
    by_cases hsmall : p ∈ y.primesLE
    · exact prime_not_dvd_choose_mul_sub_one hp (Nat.lt_pow_succ_log_self hp.one_lt k)
        (small_pow_dvd_modulus h hsmall) hBtpos rfl hpd
    · let i : SieveIndex k y := ⟨p, Finset.mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨hpk, hp⟩, hsmall⟩⟩
      exact ht.2 i (mem_sieveIndices i) ((hits_singleton_iff_dvd_choose h htpos i).mpr hpd)

/-- A numerical sieve inequality suffices for a witness below the original lcm. -/

private lemma sieveError_le_exp_density {ι : Type*} [DecidableEq ι]
    (sys : ResidueSystem ι) (I : Finset ι) (J : ℕ) {B : ℝ} (hB : 1 ≤ B)
    (hmod : ∀ i ∈ I, (sys.modulus i : ℝ) ≤ B) :
    (sys.sieveError I J : ℝ) ≤ B ^ J * Real.exp (sys.totalDensity I) := by
  classical
  rw [sys.sieveError_eq_sum_degrees]
  push_cast
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Real.sum_le_exp_of_nonneg (sys.totalDensity_nonneg I) (J + 1)) (by positivity))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  have hdegreeJ : j ≤ J := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hsum : (∑ S ∈ I.powersetCard j, (sys.forbiddenProduct S : ℝ)) ≤
      B ^ J * sys.elementaryDensity I j := by
    rw [ResidueSystem.elementaryDensity, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro S hS
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hS
    have hprod : (sys.combinedModulus S : ℝ) ≤ B ^ J := by
      rw [ResidueSystem.combinedModulus, Nat.cast_prod]
      calc
        (∏ i ∈ S, (sys.modulus i : ℝ)) ≤ ∏ _i ∈ S, B := by
          apply Finset.prod_le_prod
          · intro i _; positivity
          · intro i hi; exact hmod i (hsub hi)
        _ = B ^ j := by simp [hcard]
        _ ≤ B ^ J := pow_le_pow_right₀ hB hdegreeJ
    have hmodpos : (0 : ℝ) < sys.combinedModulus S := by
      exact_mod_cast sys.combinedModulus_pos S
    rw [sys.densityProduct_eq, ← mul_div_assoc, le_div_iff₀ hmodpos, mul_comm (B ^ J)]
    exact mul_le_mul_of_nonneg_left hprod (by positivity)
  exact hsum.trans (mul_le_mul_of_nonneg_left
    (sys.elementaryDensity_le_pow_div_factorial I j) (by positivity))
private lemma witness_of_sieve_bound {T J : ℕ} {M : ℝ}
    (h : Ready k y P) (hy : 3 ≤ y) (hk : 3 ≤ k)
    (hT : T * primeProduct y.primesLE ≤ primeProduct P) (hJ : Odd J)
    (hhalf : ∀ i ∈ sieveIndices k y, (residueSystem h).density i ≤ 1 / 2)
    (hM : (residueSystem h).totalDensity (sieveIndices k y) ≤ M)
    (hnum : (k : ℝ) ^ (2 * J) * Real.exp M +
      (T : ℝ) * (M ^ (J + 1) / (J + 1).factorial) < (T : ℝ) * Real.exp (-2 * M)) :
    ∃ n : ℕ, k + 1 < n ∧ n < Nat.lcmUpto k ∧ ∀ p : ℕ, p.Prime → p ∣ n.choose k → k < p := by
  let sys := residueSystem h
  let I := sieveIndices k y
  have hMnonneg : 0 ≤ M := (sys.totalDensity_nonneg I).trans hM
  have hpow : sys.totalDensity I ^ (J + 1) / (J + 1).factorial ≤
      M ^ (J + 1) / (J + 1).factorial := by
    gcongr
    exact sys.totalDensity_nonneg I
  have hexp : Real.exp (-2 * M) ≤ Real.exp (-2 * sys.totalDensity I) := by
    exact Real.exp_le_exp.mpr (by linarith)
  have hs := sys.finiteSieve_exp_lower I T hJ hhalf
  have herrR := sieveError_le_exp_density sys I J
    (B := (k : ℝ) ^ 2) (one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ k)))
    (fun i _ => by exact_mod_cast Nat.pow_le_pow_left i.le_k 2)
  rw [← pow_mul] at herrR
  have herrM := herrR.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr hM) (by positivity : 0 ≤ (k : ℝ) ^ (2 * J)))
  have hpos : (0 : ℝ) < sys.survivorCount I T := by
    have hTnonneg : (0 : ℝ) ≤ T := by positivity
    have hcomp := mul_le_mul_of_nonneg_left (sub_le_sub hexp hpow) hTnonneg
    nlinarith only [hnum, hs, herrM, hcomp]
  exact witness_of_survivor h hy hk hT (by exact_mod_cast hpos)

private lemma factorial_tail_six (m : ℕ) (hm : 1 ≤ m) :
    (m : ℝ) ^ (6 * m) / (6 * m).factorial ≤ (2 : ℝ)⁻¹ ^ (6 * m) := by
  let N := 6 * m
  have hN : 1 ≤ N := by dsimp [N]; omega
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hmr : (0 : ℝ) ≤ m := by positivity
  have hpi : (1 : ℝ) ≤ 2 * Real.pi * N := by nlinarith [Real.pi_gt_three]
  have hsqrt : 1 ≤ Real.sqrt (2 * Real.pi * N) := by simpa using Real.sqrt_le_sqrt hpi
  have hbase : (2 : ℝ) * m ≤ (N : ℝ) / Real.exp 1 := by
    apply (le_div_iff₀ (Real.exp_pos _)).mpr
    simp only [N, Nat.cast_mul, Nat.cast_ofNat]
    nlinarith [mul_le_mul_of_nonneg_left Real.exp_one_lt_three.le hmr]
  have hpnonneg : 0 ≤ ((N : ℝ) / Real.exp 1) ^ N := by positivity
  have hlow : ((2 : ℝ) * m) ^ N ≤ N.factorial := by
    calc
      _ ≤ ((N : ℝ) / Real.exp 1) ^ N := pow_le_pow_left₀ (by positivity) hbase _
      _ ≤ Real.sqrt (2 * Real.pi * N) * ((N : ℝ) / Real.exp 1) ^ N := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hsqrt hpnonneg
      _ ≤ _ := Stirling.le_factorial_stirling N
  change (m : ℝ) ^ N / N.factorial ≤ (2 : ℝ)⁻¹ ^ N
  rw [div_le_iff₀ (by positivity)]
  calc
    _ = (2 : ℝ)⁻¹ ^ N * ((2 : ℝ) * m) ^ N := by
      rw [← mul_pow]
      congr 1
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hlow (by positivity)

private lemma exp_mul_nat_le_pow_two (a b : ℝ) (m n : ℕ)
    (hb : a ≤ b * Real.log 2) (hn : (n : ℝ) = b * m) :
    Real.exp (a * (m : ℝ)) ≤ (2 : ℝ) ^ n := by
  rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  rw [hn]
  nlinarith only [mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α := ℝ) m)]

private lemma numeric_sieve_bound {k m H J : ℕ} (hm : 1 ≤ m)
    (hJ : J + 1 = 6 * m) (hH : 2 * J * ((2 : ℕ).log k + 1) + 5 * m + 2 ≤ H) :
    (k : ℝ) ^ (2 * J) * Real.exp m +
      (2 : ℝ) ^ H * ((m : ℝ) ^ (J + 1) / (J + 1).factorial) <
      (2 : ℝ) ^ H * Real.exp (-2 * (m : ℝ)) := by
  let L := (2 : ℕ).log k + 1
  have hk : (k : ℝ) ≤ 2 ^ L := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) k).le
  have hkpow : (k : ℝ) ^ (2 * J) ≤ (2 : ℝ) ^ (2 * J * L) := by
    calc
      _ ≤ ((2 : ℝ) ^ L) ^ (2 * J) := pow_le_pow_left₀ (Nat.cast_nonneg k) hk _
      _ = _ := by rw [← pow_mul, mul_comm L]
  have e3 : Real.exp (3 * (m : ℝ)) ≤ (2 : ℝ) ^ (5 * m) :=
    exp_mul_nat_le_pow_two 3 5 m _ (by linarith [Real.log_two_gt_d9]) (by push_cast; rfl)
  have e2 : Real.exp (2 * (m : ℝ)) ≤ (2 : ℝ) ^ (3 * m) :=
    exp_mul_nat_le_pow_two 2 3 m _ (by linarith [Real.log_two_gt_d9]) (by push_cast; rfl)
  have tail := factorial_tail_six m hm
  have hdisc : (k : ℝ) ^ (2 * J) * Real.exp (3 * (m : ℝ)) ≤ (2 : ℝ) ^ H / 4 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr
    calc
      _ ≤ (2 : ℝ) ^ (2 * J * L) * 2 ^ (5 * m) * 2 ^ 2 := by
        norm_num; gcongr
      _ = (2 : ℝ) ^ (2 * J * L + 5 * m + 2) := by simp only [pow_add]
      _ ≤ (2 : ℝ) ^ H := pow_le_pow_right₀ (by norm_num) hH
  have htail : ((m : ℝ) ^ (J + 1) / (J + 1).factorial) * Real.exp (2 * (m : ℝ)) ≤ 1 / 4 := by
    rw [hJ]
    calc
      _ ≤ (2 : ℝ)⁻¹ ^ (6 * m) * 2 ^ (3 * m) := by gcongr
      _ = (2 : ℝ)⁻¹ ^ (3 * m) := by
        rw [show 6 * m = 3 * m + 3 * m by omega, pow_add, mul_assoc, inv_pow,
          inv_mul_cancel₀ (by positivity), mul_one]
      _ ≤ (2 : ℝ)⁻¹ ^ 2 := by
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = _ := by norm_num
  refine lt_of_mul_lt_mul_right (a := Real.exp (2 * (m : ℝ))) ?_ (Real.exp_nonneg _)
  rw [add_mul, mul_assoc, ← Real.exp_add, show (m : ℝ) + 2 * m = 3 * m by ring,
    mul_assoc, mul_assoc, ← Real.exp_add, show (-2 : ℝ) * m + 2 * m = 0 by ring,
    Real.exp_zero, mul_one]
  have ht := mul_le_mul_of_nonneg_left htail (show (0 : ℝ) ≤ 2 ^ H by positivity)
  linarith [show (0 : ℝ) < 2 ^ H by positivity]

private lemma middle_density_le (h : Ready k y P) (i : SieveIndex k y) (hi : i.1 ∉ P) :
    (residueSystem h).density i ≤ (k : ℝ) / (i.1 : ℝ) ^ 2 := by
  have hp : (0 : ℝ) < i.1 := by exact_mod_cast i.prime.pos
  rw [sieveDensity_middle h i hi, div_le_div_iff₀ hp (sq_pos_of_pos hp)]
  have hdiv : (↑(k / i.1) : ℝ) * (i.1 : ℝ) ≤ k := by exact_mod_cast Nat.div_mul_le_self k i.1
  nlinarith [mul_le_mul_of_nonneg_right hdiv hp.le]

private lemma removed_density_le (h : Ready k y P) (i : SieveIndex k y) (hi : i.1 ∈ P) :
    (residueSystem h).density i ≤ ((k : ℝ) + 1) / i.1 - 1 := by
  rw [sieveDensity_removed h i hi]
  have hp : (0 : ℝ) < i.1 := by exact_mod_cast i.prime.pos
  have hnum : (↑(i.1 * (k - i.1) + i.1 - (k - i.1)) : ℝ) ≤
      (i.1 : ℝ) * ((k : ℝ) - i.1 + 1) := by
    have hsub := Nat.sub_le (i.1 * (k - i.1) + i.1) (k - i.1)
    calc
      _ ≤ (↑(i.1 * (k - i.1) + i.1) : ℝ) := by exact_mod_cast hsub
      _ = _ := by push_cast [Nat.cast_sub i.le_k]; ring
  calc
    _ ≤ (i.1 : ℝ) * ((k : ℝ) - i.1 + 1) / (i.1 : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right hnum (by positivity)
    _ = _ := by field_simp; ring

private lemma sieve_density_half (h : Ready k y P)
    (hsq : ∀ p ∈ sievePrimes k y, 2 * k ≤ p * p)
    (htop : ∀ p ∈ P, 2 * (k + 1) ≤ 3 * p) (i : SieveIndex k y) :
    (residueSystem h).density i ≤ 1 / 2 := by
  have hp : (0 : ℝ) < i.1 := by exact_mod_cast i.prime.pos
  by_cases hi : i.1 ∈ P
  · apply (removed_density_le h i hi).trans
    have hineq : (2 : ℝ) * ((k : ℝ) + 1) ≤ 3 * i.1 := by exact_mod_cast htop i.1 hi
    have hdiv : ((k : ℝ) + 1) / (i.1 : ℝ) ≤ 3 / 2 := by
      exact (div_le_iff₀ hp).mpr (by linarith)
    linarith
  · apply (middle_density_le h i hi).trans
    have hineq : (2 : ℝ) * k ≤ i.1 * (i.1 : ℝ) := by exact_mod_cast hsq i.1 i.2
    exact (div_le_iff₀ (sq_pos_of_pos hp)).mpr (by linarith [sq (i.1 : ℝ)])

private def removedIn (a z : ℕ) : Finset ℕ := a.primesLE \ z.primesLE

private lemma block_ready {a b y z k : ℕ} (hak : a ≤ k) (hkb : k ≤ b) (hyz : y ≤ z)
    (hsq : 2 * b < (y + 1) * (y + 1)) (htop : b ≤ 2 * z) :
    Ready k y (removedIn a z) := by
  have data (p : ℕ) (hp : p ∈ removedIn a z) : p.Prime ∧ z < p ∧ p ≤ a := by
    rw [removedIn, Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE] at hp
    exact ⟨hp.1.2, lt_of_not_ge fun h => hp.2 ⟨h, hp.1.2⟩, hp.1.1⟩
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨hprime, hzp, hpa⟩ := data p hp
    rw [sievePrimes, Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE]
    exact ⟨⟨hpa.trans hak, hprime⟩, fun hpy => (hyz.trans_lt hzp).not_ge hpy.1⟩
  · intro p hp
    have hzp := (data p hp).2.1
    omega
  · intro p hp
    have hprime := (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1).2
    have hlt : y < p := lt_of_not_ge fun hle =>
      (Finset.mem_sdiff.mp hp).2 (Nat.mem_primesLE.mpr ⟨hle, hprime⟩)
    have hpstep : y + 1 ≤ p := hlt
    have hmul := Nat.mul_le_mul hpstep hpstep
    omega

private lemma block_local_density_le_half {a b y z k : ℕ} (hk : k ≤ b)
    (hsq : 2 * b < (y + 1) * (y + 1)) (hz : 2 * (b + 1) ≤ 3 * (z + 1))
    (h : Ready k y (removedIn a z)) (i : SieveIndex k y) :
    (residueSystem h).density i ≤ 1 / 2 := by
  apply sieve_density_half h _ _ i
  · intro p hp
    have hprime := (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1).2
    have hlt : y < p := lt_of_not_ge fun hle =>
      (Finset.mem_sdiff.mp hp).2 (Nat.mem_primesLE.mpr ⟨hle, hprime⟩)
    have hpstep : y + 1 ≤ p := hlt
    have hmul := Nat.mul_le_mul hpstep hpstep
    omega
  · intro p hp
    have hpdata := Finset.mem_sdiff.mp hp
    have hprime := (Nat.mem_primesLE.mp hpdata.1).2
    have hlt : z < p := lt_of_not_ge fun hle =>
      hpdata.2 (Nat.mem_primesLE.mpr ⟨hle, hprime⟩)
    omega

private def densityMajorant (b : ℕ) (P : Finset ℕ) (p : ℕ) : ℝ :=
  if p ∈ P then ((b : ℝ) + 1) / p - 1 else (b : ℝ) / (p : ℝ) ^ 2

private lemma block_total_density_le {b : ℕ} (h : Ready k y P) (hk : k ≤ b)
    (hP : P ⊆ b.primesLE) : (residueSystem h).totalDensity (sieveIndices k y) ≤
      ∑ p ∈ sievePrimes b y, densityMajorant b P p := by
  classical
  unfold ResidueSystem.totalDensity sieveIndices
  calc
    (∑ i ∈ (sievePrimes k y).attach, (residueSystem h).density i) ≤
        ∑ i ∈ (sievePrimes k y).attach, densityMajorant b P (i : ℕ) := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : i.1 ∈ P
      · rw [densityMajorant, if_pos hi]
        apply (removed_density_le h i hi).trans
        gcongr
      · rw [densityMajorant, if_neg hi]
        apply (middle_density_le h i hi).trans
        gcongr
    _ = ∑ p ∈ sievePrimes k y, densityMajorant b P p := Finset.sum_attach _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro p hp
        obtain ⟨hpk, hpy⟩ := Finset.mem_sdiff.mp hp
        obtain ⟨hle, hprime⟩ := Nat.mem_primesLE.mp hpk
        exact Finset.mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨hle.trans hk, hprime⟩, hpy⟩
      · intro p hp _
        by_cases hmem : p ∈ P
        · rw [densityMajorant, if_pos hmem]
          have hpdata := Nat.mem_primesLE.mp (hP hmem)
          have hpos : (0 : ℝ) < p := by exact_mod_cast hpdata.2.pos
          have hp_le : (p : ℝ) ≤ b := by exact_mod_cast hpdata.1
          apply sub_nonneg.mpr
          apply (le_div_iff₀ hpos).mpr
          linarith
        · rw [densityMajorant, if_neg hmem]
          positivity

private lemma pow_log_product_le {S : Finset ℕ} (hpos : ∀ p ∈ S, 0 < p) :
    2 ^ (∑ p ∈ S, (2 : ℕ).log p) ≤ primeProduct S := by
  rw [← Finset.prod_pow_eq_pow_sum, primeProduct]
  exact Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hp =>
    Nat.pow_log_le_self _ (Nat.ne_of_gt (hpos p hp)))

private lemma product_le_pow_clog (S : Finset ℕ) :
    primeProduct S ≤ 2 ^ (∑ p ∈ S, (2 : ℕ).clog p) := by
  rw [← Finset.prod_pow_eq_pow_sum, primeProduct]
  exact Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun p _ =>
    Nat.le_pow_clog (by decide) p)

private lemma multiplier_fits {P : Finset ℕ} {y H : ℕ} (hP : ∀ p ∈ P, Nat.Prime p)
    (hH : H + (∑ p ∈ y.primesLE, (2 : ℕ).clog p) ≤ ∑ p ∈ P, (2 : ℕ).log p) :
    2 ^ H * primeProduct y.primesLE ≤ primeProduct P := by
  calc
    _ ≤ 2 ^ H * 2 ^ (∑ p ∈ y.primesLE, (2 : ℕ).clog p) :=
      Nat.mul_le_mul_left _ (product_le_pow_clog _)
    _ ≤ 2 ^ (∑ p ∈ P, (2 : ℕ).log p) := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) hH
    _ ≤ _ := pow_log_product_le fun p hp => (hP p hp).pos

private def roundedQuotient (a d : ℕ) : ℕ := (a + d - 1) / d

private lemma le_roundedQuotient {a d : ℕ} (hd : 0 < d) :
    (a : ℝ) / (d : ℝ) ≤ (roundedQuotient a d : ℕ) := by
  have hmod := Nat.mod_lt (a + d - 1) hd
  have hdecomp := Nat.div_add_mod (a + d - 1) d
  have hmul : a ≤ d * roundedQuotient a d := by
    unfold roundedQuotient
    omega
  apply (div_le_iff₀ (Nat.cast_pos.mpr hd)).mpr
  simpa only [Nat.cast_mul, mul_comm] using (Nat.cast_le.mpr hmul : (a : ℝ) ≤ ↑(d * roundedQuotient a d))

private def densityWeight (Q b : ℕ) (P : Finset ℕ) (p : ℕ) : ℕ :=
  if p ∈ P then roundedQuotient (Q * (b + 1)) p - Q
  else roundedQuotient (Q * b) (p * p)

private lemma densityMajorant_le_weight {Q b : ℕ} {P : Finset ℕ} {p : ℕ}
    (hQ : 0 < Q) (hp : p ∈ b.primesLE) :
    (Q : ℝ) * densityMajorant b P p ≤ (densityWeight Q b P p : ℕ) := by
  have hpdata := Nat.mem_primesLE.mp hp
  have hpR : (0 : ℝ) < p := by exact_mod_cast hpdata.2.pos
  by_cases hmem : p ∈ P
  · rw [densityMajorant, densityWeight, if_pos hmem, if_pos hmem]
    have hround := le_roundedQuotient (a := Q * (b + 1)) hpdata.2.pos
    push_cast at hround
    have hle : (Q : ℝ) ≤ (↑(Q * (b + 1)) : ℝ) / p := by
      apply (le_div_iff₀ hpR).mpr
      push_cast
      gcongr
      exact_mod_cast (hpdata.1.trans (Nat.le_succ b))
    have hQround : Q ≤ roundedQuotient (Q * (b + 1)) p := by
      exact_mod_cast (hle.trans (le_roundedQuotient hpdata.2.pos))
    rw [Nat.cast_sub hQround]
    rw [mul_sub, ← mul_div_assoc, mul_one]
    linarith
  · rw [densityMajorant, densityWeight, if_neg hmem, if_neg hmem, ← mul_div_assoc]
    simpa only [Nat.cast_mul, pow_two] using
      (le_roundedQuotient (a := Q * b) (Nat.mul_pos hpdata.2.pos hpdata.2.pos))

private lemma block_density_budget {a b y z k m Q : ℕ} (hQ : 0 < Q)
    (hab : a ≤ b) (hk : k ≤ b) (h : Ready k y (removedIn a z))
    (hweight : ∑ p ∈ sievePrimes b y, densityWeight Q b (removedIn a z) p ≤ m * Q) :
    (residueSystem h).totalDensity (sieveIndices k y) ≤ m := by
  have hP : removedIn a z ⊆ b.primesLE := by
    intro p hp
    obtain ⟨hpa, hprime⟩ := Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1
    exact Nat.mem_primesLE.mpr ⟨hpa.trans hab, hprime⟩
  apply (block_total_density_le h hk hP).trans
  have hscale : (0 : ℝ) < Q := by exact_mod_cast hQ
  apply le_of_mul_le_mul_left _ hscale
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ p ∈ sievePrimes b y, (densityWeight Q b (removedIn a z) p : ℝ) :=
      Finset.sum_le_sum fun p hp => densityMajorant_le_weight hQ (Finset.mem_sdiff.mp hp).1
    _ ≤ (Q : ℝ) * m := by exact_mod_cast (hweight.trans_eq (Nat.mul_comm m Q))

/-- All assumptions on a block are finite integer inequalities. -/
private lemma witnesses_in_block {a b y z m H k Q : ℕ} (hQ : 0 < Q)
    (hak : a ≤ k) (hkb : k ≤ b) (hk : 3 ≤ k) (hy : 3 ≤ y) (hyz : y ≤ z)
    (hsq : 2 * b < (y + 1) * (y + 1)) (htop : b ≤ 2 * z)
    (hhalf : 2 * (b + 1) ≤ 3 * (z + 1)) (hm : 1 ≤ m)
    (hweight : ∑ p ∈ sievePrimes b y, densityWeight Q b (removedIn a z) p ≤ m * Q)
    (hfit : H + (∑ p ∈ y.primesLE, (2 : ℕ).clog p) ≤
      ∑ p ∈ removedIn a z, (2 : ℕ).log p)
    (hbits : 2 * (6 * m - 1) * ((2 : ℕ).log b + 1) + 5 * m + 2 ≤ H) :
    ∃ n : ℕ, k + 1 < n ∧ n < Nat.lcmUpto k ∧ ∀ p : ℕ, p.Prime → p ∣ n.choose k → k < p := by
  let h := block_ready hak hkb hyz hsq htop
  let J := 6 * m - 1
  have hJ : J + 1 = 6 * m := by dsimp [J]; omega
  have hodd : Odd J := by
    refine ⟨3 * m - 1, ?_⟩
    dsimp [J]
    omega
  have hlog : (2 : ℕ).log k ≤ (2 : ℕ).log b := Nat.log_mono_right hkb
  have hbudget : 2 * J * ((2 : ℕ).log k + 1) + 5 * m + 2 ≤ H := by
    apply le_trans _ hbits
    dsimp [J]
    gcongr
  have hnum := numeric_sieve_bound hm hJ hbudget
  exact witness_of_sieve_bound h hy hk
    (multiplier_fits (fun _ hp => removed_prime h hp) hfit) hodd
    (fun i _ => block_local_density_le_half hkb hsq hhalf h i)
    (block_density_budget hQ (hak.trans hkb) hkb h hweight)
    (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hnum)

private def primesAbove (a z : ℕ) : List ℕ :=
  (certificatePrimes a).filter (fun p => z < p)

private lemma primesAbove_eq (a z : ℕ) : (primesAbove a z).toFinset = a.primesLE \ z.primesLE := by
  ext p
  simp only [primesAbove, List.mem_toFinset, List.mem_filter, certificatePrimes_mem,
    decide_eq_true_eq, Finset.mem_sdiff, Nat.mem_primesLE]
  by_cases hp : p.Prime <;> simp [hp] <;> omega

private lemma sum_primesAbove (a z : ℕ) (f : ℕ → ℕ) :
    ((primesAbove a z).map f).sum = ∑ p ∈ a.primesLE \ z.primesLE, f p := by
  have hn : (primesAbove a z).Nodup := (certificatePrimes_nodup a).filter _
  rw [← List.sum_toFinset f hn, primesAbove_eq]

private lemma sum_certificatePrimes (a : ℕ) (f : ℕ → ℕ) :
    ((certificatePrimes a).map f).sum = ∑ p ∈ a.primesLE, f p := by
  rw [← List.sum_toFinset f (certificatePrimes_nodup a)]
  congr 1
  ext p
  simp [certificatePrimes_mem]

private structure BlockCertificate where
  lo : ℕ
  hi : ℕ
  smallCutoff : ℕ
  removedCutoff : ℕ
  densityBound : ℕ
  multiplierBits : ℕ

private def blockPrecision : ℕ := 2 ^ 48

private def blockWeight (row : BlockCertificate) (p : ℕ) : ℕ :=
  if row.removedCutoff < p ∧ p ≤ row.lo then
    roundedQuotient (blockPrecision * (row.hi + 1)) p - blockPrecision
  else roundedQuotient (blockPrecision * row.hi) (p * p)

private def checkBlock (row : BlockCertificate) : Bool :=
  let ⟨a, b, y, z, m, H⟩ := row
  decide (3 ≤ a ∧ a ≤ b ∧ 3 ≤ y ∧ y ≤ z ∧ 2 * b < (y + 1) * (y + 1) ∧
    b ≤ 2 * z ∧ 2 * (b + 1) ≤ 3 * (z + 1) ∧ 1 ≤ m ∧
    2 * (6 * m - 1) * ((2 : ℕ).log b + 1) + 5 * m + 2 ≤ H) &&
  decide (((primesAbove b y).map (blockWeight row)).sum ≤ m * blockPrecision) &&
  decide (H + ((certificatePrimes y).map ((2 : ℕ).clog)).sum ≤
    ((primesAbove a z).map ((2 : ℕ).log)).sum)

private lemma checkBlock_sound {row : BlockCertificate} {k : ℕ}
    (hc : checkBlock row = true) (ha : row.lo ≤ k) (hb : k ≤ row.hi) :
    ∃ n : ℕ, k + 1 < n ∧ n < Nat.lcmUpto k ∧ ∀ p : ℕ, p.Prime → p ∣ n.choose k → k < p := by
  obtain ⟨a, b, y, z, m, H⟩ := row
  simp only [checkBlock, Bool.and_eq_true, decide_eq_true_eq, sum_primesAbove,
    sum_certificatePrimes] at hc
  obtain ⟨⟨⟨h3, hab, hy, hyz, hsq, htop, hhalf, hm, hbits⟩, hw⟩, hfit⟩ := hc
  change a ≤ k at ha
  change k ≤ b at hb
  apply witnesses_in_block (show 0 < blockPrecision by decide) ha hb (h3.trans ha)
    hy hyz hsq htop hhalf hm _ hfit hbits
  refine le_trans ?_ hw
  unfold sievePrimes
  apply Finset.sum_le_sum
  intro p hp
  have hprime := (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1).2
  have hmem : p ∈ removedIn a z ↔ z < p ∧ p ≤ a := by
    simp only [removedIn, Finset.mem_sdiff, Nat.mem_primesLE, hprime, and_true]
    omega
  simpa [densityWeight, blockWeight, hmem] 

private lemma certificatePrimes_filter {a B : ℕ} (ha : a ≤ B) :
    (certificatePrimes B).filter (fun p => p ≤ a) = certificatePrimes a := by
  simp only [certificatePrimes, List.filter_filter]
  have hr : List.range (B + 1) = List.range (a + 1) ++
      List.range' (a + 1) (B - a) := by
    simp only [List.range_eq_range']
    have h := List.range'_append (s := 0) (m := a + 1) (n := B - a) (step := 1)
    simpa [show a + 1 + (B - a) = B + 1 by omega] using h.symm
  rw [hr, List.filter_append]
  have hleft : (List.range (a + 1)).filter (fun p => decide (p ≤ a) && decide p.Prime) =
      (List.range (a + 1)).filter (fun p => decide p.Prime) := by
    apply List.filter_congr
    intro p hp
    have hle : p ≤ a := Nat.le_of_lt_succ (List.mem_range.mp hp)
    simp [hle]
  rw [hleft]
  suffices hnil : (List.range' (a + 1) (B - a)).filter
      (fun p => decide (p ≤ a) && decide p.Prime) = [] by simp [hnil]
  apply List.filter_eq_nil_iff.mpr
  intro p hp
  obtain ⟨i, hi, he⟩ := List.mem_range'.mp hp
  have hnot : ¬p ≤ a := by omega
  simp [hnot]

private def sumFilteredNat (xs : List ℕ) (keep : ℕ → Bool) (f : ℕ → ℕ) : ℕ :=
  xs.foldl (fun total p => if keep p then total + f p else total) 0

private lemma sumFilteredNat_eq (xs : List ℕ) (keep : ℕ → Bool) (f : ℕ → ℕ) :
    sumFilteredNat xs keep f = ((xs.filter keep).map f).sum := by
  rw [List.sum_eq_foldl_nat, List.foldl_map, List.foldl_filter]
  rfl

private def sumPrimeInterval (lo hi : ℕ) (f : ℕ → ℕ) : ℕ → List ℕ → ℕ
  | acc, [] => acc
  | acc, p :: rest =>
    if hi < p then acc
    else sumPrimeInterval lo hi f (if lo ≤ p then acc + f p else acc) rest

private lemma sumPrimeInterval_eq {xs : List ℕ} (hsorted : xs.Pairwise (· ≤ ·))
    (lo hi : ℕ) (f : ℕ → ℕ) (acc : ℕ) :
    sumPrimeInterval lo hi f acc xs =
      xs.foldl (fun total p => if lo ≤ p ∧ p ≤ hi then total + f p else total) acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨hall, hrest⟩ := List.pairwise_cons.mp hsorted
    by_cases hp : hi < p
    · rw [sumPrimeInterval, if_pos hp]
      simp only [List.foldl_cons, not_le.mpr hp, and_false, if_false]
      have hfilter : rest.filter (fun q => decide (lo ≤ q ∧ q ≤ hi)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro q hq
        have hqnot : ¬q ≤ hi := not_le.mpr (hp.trans_le (hall q hq))
        simp [hqnot]
      have heq : (fun total q => if lo ≤ q ∧ q ≤ hi then total + f q else total) =
          (fun total q => if decide (lo ≤ q ∧ q ≤ hi) then total + f q else total) := by
        funext total q
        simp
      rw [heq, ← List.foldl_filter, hfilter]
      rfl
    · rw [sumPrimeInterval, if_neg hp, ih hrest]
      simp [not_lt.mp hp]

private def checkBlockWithPrimes (primes : List ℕ) (B : ℕ) (row : BlockCertificate) : Bool :=
  let ⟨a, b, y, z, m, H⟩ := row
  decide (a ≤ B ∧ b ≤ B ∧ y ≤ B) &&
  decide (3 ≤ a ∧ a ≤ b ∧ 3 ≤ y ∧ y ≤ z ∧ 2 * b < (y + 1) * (y + 1) ∧
    b ≤ 2 * z ∧ 2 * (b + 1) ≤ 3 * (z + 1) ∧ 1 ≤ m ∧
    2 * (6 * m - 1) * ((2 : ℕ).log b + 1) + 5 * m + 2 ≤ H) &&
  decide (sumFilteredNat primes (fun p => decide (y < p) && decide (p ≤ b)) (blockWeight row) ≤ m * blockPrecision) &&
  decide (H + sumFilteredNat primes (fun p => decide (p ≤ y)) ((2 : ℕ).clog) ≤ sumFilteredNat primes (fun p => decide (z < p) && decide (p ≤ a)) ((2 : ℕ).log))

private lemma sumPrimeInterval_eq_filtered (xs : List ℕ) (hsorted : xs.Pairwise (· ≤ ·))
    (lo hi : ℕ) (f : ℕ → ℕ) :
    sumPrimeInterval lo hi f 0 xs =
      sumFilteredNat xs (fun p => decide (lo ≤ p) && decide (p ≤ hi)) f := by
  rw [sumPrimeInterval_eq hsorted]
  unfold sumFilteredNat
  congr 1
  funext n p
  by_cases hp : lo ≤ p <;> by_cases hq : p ≤ hi <;> simp [hp, hq]

private def checkBlockWithSortedPrimes (primes : List ℕ) (B : ℕ)
    (row : BlockCertificate) : Bool :=
  let ⟨a, b, y, z, m, H⟩ := row
  decide (a ≤ B ∧ b ≤ B ∧ y ≤ B) &&
  decide (3 ≤ a ∧ a ≤ b ∧ 3 ≤ y ∧ y ≤ z ∧ 2 * b < (y + 1) * (y + 1) ∧
    b ≤ 2 * z ∧ 2 * (b + 1) ≤ 3 * (z + 1) ∧ 1 ≤ m ∧
    2 * (6 * m - 1) * ((2 : ℕ).log b + 1) + 5 * m + 2 ≤ H) &&
  decide (sumPrimeInterval (y + 1) b (blockWeight row) 0 primes ≤ m * blockPrecision) &&
  decide (H + sumPrimeInterval 0 y ((2 : ℕ).clog) 0 primes ≤
    sumPrimeInterval (z + 1) a ((2 : ℕ).log) 0 primes)

private lemma checkBlockWithSortedPrimes_eq (primes : List ℕ) (B : ℕ)
    (hsorted : primes.Pairwise (· ≤ ·)) (row : BlockCertificate) :
    checkBlockWithSortedPrimes primes B row = checkBlockWithPrimes primes B row := by
  obtain ⟨a, b, y, z, m, H⟩ := row
  simp only [checkBlockWithSortedPrimes, checkBlockWithPrimes, sumPrimeInterval_eq_filtered _ hsorted,
    Nat.succ_le_iff, Nat.zero_le, decide_true, Bool.true_and]

private lemma certificatePrimes_sorted (B : ℕ) :
    (certificatePrimes B).Pairwise (· ≤ ·) := List.pairwise_le_range.filter _

private lemma checkBlockWithPrimes_sound {B : ℕ} {row : BlockCertificate}
    (h : checkBlockWithPrimes (certificatePrimes B) B row = true) : checkBlock row = true := by
  obtain ⟨a, b, y, z, m, H⟩ := row
  simp only [checkBlockWithPrimes, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨ha, hb, hy⟩, hs⟩, hw⟩, hf⟩ := h
  rw [sumFilteredNat_eq, ← List.filter_filter, certificatePrimes_filter hb, ← primesAbove] at hw
  rw [sumFilteredNat_eq, sumFilteredNat_eq, ← List.filter_filter,
    certificatePrimes_filter hy, certificatePrimes_filter ha, ← primesAbove] at hf
  simpa only [checkBlock, Bool.and_eq_true, decide_eq_true_eq] using And.intro (And.intro hs hw) hf

private def checkBlocks (primes : List ℕ) (B finish : ℕ) : ℕ → List BlockCertificate → Bool
  | start, [] => decide (finish ≤ start)
  | start, row :: tail => decide (row.lo = start) && decide (start ≤ row.hi) &&
      checkBlockWithPrimes primes B row && checkBlocks primes B finish (row.hi + 1) tail

private lemma checkBlocks_sound {B finish start k : ℕ} {rows : List BlockCertificate}
    (h : checkBlocks (certificatePrimes B) B finish start rows = true)
    (hstart : start ≤ k) (hfinish : k < finish) :
    ∃ n : ℕ, k + 1 < n ∧ n < Nat.lcmUpto k ∧ ∀ p : ℕ, p.Prime → p ∣ n.choose k → k < p := by
  induction rows generalizing start with
  | nil => simp [checkBlocks] at h; omega
  | cons row rows ih =>
      simp only [checkBlocks, Bool.and_eq_true, decide_eq_true_eq] at h
      by_cases hrow : k ≤ row.hi
      · exact checkBlock_sound (checkBlockWithPrimes_sound h.1.2) (h.1.1.1 ▸ hstart) hrow
      · exact ih h.2 (by omega)

private lemma exp_one_div_five_le_exp_neg_three_fifths :
    Real.exp 1 / 5 ≤ Real.exp (-(3 / 5 : ℝ)) := by
  apply le_of_pow_le_pow_left₀ (n := 5) (by decide) (by positivity : 0 ≤ Real.exp (-(3 / 5 : ℝ)))
  rw [div_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
  norm_num
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 3125)).mpr
  have heq : (5 : ℝ) = -3 + 8 := by norm_num
  rw [heq, Real.exp_add]
  have hexp8 : Real.exp 8 ≤ (3125 : ℝ) := by
    rw [show (8 : ℝ) = (8 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    calc
      _ ≤ (2.72 : ℝ) ^ 8 := pow_le_pow_left₀ (Real.exp_nonneg _) (by linarith [Real.exp_one_lt_d9]) _
      _ ≤ _ := by norm_num
  exact mul_le_mul_of_nonneg_left hexp8 (Real.exp_nonneg _)

private lemma factorial_tail_five {M : ℝ} (hM : 0 ≤ M) {N : ℕ} (hN : 1 ≤ N)
    (hdeg : 5 * M ≤ N) : M ^ N / (N.factorial : ℝ) ≤ Real.exp (-3 * M) := by
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hbasepos : (0 : ℝ) < (N : ℝ) / Real.exp 1 := by positivity
  have hsqrt : 1 ≤ Real.sqrt (2 * Real.pi * N) := by
    have hp : 1 ≤ 2 * Real.pi * N := by nlinarith [Real.pi_gt_three]
    simpa using Real.sqrt_le_sqrt hp
  have hfact : ((N : ℝ) / Real.exp 1) ^ N ≤ N.factorial := by
    exact (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hsqrt (pow_nonneg hbasepos.le N) :
      ((N : ℝ) / Real.exp 1) ^ N ≤ Real.sqrt (2 * Real.pi * N) * ((N : ℝ) / Real.exp 1) ^ N).trans
      (Stirling.le_factorial_stirling N)
  have hr : M / ((N : ℝ) / Real.exp 1) ≤ Real.exp 1 / 5 := by
    apply (div_le_iff₀ hbasepos).mpr
    calc
      _ ≤ (N : ℝ) / 5 := by linarith
      _ = _ := by field_simp
  calc
    _ ≤ M ^ N / ((N : ℝ) / Real.exp 1) ^ N :=
      div_le_div_of_nonneg_left (pow_nonneg hM _) (pow_pos hbasepos _) hfact
    _ = (M / ((N : ℝ) / Real.exp 1)) ^ N := (div_pow ..).symm
    _ ≤ Real.exp (-(3 / 5 : ℝ)) ^ N := pow_le_pow_left₀ (div_nonneg hM hbasepos.le)
      (hr.trans exp_one_div_five_le_exp_neg_three_fifths) _
    _ ≤ Real.exp (-3 * M) := by
      rw [← Real.exp_nat_mul]
      exact Real.exp_le_exp.mpr (by linarith)

private lemma witness_of_log_budget {T J : ℕ} {M : ℝ}
    (h : Ready k y P) (hy : 3 ≤ y) (hk : 3 ≤ k)
    (hT : T * primeProduct y.primesLE ≤ primeProduct P) (hTpos : 0 < T)
    (hJ : Odd J) (hdegree : 5 * M ≤ ((J + 1 : ℕ) : ℝ)) (hM1 : 1 ≤ M)
    (hhalf : ∀ i ∈ sieveIndices k y, (residueSystem h).density i ≤ 1 / 2)
    (hM : (residueSystem h).totalDensity (sieveIndices k y) ≤ M)
    (hlog : ((2 * J : ℕ) : ℝ) * Real.log k + 3 * M + Real.log 2 ≤ Real.log T) :
    ∃ n : ℕ, k + 1 < n ∧ n < Nat.lcmUpto k ∧ ∀ p : ℕ, p.Prime → p ∣ n.choose k → k < p := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hTR : (0 : ℝ) < T := by exact_mod_cast hTpos
  apply witness_of_sieve_bound h hy hk hT hJ hhalf hM
  have hr := factorial_tail_five (show 0 ≤ M by linarith) (show 1 ≤ J + 1 by omega) hdegree
  have hE : Real.exp (3 * M) * ((k : ℝ) ^ (2 * J) * 2) ≤ T := by
    have h := (Real.le_log_iff_exp_le hTR).mp hlog
    rw [Real.exp_add, Real.exp_add, Real.exp_nat_mul, Real.exp_log hkR,
      Real.exp_log (by norm_num : (0 : ℝ) < 2)] at h
    simpa only [mul_assoc, mul_left_comm, mul_comm] using h
  have hsmall : Real.exp (2 * M) * Real.exp (-3 * M) < 1 / 2 := by
    rw [← Real.exp_add, show 2 * M + -3 * M = -M by ring, Real.exp_neg]
    have he : (2 : ℝ) < Real.exp M := Real.exp_one_gt_two.trans_le (Real.exp_le_exp.mpr hM1)
    rw [inv_lt_comm₀ (Real.exp_pos _) (by norm_num : (0 : ℝ) < 1 / 2)]
    simpa using he
  refine lt_of_mul_lt_mul_right (a := Real.exp (2 * M)) ?_ (Real.exp_nonneg _)
  rw [add_mul, mul_assoc, ← Real.exp_add, show M + 2 * M = 3 * M by ring,
    mul_assoc, mul_assoc, ← Real.exp_add, show -2 * M + 2 * M = 0 by ring,
    Real.exp_zero, mul_one]
  have htail : M ^ (J + 1) / ↑(J + 1).factorial * Real.exp (2 * M) < 1 / 2 := by
    calc
      _ ≤ Real.exp (-3 * M) * Real.exp (2 * M) := mul_le_mul_of_nonneg_right hr (Real.exp_nonneg _)
      _ < _ := by simpa only [mul_comm] using hsmall
  have htailT := mul_lt_mul_of_pos_left htail hTR
  linarith only [hE, htailT]

private lemma log_primeProduct {S : Finset ℕ} (hp : ∀ p ∈ S, p.Prime) :
    Real.log (primeProduct S : ℝ) = ∑ p ∈ S, Real.log p := by
  rw [primeProduct, Nat.cast_prod, Real.log_prod]
  intro p hmem
  exact Nat.cast_ne_zero.mpr (hp p hmem).ne_zero

private lemma log_removedIn {a z : ℕ} (hz : z ≤ a) :
    Real.log (primeProduct (removedIn a z) : ℝ) = Chebyshev.theta a - Chebyshev.theta z := by
  have hsub : z.primesLE ⊆ a.primesLE := by
    intro p hp
    obtain ⟨hple, hprime⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨hple.trans hz, hprime⟩
  unfold removedIn
  rw [log_primeProduct (fun _ hp => (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1).2),
    Chebyshev.theta_eq_sum_primesLE_log, Chebyshev.theta_eq_sum_primesLE_log, eq_sub_iff_add_eq]
  exact Finset.sum_sdiff hsub

private lemma inv_sq_sum_le {y b : ℕ} (hy : 0 < y) (hb : y ≤ b) :
    (∑ n ∈ Finset.Ioc y b, ((n : ℝ) ^ 2)⁻¹) ≤ (y : ℝ)⁻¹ := by
  have htel : (∑ n ∈ Finset.Ioc y b, ((n : ℝ) ^ 2)⁻¹) ≤ (y : ℝ)⁻¹ - (b : ℝ)⁻¹ := by
    induction b, hb using Nat.le_induction with
    | base => simp
    | succ b hb ih =>
      rw [Finset.sum_Ioc_succ_top hb]
      have hbpos : (0 : ℝ) < b := by exact_mod_cast hy.trans_le hb
      have hstep : (((b + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ (b : ℝ)⁻¹ - ((b + 1 : ℕ) : ℝ)⁻¹ := by
        push_cast
        field_simp
        nlinarith
      push_cast at hstep ⊢
      linarith
  exact htel.trans (sub_le_self _ (by positivity))

private lemma retained_mass_le {b y : ℕ} (hy : 0 < y) (hby : y ≤ b) (P : Finset ℕ) :
    (∑ p ∈ (sievePrimes b y \ P), (b : ℝ) / (p : ℝ) ^ 2) ≤ (b : ℝ) / y := by
  have hsubset : sievePrimes b y \ P ⊆ Finset.Ioc y b := by
    intro p hp
    obtain ⟨hpb, hpy⟩ := Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hp).1
    obtain ⟨hpb, hprime⟩ := Nat.mem_primesLE.mp hpb
    exact Finset.mem_Ioc.mpr ⟨lt_of_not_ge (fun h => hpy (Nat.mem_primesLE.mpr ⟨h, hprime⟩)), hpb⟩
  simp_rw [div_eq_mul_inv, ← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun _ _ _ => by positivity)).trans
    (inv_sq_sum_le hy hby)

private lemma card_removed_log_le {a z : ℕ} (hz : z ≤ a) (hzpos : 0 < z) :
    (#(removedIn a z) : ℝ) * Real.log z ≤ Chebyshev.theta a - Chebyshev.theta z := by
  rw [← log_removedIn hz]
  unfold removedIn
  rw [log_primeProduct (fun _ hp => (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1).2)]
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro p hp
  have hdata := Finset.mem_sdiff.mp hp
  have hprime := (Nat.mem_primesLE.mp hdata.1).2
  have hzp : z ≤ p := by
    by_contra! h
    exact hdata.2 (Nat.mem_primesLE.mpr ⟨h.le, hprime⟩)
  exact Real.log_le_log (by exact_mod_cast hzpos) (by exact_mod_cast hzp)

private lemma block_total_density_le_separated {b : ℕ} (h : Ready k y P) (hk : k ≤ b)
    (hy : 0 < y) (hyb : y ≤ b) {U : ℝ}
    (hU : ∀ p ∈ P, ((b : ℝ) + 1) / p - 1 ≤ U) :
    (residueSystem h).totalDensity (sieveIndices k y) ≤ (b : ℝ) / y + (#P : ℝ) * U := by
  have hsub : P ⊆ sievePrimes b y := by
    intro p hp
    obtain ⟨hpk, hpy⟩ := Finset.mem_sdiff.mp (h.removed_active hp)
    obtain ⟨hle, hprime⟩ := Nat.mem_primesLE.mp hpk
    exact Finset.mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨hle.trans hk, hprime⟩, hpy⟩
  apply (block_total_density_le h hk (fun _ hp => (Finset.mem_sdiff.mp (hsub hp)).1)).trans
  have hsplit := Finset.sum_sdiff (f := densityMajorant b P) hsub
  rw [← hsplit]
  apply add_le_add
  · refine le_trans ?_ (retained_mass_le hy hyb P)
    apply Finset.sum_le_sum
    intro p hp
    rw [densityMajorant, if_neg (Finset.mem_sdiff.mp hp).2]
  · rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro p hp
    rw [densityMajorant, if_pos hp]
    exact hU p hp

private lemma log_multiplier_budget {a z y T : ℕ} (hz : z ≤ a)
    (hT : 0 < T)
    (hlog : Real.log T + Chebyshev.theta y ≤ Chebyshev.theta a - Chebyshev.theta z) :
    T * primeProduct y.primesLE ≤ primeProduct (removedIn a z) := by
  have hy := smallProduct_pos y
  have hd := primeProduct_pos (P := removedIn a z) fun _ hp =>
    (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1).2
  have hTp : (0 : ℝ) < T := by exact_mod_cast hT
  have hyR : (0 : ℝ) < primeProduct y.primesLE := by exact_mod_cast hy
  have hdR : (0 : ℝ) < primeProduct (removedIn a z) := by exact_mod_cast hd
  have hC := log_primeProduct (S := y.primesLE) (fun _ hp => (Nat.mem_primesLE.mp hp).2)
  rw [← Chebyshev.theta_eq_sum_primesLE_log] at hC
  rw [← log_removedIn hz, ← hC, ← Real.log_mul hTp.ne' hyR.ne'] at hlog
  have hfit := (Real.log_le_log_iff (mul_pos hTp hyR) hdR).mp hlog
  exact_mod_cast hfit

private lemma large_parameters {k : ℕ} (hk : 4000000 ≤ k) :
    let y := k / 192
    let z := 31 * k / 32
    3 ≤ y ∧ y ≤ z ∧ z ≤ k ∧ 2 * k < (y + 1) * (y + 1) ∧
      k ≤ 2 * z ∧ 2 * (k + 1) ≤ 3 * (z + 1) := by
  let y := k / 192
  let z := 31 * k / 32
  have hylo : 192 * (y + 1) > k := by dsimp [y]; omega
  have hybig : 2 * 192 ≤ y + 1 := by dsimp [y]; omega
  have hmul : 2 * 192 * (y + 1) ≤ (y + 1) * (y + 1) :=
    Nat.mul_le_mul_right _ hybig
  change 3 ≤ y ∧ y ≤ z ∧ z ≤ k ∧ 2 * k < (y + 1) * (y + 1) ∧
    k ≤ 2 * z ∧ 2 * (k + 1) ≤ 3 * (z + 1)
  exact ⟨by dsimp [y]; omega, by dsimp [y, z]; omega, by dsimp [z]; omega,
    (show 2 * k < 2 * 192 * (y + 1) by omega).trans_le hmul,
    by dsimp [z]; omega, by dsimp [z]; omega⟩

private lemma odd_degree_from_density {M : ℝ} (hM : 0 ≤ M) :
    ∃ J : ℕ, Odd J ∧ 5 * M ≤ ((J + 1 : ℕ) : ℝ) ∧ (J : ℝ) ≤ 5 * M + 2 := by
  let d : ℕ := ⌈(5 * M - 1) / 2⌉₊
  refine ⟨2 * d + 1, ⟨d, rfl⟩, ?_, ?_⟩
  · have hceil := Nat.le_ceil ((5 * M - 1) / 2)
    push_cast
    linarith
  · by_cases h : 0 ≤ (5 * M - 1) / 2
    · have hceil := Nat.ceil_lt_add_one h
      push_cast
      linarith
    · have hd : d = 0 := by
        apply Nat.le_zero.mp
        apply Nat.ceil_le.mpr
        simpa only [Nat.cast_zero] using le_of_not_ge h
      simp [hd]
      linarith

private lemma lower_cutoff_log {k : ℕ} (hk : 4000000 ≤ k) :
    (15 : ℝ) < Real.log (31 * k / 32 : ℕ) := by
  have hN : (3875000 : ℕ) ≤ 31 * k / 32 := by omega
  apply (Real.lt_log_iff_exp_lt (by exact_mod_cast (show 0 < 31 * k / 32 by omega))).2
  calc
    Real.exp 15 = (Real.exp 1) ^ (15 : ℕ) := by
      simpa using Real.exp_nat_mul 1 15
    _ ≤ (2.72 : ℝ) ^ (15 : ℕ) :=
      pow_le_pow_left₀ (Real.exp_nonneg _) (by linarith [Real.exp_one_lt_d9]) _
    _ < 3875000 := by norm_num
    _ ≤ (31 * k / 32 : ℕ) := by exact_mod_cast hN

private lemma theta_window_from_explicit
    (hθ : ∀ x : ℝ, 3594641 ≤ x → |Chebyshev.theta x - x| ≤ (1 / 5) * x / Real.log x ^ 2)
    {k : ℕ} (hk : 4000000 ≤ k) :
    let z := 31 * k / 32
    (0.0294 : ℝ) * k ≤ Chebyshev.theta k - Chebyshev.theta z ∧
      Chebyshev.theta k - Chebyshev.theta z ≤ (0.0331 : ℝ) * k := by
  let z := 31 * k / 32
  change 0.0294 * (k : ℝ) ≤ Chebyshev.theta k - Chebyshev.theta z ∧
    Chebyshev.theta k - Chebyshev.theta z ≤ 0.0331 * (k : ℝ)
  have hzN : 3875000 ≤ z := by dsimp [z]; omega
  have hzkN : z ≤ k := by dsimp [z]; omega
  have hlogZ : 15 < Real.log (z : ℝ) := lower_cutoff_log hk
  have hlogK : 15 < Real.log (k : ℝ) := hlogZ.trans_le
    (Real.log_le_log (by exact_mod_cast (show 0 < z by omega)) (by exact_mod_cast hzkN))
  have hθbound (x : ℝ) (hx : 3594641 ≤ x) (hl : 15 < Real.log x) :
      |Chebyshev.theta x - x| ≤ x / 1125 := by
    apply (hθ x hx).trans
    calc
      _ ≤ (1 / 5) * x / 225 :=
        div_le_div_of_nonneg_left (by linarith) (by norm_num) (by nlinarith)
      _ = _ := by ring
  have hθz := abs_le.mp (hθbound z (by exact_mod_cast (show 3594641 ≤ z by omega)) hlogZ)
  have hθk := abs_le.mp (hθbound k (by exact_mod_cast (show 3594641 ≤ k by omega)) hlogK)
  have hzlowerN : 31 * k ≤ 32 * z + 31 := by dsimp [z]; omega
  have hzupperN : 32 * z ≤ 31 * k := by dsimp [z]; omega
  have hzlower : 31 * (k : ℝ) ≤ 32 * (z : ℝ) + 31 := by exact_mod_cast hzlowerN
  have hzupper : 32 * (z : ℝ) ≤ 31 * (k : ℝ) := by exact_mod_cast hzupperN
  have hkR : (4000000 : ℝ) ≤ k := by exact_mod_cast hk
  constructor <;> linarith

private lemma log_ratio_bounds {k : ℕ} (hk : 4000000 ≤ k) :
    (15 : ℝ) < Real.log k ∧ Real.log (k : ℝ) / k ≤ 1 / 250000 := by
  have hkR : (4000000 : ℝ) ≤ k := by exact_mod_cast hk
  have hlog : 15 < Real.log (k : ℝ) := by
    have hz : 31 * k / 32 ≤ k := by omega
    exact (lower_cutoff_log hk).trans_le
      (Real.log_le_log (by exact_mod_cast (show 0 < 31 * k / 32 by omega)) (by exact_mod_cast hz))
  refine ⟨hlog, ?_⟩
  have hbase : Real.log (4000000 : ℝ) ≤ 16 := by
    apply (Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 4000000)).2
    rw [show (16 : ℝ) = (16 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    calc
      _ ≤ (2.7 : ℝ) ^ (16 : ℕ) := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
  have hm : Real.log (k : ℝ) / k ≤ Real.log (4000000 : ℝ) / 4000000 :=
    Real.log_div_self_antitoneOn (show Real.exp 1 ≤ 4000000 by linarith [Real.exp_one_lt_three])
      (show Real.exp 1 ≤ k by linarith [Real.exp_one_lt_three]) hkR
  exact hm.trans (by linarith)

private lemma cutoff_log_ratio {k : ℕ} (hk : 4000000 ≤ k) :
    (0.997 : ℝ) * Real.log k ≤ Real.log (31 * k / 32 : ℕ) := by
  have hkR : (4000000 : ℝ) ≤ k := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < k := by linarith
  let z := 31 * k / 32
  change _ ≤ Real.log (z : ℝ)
  have hzN : 31 * k ≤ 32 * z + 31 := by dsimp [z]; omega
  have hzR : 31 * (k : ℝ) ≤ 32 * (z : ℝ) + 31 := by exact_mod_cast hzN
  have hcut : (0.966 : ℝ) * k ≤ z := by linarith
  have hconst : -(0.04 : ℝ) ≤ Real.log 0.966 := by
    apply (Real.le_log_iff_exp_le (by norm_num)).2
    rw [Real.exp_neg]
    apply (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).2
    nlinarith only [Real.add_one_le_exp (0.04 : ℝ)]
  have hlog := Real.log_le_log (mul_pos (by norm_num : (0 : ℝ) < 0.966) hkpos) hcut
  rw [Real.log_mul (by norm_num) hkpos.ne'] at hlog
  have hl := (log_ratio_bounds hk).1
  linarith

private lemma infinite_density_budget {k : ℕ} (hk : 4000000 ≤ k)
    (hw : Chebyshev.theta k - Chebyshev.theta (31 * k / 32 : ℕ) ≤ (0.0349 : ℝ) * k)
    (h : Ready k (k / 192) (removedIn k (31 * k / 32))) :
    (residueSystem h).totalDensity (sieveIndices k (k / 192)) ≤
      (0.00191 : ℝ) * k / Real.log k := by
  let y := k / 192
  let z := 31 * k / 32
  let P := removedIn k z
  have hkR : (4000000 : ℝ) ≤ k := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < k := by linarith
  obtain ⟨hlog, hratio⟩ := log_ratio_bounds hk
  have hlogpos : 0 < Real.log (k : ℝ) := by linarith
  have hzpos : 0 < z := by dsimp [z]; omega
  have hzy : z ≤ k := by dsimp [z]; omega
  have hypos : 0 < y := by dsimp [y]; omega
  have hyk : y ≤ k := by dsimp [y]; omega
  have hyR : (0 : ℝ) < y := by exact_mod_cast hypos
  have hzN : 31 * k ≤ 32 * z + 31 := by dsimp [z]; omega
  have hzR : 31 * (k : ℝ) ≤ 32 * (z : ℝ) + 31 := by exact_mod_cast hzN
  have hyN : k ≤ 192 * y + 191 := by dsimp [y]; omega
  have hyRN : (k : ℝ) ≤ 192 * (y : ℝ) + 191 := by exact_mod_cast hyN
  have hym : (191 : ℝ) ≤ y := by exact_mod_cast (show 191 ≤ y by dsimp [y]; omega)
  have hret : (k : ℝ) / y ≤ 193 := (div_le_iff₀ hyR).mpr (by linarith)
  have htop : ∀ p ∈ P, ((k : ℝ) + 1) / p - 1 ≤ 0.0323 := by
    intro p hp
    have hpdata := Finset.mem_sdiff.mp hp
    have hprime := (Nat.mem_primesLE.mp hpdata.1).2
    have hzp : z < p := lt_of_not_ge fun hle =>
      hpdata.2 (Nat.mem_primesLE.mpr ⟨hle,hprime⟩)
    have hpR : (0 : ℝ) < p := by exact_mod_cast hprime.pos
    have hzpR : (z : ℝ) ≤ p := by exact_mod_cast hzp.le
    have hdiv : ((k : ℝ) + 1) / p ≤ 1.0323 := (div_le_iff₀ hpR).mpr (by linarith)
    linarith
  have hcardlog := (card_removed_log_le hzy hzpos).trans hw
  have hcomparison : 0.997 * Real.log (k : ℝ) ≤ Real.log (z : ℝ) := cutoff_log_ratio hk
  have hun : (0 : ℝ) ≤ #P := by positivity
  have hcard : (#P : ℝ) ≤ 0.0351 * k / Real.log k := by
    apply (le_div_iff₀ hlogpos).mpr
    have hmul := mul_le_mul_of_nonneg_left hcomparison hun
    nlinarith only [hmul, hcardlog, show 0 ≤ (k : ℝ) by positivity]
  have hsum := block_total_density_le_separated h (le_refl k) hypos hyk htop
  have hratio' : Real.log (k : ℝ) ≤ k / 250000 := by
    have hmul := (div_le_iff₀ hkpos).mp hratio
    linarith
  have h193 : (193 : ℝ) ≤ 0.000772 * k / Real.log k := by
    apply (le_div_iff₀ hlogpos).mpr
    linarith
  have hremoved := mul_le_mul_of_nonneg_right hcard (by norm_num : (0 : ℝ) ≤ 0.0323)
  have hpositive : (0 : ℝ) ≤ (k : ℝ) / Real.log k := div_nonneg hkpos.le hlogpos.le
  calc
    _ ≤ (k : ℝ) / y + (#P : ℝ) * 0.0323 := hsum
    _ ≤ _ := by
      have hret' := hret.trans h193
      have hretNorm : (k : ℝ) / y ≤ 0.000772 * ((k : ℝ) / Real.log k) := by
        simpa only [mul_div_assoc] using hret'
      have hremovedNorm : (#P : ℝ) * 0.0323 ≤ 0.00113373 * ((k : ℝ) / Real.log k) := by
        convert hremoved using 1 <;> first | rfl | ring
      rw [mul_div_assoc]
      linarith only [hretNorm, hremovedNorm, hpositive]

/-- Effective infinite-range step using the prime weight in a single short interval. -/
private lemma witness_infinite_of_theta_window
    (k : ℕ) (hk : 4000000 ≤ k)
    (hwindow : (0.0276 : ℝ) * k ≤ Chebyshev.theta k - Chebyshev.theta (31 * k / 32 : ℕ))
    (hwindowUpper : Chebyshev.theta k - Chebyshev.theta (31 * k / 32 : ℕ) ≤ (0.0349 : ℝ) * k) :
    ∃ n : ℕ, k + 1 < n ∧ n < Nat.lcmUpto k ∧ ∀ p : ℕ, p.Prime → p ∣ n.choose k → k < p := by
  let y := k / 192
  let z := 31 * k / 32
  let M : ℝ := 0.00191 * k / Real.log k
  let q : ℝ := Real.exp (0.0202 * k)
  let T : ℕ := ⌊q⌋₊
  have hkR : (4000000 : ℝ) ≤ k := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < k := by linarith
  obtain ⟨hlog, hratio⟩ := log_ratio_bounds hk
  have hlogpos : (0 : ℝ) < Real.log k := by linarith
  have hlogub : Real.log (k : ℝ) ≤ k / 250000 := by
    have hm := (div_le_iff₀ hkpos).mp hratio
    linarith
  have hmone : 1 ≤ M := by
    dsimp [M]
    apply (le_div_iff₀ hlogpos).mpr
    linarith
  have hmub : M ≤ (0.00191 / 15 : ℝ) * k := by
    dsimp [M]
    calc
      _ ≤ 0.00191 * (k : ℝ) / 15 :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
      _ = _ := by ring
  obtain ⟨hy, hyz, hz, hsq, htop, hhalf⟩ := large_parameters hk
  let h : Ready k y (removedIn k z) :=
    block_ready (le_refl k) (le_refl k) hyz hsq htop
  have hyN : 192 * y ≤ k := by dsimp [y]; omega
  have hyR : 192 * (y : ℝ) ≤ k := by exact_mod_cast hyN
  have hlogFour : Real.log (4 : ℝ) ≤ 1.387 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  have hsmall : Chebyshev.theta y ≤ 0.00723 * (k : ℝ) := by
    calc
      _ ≤ Real.log 4 * (y : ℝ) := Chebyshev.theta_le_log4_mul_x (by positivity)
      _ ≤ 1.387 * (y : ℝ) := mul_le_mul_of_nonneg_right hlogFour (by positivity)
      _ ≤ _ := by linarith
  have hq2 : (2 : ℝ) ≤ q := by
    have hn : (1 : ℝ) ≤ 0.0202 * (k : ℝ) := by linarith
    exact Real.exp_one_gt_two.le.trans (Real.exp_le_exp.mpr hn)
  have hTpos : 0 < T := Nat.floor_pos.mpr (by linarith)
  have hTR : (0 : ℝ) < T := Nat.cast_pos.mpr hTpos
  have hTupper : (T : ℝ) ≤ q := Nat.floor_le (by linarith)
  have hTlower : q / 2 ≤ (T : ℝ) := by
    have hl := Nat.lt_floor_add_one q
    change q < (T : ℝ) + 1 at hl
    linarith
  have hlogUpper : Real.log (T : ℝ) ≤ 0.0202 * k := by
    have hn := Real.log_le_log hTR hTupper
    simpa [q, Real.log_exp] using hn
  have hlogTwo : Real.log (2 : ℝ) ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hlogLower : 0.0201 * (k : ℝ) ≤ Real.log T := by
    have hn := Real.log_le_log (by dsimp [q]; positivity : 0 < q / 2) hTlower
    rw [Real.log_div (by dsimp [q]; positivity) (by norm_num)] at hn
    simp only [q, Real.log_exp] at hn
    linarith
  have hTfit := log_multiplier_budget hz hTpos
    (show Real.log (T : ℝ) + Chebyshev.theta y ≤ Chebyshev.theta k - Chebyshev.theta z by
      change 0.0276 * (k : ℝ) ≤ Chebyshev.theta k - Chebyshev.theta z at hwindow
      linarith)
  obtain ⟨J, hodd, hdegree, hJ⟩ := odd_degree_from_density (show 0 ≤ M by linarith)
  apply witness_of_log_budget h hy (by omega) hTfit hTpos hodd hdegree hmone
    (fun i _ => block_local_density_le_half (le_refl k) hsq hhalf h i)
    (infinite_density_budget hk hwindowUpper h)
  have hMlog : M * Real.log (k : ℝ) = 0.00191 * k :=
    div_mul_cancel₀ _ hlogpos.ne'
  have hmul := mul_le_mul_of_nonneg_right hJ hlogpos.le
  have hdiscrepancy : ((2 * J : ℕ) : ℝ) * Real.log k ≤ 0.0191 * k + 4 * Real.log k := by
    push_cast
    nlinarith only [hmul, hMlog]
  linarith only [hdiscrepancy, hlogub, hlogTwo, hmub, hlogLower, hkR]

private lemma prime_power_correction {x : ℝ} (hx : 100000000 ≤ x) :
    Chebyshev.psi x - Chebyshev.theta x ≤ 0.004 * x := by
  have hxpos : 0 < x := by linarith
  have hExp2 : Real.exp 2 ≤ (100000000 : ℝ) := by
    rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    have h := pow_le_pow_left₀ (Real.exp_nonneg 1) Real.exp_one_lt_three.le 2
    norm_num at h ⊢
    linarith
  have hlog8 : Real.log (100000000 : ℝ) ≤ 20 := by
    apply (Real.log_le_iff_le_exp (by norm_num)).2
    rw [show (20 : ℝ) = (20 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    exact (show (100000000 : ℝ) ≤ (2.7 : ℝ) ^ (20 : ℕ) by norm_num).trans
      (pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _)
  have hs8 : Real.sqrt (100000000 : ℝ) = 10000 := by norm_num
  have hratio := Real.log_div_sqrt_antitoneOn
    (show Real.exp 2 ≤ 100000000 from hExp2) (show Real.exp 2 ≤ x from hExp2.trans hx) hx
  change Real.log x / Real.sqrt x ≤ Real.log 100000000 / Real.sqrt 100000000 at hratio
  rw [hs8] at hratio
  have hlog : Real.log x ≤ 0.002 * Real.sqrt x := by
    apply (div_le_iff₀ (Real.sqrt_pos.mpr hxpos)).mp
    linarith
  have hsquare := Real.sq_sqrt hxpos.le
  exact (Chebyshev.psi_sub_theta_le (by linarith)).trans (by
    nlinarith only [mul_le_mul_of_nonneg_left hlog (Real.sqrt_nonneg x), hsquare])

private lemma theta_from_psi_uniform
    (hψ : ∀ x : ℝ, 100000000 ≤ x → |Chebyshev.psi x - x| ≤ x / (40 * Real.log x))
    {x : ℝ} (hx : 100000000 ≤ x) :
    x * (1 - 0.0055) ≤ Chebyshev.theta x ∧ Chebyshev.theta x ≤ x * (1 + 0.0015) := by
  have hl : 17 ≤ Real.log x := by
    apply (Real.le_log_iff_exp_le (by linarith)).2
    rw [show (17 : ℝ) = (17 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    exact ((pow_le_pow_left₀ (Real.exp_nonneg 1) (show Real.exp 1 ≤ 2.72 by
      linarith [Real.exp_one_lt_d9]) 17).trans (by norm_num : (2.72 : ℝ) ^ (17 : ℕ) ≤ 100000000)).trans hx
  have hs : x / (40 * Real.log x) ≤ 0.0015 * x := by
    calc
      _ ≤ x / (40 * 17) := div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith)
      _ ≤ _ := by linarith
  have hpsi := abs_le.mp ((hψ x hx).trans hs)
  have hcorr := prime_power_correction hx
  have htp := Chebyshev.theta_le_psi x
  constructor <;> linarith

private lemma theta_from_psi_large
    (hψ : ∀ x : ℝ, 100000000 ≤ x → |Chebyshev.psi x - x| ≤ x / (40 * Real.log x))
    {x : ℝ} (hx : 100000000 ≤ x) :
    x * (1 - 0.0021) ≤ Chebyshev.theta x ∧ Chebyshev.theta x ≤ x * (1 + 0.0015) := by
  have hp := theta_from_psi_uniform hψ hx
  have hxp : 0 < x := by linarith
  have hs10 : Real.sqrt (100000000 : ℝ) = 10000 := by norm_num
  have hC := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi x
  have hr2 : x ^ (2 : ℝ)⁻¹ = Real.sqrt x := by rw [Real.sqrt_eq_rpow]; norm_num
  have hbound {v : ℝ} (hv : 0 ≤ v) : Chebyshev.psi v ≤ (Real.log 4 + 4) * v :=
    Chebyshev.psi_le_const_mul_self hv
  have hbound2 : Chebyshev.psi (Real.sqrt x) ≤ 5.4 * Real.sqrt x := by
    have hl : Real.log (4 : ℝ) ≤ 1.4 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
      linarith [Real.log_two_lt_d9]
    exact (hbound (Real.sqrt_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
  have hr3 : x ^ (3 : ℝ)⁻¹ ≤ Real.sqrt x / 20 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 20)).mpr
    have hbase : (20 : ℝ) ≤ x ^ (1 / 6 : ℝ) := by
      have ht := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 20 ^ (6 : ℝ))
        (show (20 : ℝ) ^ (6 : ℝ) ≤ x by
          rw [show (6 : ℝ) = (6 : ℕ) by norm_num, Real.rpow_natCast]; norm_num; linarith)
        (by norm_num : (0 : ℝ) ≤ 1 / 6)
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 20),
        show (6 : ℝ) * (1 / 6) = 1 by norm_num, Real.rpow_one] at ht
      exact ht
    calc
      _ ≤ x ^ (3 : ℝ)⁻¹ * x ^ (1 / 6 : ℝ) :=
        mul_le_mul_of_nonneg_left hbase (Real.rpow_nonneg hxp.le _)
      _ = _ := by rw [← Real.rpow_add hxp, Real.sqrt_eq_rpow]; norm_num
  have hr5 : x ^ (5 : ℝ)⁻¹ ≤ x ^ (3 : ℝ)⁻¹ :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have h3 : Chebyshev.psi (x ^ (3 : ℝ)⁻¹) ≤ 5.4 * (Real.sqrt x / 20) := by
    have hbound3 := hbound (Real.rpow_nonneg hxp.le (3 : ℝ)⁻¹)
    have hl : Real.log (4 : ℝ) ≤ 1.4 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
      linarith [Real.log_two_lt_d9]
    calc
      _ ≤ (Real.log 4 + 4) * x ^ (3 : ℝ)⁻¹ := hbound3
      _ ≤ 5.4 * (Real.sqrt x / 20) := by
        gcongr
        linarith
  have hCsmall : Chebyshev.psi x - Chebyshev.theta x ≤ 6 * Real.sqrt x := by
    rw [hr2] at hC
    have h5 := (Chebyshev.psi_mono hr5).trans h3
    have hs0 := Real.sqrt_nonneg x
    have hh : 5.4 * (Real.sqrt x / 20) = 0.27 * Real.sqrt x := by ring
    rw [hh] at h3 h5
    linarith
  have hs : (10000 : ℝ) ≤ Real.sqrt x := by
    rw [← hs10]; exact Real.sqrt_le_sqrt hx
  have hfactor : Chebyshev.psi x - Chebyshev.theta x ≤ 0.0006 * x := by
    have hp := Real.sq_sqrt hxp.le
    have hm := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg x)
    nlinarith only [hCsmall, hp, hm]
  have hl : 17 ≤ Real.log x := by
    apply (Real.le_log_iff_exp_le (by linarith)).2
    rw [show (17 : ℝ) = (17 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    exact ((pow_le_pow_left₀ (Real.exp_nonneg 1) (show Real.exp 1 ≤ 2.72 by
      linarith [Real.exp_one_lt_d9]) 17).trans (by norm_num : (2.72 : ℝ) ^ (17 : ℕ) ≤ 100000000)).trans hx
  have he : x / (40 * Real.log x) ≤ 0.0015 * x := by
    calc
      _ ≤ x / (40 * 17) := div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith)
      _ ≤ _ := by linarith
  exact ⟨by linarith only [(abs_le.mp ((hψ x hx).trans he)).1, hfactor], hp.2⟩

private lemma witness_of_schoenfeld
    (hψ : ∀ x : ℝ, 100000000 ≤ x → |Chebyshev.psi x - x| ≤ x / (40 * Real.log x))
    (k : ℕ) (hk : 104000000 ≤ k) :
    ∃ n : ℕ, k + 1 < n ∧ n < Nat.lcmUpto k ∧ ∀ p : ℕ, p.Prime → p ∣ n.choose k → k < p := by
  let z : ℕ := 31 * k / 32
  have hz : 100000000 ≤ z := by dsimp [z]; omega
  have hk0 : 100000000 ≤ k := by omega
  have hkZ := theta_from_psi_large hψ (show (100000000 : ℝ) ≤ z by exact_mod_cast hz)
  have hkK := theta_from_psi_large hψ (show (100000000 : ℝ) ≤ k by exact_mod_cast hk0)
  have hzloN : 31 * k ≤ 32 * z + 31 := by dsimp [z]; omega
  have hzhiN : 32 * z ≤ 31 * k := by dsimp [z]; omega
  have hzlo : 31 * (k : ℝ) ≤ 32 * (z : ℝ) + 31 := by exact_mod_cast hzloN
  have hzhi : 32 * (z : ℝ) ≤ 31 * (k : ℝ) := by exact_mod_cast hzhiN
  have hkR : (104000000 : ℝ) ≤ k := by exact_mod_cast hk
  apply witness_infinite_of_theta_window k (by omega)
  · change 0.0276 * (k : ℝ) ≤ Chebyshev.theta k - Chebyshev.theta z
    linarith only [hkK.1, hkZ.2, hzhi, hkR]
  · change Chebyshev.theta k - Chebyshev.theta z ≤ 0.0349 * (k : ℝ)
    linarith only [hkK.2, hkZ.1, hzlo, hkR]

private def checkSortedBlocks (primes : List ℕ) (B finish : ℕ) : ℕ → List BlockCertificate → Bool
  | start, [] => decide (finish ≤ start)
  | start, row :: tail => decide (row.lo = start) && decide (start ≤ row.hi) &&
      checkBlockWithSortedPrimes primes B row && checkSortedBlocks primes B finish (row.hi + 1) tail

private lemma checkSortedBlocks_eq (primes : List ℕ) (B finish start : ℕ)
    (rows : List BlockCertificate) (hsorted : primes.Pairwise (· ≤ ·)) :
    checkSortedBlocks primes B finish start rows = checkBlocks primes B finish start rows := by
  induction rows generalizing start with
  | nil => rfl
  | cons row tail ih => simp [checkSortedBlocks, checkBlocks,
      checkBlockWithSortedPrimes_eq primes B hsorted, ih]

private def checkExtendedBlocks (B finish start : ℕ) (rows : List BlockCertificate) : Bool :=
  let primes := sievedPrimes B
  checkSortedBlocks primes B finish start rows

private lemma checkExtendedBlocks_sound {B finish start k : ℕ} {rows : List BlockCertificate}
    (h : checkExtendedBlocks B finish start rows = true)
    (hstart : start ≤ k) (hfinish : k < finish) :
    ∃ n : ℕ, k + 1 < n ∧ n < Nat.lcmUpto k ∧ ∀ p : ℕ, p.Prime → p ∣ n.choose k → k < p := by
  unfold checkExtendedBlocks at h
  rw [sievedPrimes_eq, checkSortedBlocks_eq _ _ _ _ _ (certificatePrimes_sorted B)] at h
  exact checkBlocks_sound h hstart hfinish
private def prefixSums (weight : ℕ → ℕ) (points : List ℕ) (xs : List ℕ)
    (total : ℕ) : List (ℕ × ℕ) :=
  match points with
  | [] => []
  | b :: bs =>
    let (chunk, rest) := xs.span fun p => p ≤ b
    let total' := chunk.foldl (fun n p => n + weight p) total
    (b, total') :: prefixSums weight bs rest total'

private def filteredSum (weight : ℕ → ℕ) (keep : ℕ → Bool) (xs : List ℕ) : ℕ :=
  ((xs.filter keep).map weight).sum

private lemma foldl_add_weight (xs : List ℕ) (weight : ℕ → ℕ) (total : ℕ) :
    xs.foldl (fun n p => n + weight p) total = total + (xs.map weight).sum := by
  rw [← List.foldl_map]
  nth_rw 1 [← Nat.add_zero total]
  rw [List.foldl_assoc, List.sum_eq_foldl_nat]

private lemma takeWhile_eq_filter_sorted {xs : List ℕ} (hxs : xs.Pairwise (· ≤ ·)) (b : ℕ) :
    xs.takeWhile (fun p => decide (p ≤ b)) = xs.filter (fun p => decide (p ≤ b)) := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨hall, hs⟩ := List.pairwise_cons.1 hxs
    by_cases hp : p ≤ b
    · simp [hp, ih hs]
    · have he : xs.filter (fun p => decide (p ≤ b)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro q hq
        simpa using fun h : q ≤ b => hp ((hall q hq).trans h)
      simp [hp, he]

private lemma dropWhile_eq_filter_sorted {xs : List ℕ} (hxs : xs.Pairwise (· ≤ ·)) (b : ℕ) :
    xs.dropWhile (fun p => decide (p ≤ b)) = xs.filter (fun p => decide (b < p)) := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨hall, hs⟩ := List.pairwise_cons.1 hxs
    by_cases hp : p ≤ b
    · simp [hp, not_lt_of_ge hp, ih hs]
    · have he : xs.filter (fun p => decide (b < p)) = xs := by
        apply List.filter_eq_self.mpr
        intro q hq
        exact decide_eq_true ((lt_of_not_ge hp).trans_le (hall q hq))
      simp [hp, lt_of_not_ge hp, he]

private lemma filteredSum_split (weight : ℕ → ℕ) (keep select : ℕ → Bool) (xs : List ℕ) :
    filteredSum weight keep xs = filteredSum weight keep (xs.filter select) +
      filteredSum weight keep (xs.filter (fun n => !select n)) := by
  unfold filteredSum
  rw [← List.sum_append, ← List.map_append, ← List.filter_append]
  exact ((List.filter_append_perm select xs).filter keep |>.map weight).sum_eq.symm

private lemma filteredSum_le_split (weight : ℕ → ℕ) (xs : List ℕ) {a b : ℕ} (hab : a ≤ b) :
    filteredSum weight (fun p => decide (p ≤ b)) xs =
      filteredSum weight (fun p => decide (p ≤ a)) xs +
      filteredSum weight (fun p => decide (p ≤ b)) (xs.filter (fun p => decide (a < p))) := by
  rw [filteredSum_split weight _ (fun p => decide (p ≤ a)) xs]
  simp only [filteredSum, List.filter_filter]
  congr 2
  · congr 1
    apply List.filter_congr
    intro p _
    by_cases hp : p ≤ a
    · simp [hp, hp.trans hab]
    · simp [hp]
  · congr 1
    apply List.filter_congr
    intro p _
    by_cases hp : p ≤ a
    · simp [hp, not_lt_of_ge hp]
    · simp [hp, lt_of_not_ge hp]

private lemma lookup_prefixSums (weight : ℕ → ℕ) (xs : List ℕ)
    (hxs : xs.Pairwise (· ≤ ·)) (points : List ℕ) (hpoint : points.Pairwise (· ≤ ·))
    (b : ℕ) (hb : b ∈ points) (a : ℕ) (ha : ∀ x ∈ points, a ≤ x) :
    (prefixSums weight points (xs.filter (fun p => decide (a < p)))
      (filteredSum weight (fun p => decide (p ≤ a)) xs)).lookup b =
        some (filteredSum weight (fun p => decide (p ≤ b)) xs) := by
  induction points generalizing a with
  | nil => simp at hb
  | cons c cs ih =>
    have hac := ha c (by simp)
    have hcs := (List.pairwise_cons.mp hpoint).2
    have hacs := (List.pairwise_cons.mp hpoint).1
    have hs := hxs.filter (fun p => decide (a < p))
    have hrest : (xs.filter (fun p => decide (a < p))).filter (fun p => decide (c < p)) =
        xs.filter (fun p => decide (c < p)) := by
      simp only [List.filter_filter]
      congr 1
      funext p
      by_cases hp : c < p
      · simp [hp, hac.trans_lt hp]
      · simp [hp]
    simp only [prefixSums, List.span_eq_takeWhile_dropWhile, takeWhile_eq_filter_sorted hs,
      dropWhile_eq_filter_sorted hs, foldl_add_weight, hrest]
    have htotal : filteredSum weight (fun p => decide (p ≤ a)) xs +
      (((xs.filter (fun p => decide (a < p))).filter (fun p => decide (p ≤ c))).map weight).sum =
      filteredSum weight (fun p => decide (p ≤ c)) xs :=
      (filteredSum_le_split weight xs hac).symm
    simp only [htotal]
    by_cases he : b = c
    · subst b
      simp
    · have hb' : b ∈ cs := (List.mem_cons.mp hb).resolve_left he
      have hbeq : (b == c) = false := beq_eq_false_iff_ne.mpr he
      simpa only [List.lookup_cons, hbeq] using ih hcs hb' c hacs

private def prefixTable (weight : ℕ → ℕ) (points : List ℕ) (xs : List ℕ) :=
  prefixSums weight (points.mergeSort (fun a b => a ≤ b)) xs 0

private lemma lookup_prefixTable (weight : ℕ → ℕ) (xs : List ℕ)
    (hxs : xs.Pairwise (· ≤ ·)) (hpos : ∀ p ∈ xs, 0 < p) (points : List ℕ)
    (b : ℕ) (hb : b ∈ points) :
    (prefixTable weight points xs).lookup b = some (filteredSum weight (fun p => decide (p ≤ b)) xs) := by
  unfold prefixTable
  have hpos' : xs.filter (fun p => decide (0 < p)) = xs :=
    List.filter_eq_self.mpr fun p hp => decide_eq_true (hpos p hp)
  have hzero : xs.filter (fun p => decide (p ≤ 0)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro p hp
    simpa using Nat.ne_of_gt (hpos p hp)
  have hsorted := List.pairwise_mergeSort (le := fun a b : ℕ => decide (a ≤ b))
    (by simpa only [decide_eq_true_eq] using (fun (a b c : ℕ) => Nat.le_trans (n := a) (m := b) (k := c)))
    (by intro a b; simp [Nat.le_total]) points
  simp only [decide_eq_true_eq] at hsorted
  have hb' := (List.mergeSort_perm points (fun a b => decide (a ≤ b))).mem_iff.mpr hb
  have h := lookup_prefixSums weight xs hxs _ hsorted b hb' 0 (by intros; omega)
  simpa only [hpos', filteredSum, hzero, List.map_nil, List.sum_nil] using h


private lemma rq_le_of_le_mul {a d n : ℕ} (hd : 0 < d) (h : a ≤ d * n) : roundedQuotient a d ≤ n := by
  unfold roundedQuotient
  apply Nat.lt_succ_iff.mp
  apply (Nat.div_lt_iff_lt_mul hd).mpr
  rw [Nat.succ_mul, Nat.mul_comm n d]
  omega

private lemma le_mul_rq (a : ℕ) {d : ℕ} (hd : 0 < d) : a ≤ d * roundedQuotient a d := by
  have hmod := Nat.mod_lt (a + d - 1) hd
  have hdecomp := Nat.div_add_mod (a + d - 1) d
  unfold roundedQuotient
  omega

private lemma rq_mul_le (a c : ℕ) {d : ℕ} (hd : 0 < d) :
    roundedQuotient (a * c) d ≤ c * roundedQuotient a d := by
  apply rq_le_of_le_mul hd
  calc
    a * c ≤ (d * roundedQuotient a d) * c := Nat.mul_le_mul_right c (le_mul_rq _ hd)
    _ = d * (c * roundedQuotient a d) := by ac_rfl

private lemma filteredSum_interval (weight : ℕ → ℕ) (xs : List ℕ)
    {a b : ℕ} (hab : a ≤ b) :
    filteredSum weight (fun p => decide (p ≤ b)) xs - filteredSum weight (fun p => decide (p ≤ a)) xs =
      filteredSum weight (fun p => decide (a < p ∧ p ≤ b)) xs := by
  rw [filteredSum_le_split weight xs hab, Nat.add_sub_cancel_left]
  unfold filteredSum
  rw [List.filter_filter]
  congr 2
  apply List.filter_congr
  intro p _
  by_cases hp : p ≤ b <;> simp [hp]

private lemma map_sum_le (xs : List ℕ) (f g : ℕ → ℕ) (h : ∀ p ∈ xs, f p ≤ g p) :
    (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h p (by simp)) (ih fun q hq => h q (by simp [hq]))

private lemma map_sum_sub (xs : List ℕ) (f : ℕ → ℕ) (Q : ℕ) (h : ∀ p ∈ xs, Q ≤ f p) :
    (xs.map (fun p => f p - Q)).sum = (xs.map f).sum - Q * xs.length := by
  have hsum : (xs.map (fun p => f p - Q)).sum + Q * xs.length = (xs.map f).sum := by
    induction xs with
    | nil => simp
    | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
      have hp := h p (by simp)
      have hs := ih fun q hq => h q (by simp [hq])
      omega
  omega

private lemma rq_lower (Q c p : ℕ) (hp : 0 < p) (hpc : p ≤ c) : Q ≤ c * roundedQuotient Q p := by
  exact (le_mul_rq Q hp).trans (Nat.mul_le_mul_right _ hpc)

private lemma sum_map_if (xs : List ℕ) (f : ℕ → ℕ) (keep : ℕ → Bool) :
    (xs.map (fun p => if keep p then f p else 0)).sum = ((xs.filter keep).map f).sum := by
  induction xs with
  | nil => rfl
  | cons p ps ih => cases hp : keep p <;> simp [hp, ih]

private lemma aggregateRoundedWeight (primes : List ℕ) (a b y z Q : ℕ) (hya : y ≤ z)
    (hab : a ≤ b) (hpos : ∀ p ∈ primes, 0 < p) :
    filteredSum (fun p => if z < p ∧ p ≤ a then roundedQuotient (Q * (b + 1)) p - Q
      else roundedQuotient (Q * b) (p * p)) (fun p => decide (y < p ∧ p ≤ b)) primes ≤
    b * filteredSum (fun p => roundedQuotient Q (p * p)) (fun p => decide (y < p ∧ p ≤ b)) primes +
    ((b + 1) * filteredSum (roundedQuotient Q) (fun p => decide (z < p ∧ p ≤ a)) primes -
      Q * filteredSum (fun _ => 1) (fun p => decide (z < p ∧ p ≤ a)) primes) := by
  let keep := fun p : ℕ => decide (y < p ∧ p ≤ b)
  let removed := fun p : ℕ => decide (z < p ∧ p ≤ a)
  have hnest : (primes.filter keep).filter removed = primes.filter removed := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro p _
    by_cases hp : z < p ∧ p ≤ a
    · simp [keep, removed, hp, hya.trans_lt hp.1, hp.2.trans hab]
    · simp [removed, hp]
  have hB (p : ℕ) (hp : p ∈ primes.filter keep) : 0 < p :=
    hpos p (List.mem_of_mem_filter hp)
  have hr := map_sum_le (primes.filter keep)
      (fun p => if z < p ∧ p ≤ a then roundedQuotient (Q * (b + 1)) p - Q else roundedQuotient (Q * b) (p * p))
      (fun p => b * roundedQuotient Q (p * p) +
          if removed p then (b + 1) * roundedQuotient Q p - Q else 0) (by
        intro p hp
        have hpos' := hB p hp
        by_cases he : z < p ∧ p ≤ a
        · simp only [removed, he]
          exact (Nat.sub_le_sub_right (rq_mul_le _ _ hpos') _).trans (Nat.le_add_left _ _)
        · simpa [removed, he] using rq_mul_le Q b (Nat.mul_pos hpos' hpos'))
  refine hr.trans_eq ?_
  simp only [List.sum_map_add, List.sum_map_mul_left]
  congr 1
  unfold filteredSum
  change ((primes.filter keep).map (fun p => if removed p then (b + 1) * roundedQuotient Q p - Q else 0)).sum = _
  rw [sum_map_if, hnest]
  rw [map_sum_sub _ _ _ (by
    intro p hp
    have hmem : z < p ∧ p ≤ a := by simpa [removed] using (List.mem_filter.mp hp).2
    exact rq_lower Q (b + 1) p (hpos p (List.mem_of_mem_filter hp)) (hmem.2.trans (hab.trans (by omega))))]
  change ((primes.filter removed).map (fun p => (b + 1) * roundedQuotient Q p)).sum -
    Q * (primes.filter removed).length =
    (b + 1) * ((primes.filter removed).map (roundedQuotient Q)).sum -
      Q * ((primes.filter removed).map (fun _ => 1)).sum
  rw [List.sum_map_mul_left]
  simp

private def blockPoints (rows : List BlockCertificate) : List ℕ :=
  rows.flatMap fun row => [row.lo, row.hi, row.smallCutoff, row.removedCutoff]

private structure PrimePrefixTables where
  inverse : List (ℕ × ℕ)
  inverseSquare : List (ℕ × ℕ)
  count : List (ℕ × ℕ)
  log : List (ℕ × ℕ)
  upperLog : List (ℕ × ℕ)

private def makePrefixTables (primes : List ℕ) (rows : List BlockCertificate) : PrimePrefixTables :=
  let points := blockPoints rows
  ⟨prefixTable (roundedQuotient blockPrecision) points primes,
    prefixTable (fun p => roundedQuotient blockPrecision (p * p)) points primes,
    prefixTable (fun _ => 1) points primes,
    prefixTable Nat.log2 points primes,
    prefixTable ((2 : ℕ).clog) (rows.map BlockCertificate.smallCutoff) primes⟩

private def prefixValue (table : List (ℕ × ℕ)) (point : ℕ) : ℕ :=
  (table.lookup point).getD 0

private def intervalValue (table : List (ℕ × ℕ)) (lo hi : ℕ) : ℕ :=
  prefixValue table hi - prefixValue table lo

private lemma prefixValue_spec (weight : ℕ → ℕ) (primes : List ℕ)
    (hs : primes.Pairwise (· ≤ ·)) (hp : ∀ p ∈ primes, 0 < p) {points : List ℕ}
    {b : ℕ} (hb : b ∈ points) :
    prefixValue (prefixTable weight points primes) b =
      filteredSum weight (fun p => decide (p ≤ b)) primes := by
  rw [prefixValue, lookup_prefixTable weight primes hs hp points b hb]
  rfl

private lemma intervalValue_spec (weight : ℕ → ℕ) (primes : List ℕ)
    (hs : primes.Pairwise (· ≤ ·)) (hp : ∀ p ∈ primes, 0 < p) {points : List ℕ}
    {a b : ℕ} (ha : a ∈ points) (hb : b ∈ points) (hab : a ≤ b) :
    intervalValue (prefixTable weight points primes) a b =
      filteredSum weight (fun p => decide (a < p ∧ p ≤ b)) primes := by
  rw [intervalValue, prefixValue_spec weight primes hs hp hb,
    prefixValue_spec weight primes hs hp ha, filteredSum_interval weight primes hab]

private def checkBlockWithPrefix (B : ℕ) (table : PrimePrefixTables) (row : BlockCertificate) : Bool :=
  let ⟨a, b, y, z, m, H⟩ := row
  decide (a ≤ B ∧ b ≤ B ∧ y ≤ B) &&
  decide (3 ≤ a ∧ a ≤ b ∧ 3 ≤ y ∧ y ≤ z ∧ z ≤ a ∧ 2 * b < (y + 1) * (y + 1) ∧
    b ≤ 2 * z ∧ 2 * (b + 1) ≤ 3 * (z + 1) ∧ 1 ≤ m ∧
    2 * (6 * m - 1) * ((2 : ℕ).log b + 1) + 5 * m + 2 ≤ H) &&
  decide (b * intervalValue table.inverseSquare y b +
    ((b + 1) * intervalValue table.inverse z a - blockPrecision * intervalValue table.count z a) ≤
      m * blockPrecision) &&
  decide (H + prefixValue table.upperLog y ≤ intervalValue table.log z a)

private lemma checkBlockWithPrefix_sound (primes : List ℕ) (B : ℕ) (rows : List BlockCertificate)
    (hs : primes.Pairwise (· ≤ ·)) (hp : ∀ p ∈ primes, 0 < p)
    {row : BlockCertificate} (hr : row ∈ rows)
    (h : checkBlockWithPrefix B (makePrefixTables primes rows) row = true) :
    checkBlockWithPrimes primes B row = true := by
  have hlo : row.lo ∈ blockPoints rows := List.mem_flatMap.mpr ⟨row, hr, by simp⟩
  have hhi : row.hi ∈ blockPoints rows := List.mem_flatMap.mpr ⟨row, hr, by simp⟩
  have hy : row.smallCutoff ∈ blockPoints rows := List.mem_flatMap.mpr ⟨row, hr, by simp⟩
  have hz : row.removedCutoff ∈ blockPoints rows := List.mem_flatMap.mpr ⟨row, hr, by simp⟩
  have hy' : row.smallCutoff ∈ rows.map BlockCertificate.smallCutoff := List.mem_map_of_mem hr
  obtain ⟨a, b, y, z, m, H⟩ := row
  change a ∈ blockPoints rows at hlo
  change b ∈ blockPoints rows at hhi
  change y ∈ blockPoints rows at hy
  change z ∈ blockPoints rows at hz
  change y ∈ rows.map BlockCertificate.smallCutoff at hy'
  simp only [checkBlockWithPrefix, makePrefixTables, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hB, h3, hab, h3y, hyz, hza, hsq, htop, hhalf, hm, hbits⟩, hw⟩, hfit⟩ := h
  have hw' := of_decide_eq_true hw
  have hfit' := of_decide_eq_true hfit
  have hyb := hyz.trans (hza.trans hab)
  rw [intervalValue_spec _ _ hs hp hy hhi hyb, intervalValue_spec _ _ hs hp hz hlo hza,
    intervalValue_spec _ _ hs hp hz hlo hza] at hw'
  rw [prefixValue_spec _ _ hs hp hy', intervalValue_spec _ _ hs hp hz hlo hza] at hfit'
  have hsum := aggregateRoundedWeight primes a b y z blockPrecision hyz hab hp
  simp only [checkBlockWithPrimes, Bool.and_eq_true, decide_eq_true_eq, sumFilteredNat_eq]
  refine ⟨⟨⟨hB, h3, hab, h3y, hyz, hsq, htop, hhalf, hm, hbits⟩, ?_⟩, ?_⟩
  · change filteredSum (fun p => if z < p ∧ p ≤ a then
      roundedQuotient (blockPrecision * (b + 1)) p - blockPrecision
      else roundedQuotient (blockPrecision * b) (p * p))
      (fun p => decide (y < p) && decide (p ≤ b)) primes ≤ m * blockPrecision
    simpa only [Bool.decide_and] using hsum.trans hw'
  · have hlog : Nat.log2 = (2 : ℕ).log := funext fun _ => Nat.log2_eq_log_two
    simpa only [filteredSum, Bool.decide_and, hlog] using hfit'

private def checkPrefixBlocks (table : PrimePrefixTables) (B finish : ℕ) :
    ℕ → List BlockCertificate → Bool
  | start, [] => decide (finish ≤ start)
  | start, row :: tail => decide (row.lo = start) && decide (start ≤ row.hi) &&
      checkBlockWithPrefix B table row && checkPrefixBlocks table B finish (row.hi + 1) tail

private lemma checkPrefixBlocks_sound (primes : List ℕ) (B finish : ℕ) (all : List BlockCertificate)
    (hs : primes.Pairwise (· ≤ ·)) (hp : ∀ p ∈ primes, 0 < p)
    (rows : List BlockCertificate) (hsub : ∀ row ∈ rows, row ∈ all) (start : ℕ)
    (h : checkPrefixBlocks (makePrefixTables primes all) B finish start rows = true) :
    checkBlocks primes B finish start rows = true := by
  induction rows generalizing start with
  | nil => exact h
  | cons row tail ih =>
    simp only [checkPrefixBlocks, checkBlocks, Bool.and_eq_true] at h ⊢
    exact ⟨⟨h.1.1, checkBlockWithPrefix_sound primes B all hs hp (hsub row (by simp)) h.1.2⟩,
      ih (fun t ht => hsub t (by simp [ht])) _ h.2⟩

private def checkPrefixCertificate (B finish start : ℕ) (rows : List BlockCertificate) : Bool :=
  let primes := sievedPrimes B
  checkPrefixBlocks (makePrefixTables primes rows) B finish start rows

private lemma checkPrefixCertificate_sound {B finish start : ℕ} {rows : List BlockCertificate}
    (h : checkPrefixCertificate B finish start rows = true) :
    checkBlocks (certificatePrimes B) B finish start rows = true := by
  unfold checkPrefixCertificate at h
  rw [sievedPrimes_eq] at h
  exact checkPrefixBlocks_sound _ _ _ rows (certificatePrimes_sorted B)
    (fun p hp => (Nat.mem_primesLE.mp (certificatePrimes_mem.mp hp)).2.pos) rows
    (fun _ hmem => hmem) start h

end

end Erdos1095.Effective



private def progressionBits (step : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, count =>
    let half := count / 2
    let low := progressionBits step fuel half
    let even := low ||| (low <<< (step * half))
    if count % 2 = 0 then even else even ||| (1 <<< (step * (count - 1)))

private lemma shift_mem (lo : ℕ) (a : ℕ → Prop) (i : ℕ) :
    (lo ≤ i ∧ a (i - lo)) ↔ ∃ j, a j ∧ i = lo + j := by
  constructor
  · rintro ⟨hle, ha⟩
    exact ⟨i - lo, ha, by omega⟩
  · rintro ⟨j, ha, rfl⟩
    exact ⟨by omega, by simpa using ha⟩

private lemma progressionBits_get (step fuel count i : ℕ) (hc : count < 2 ^ fuel) :
    (progressionBits step fuel count).testBit i = true ↔ ∃ j < count, i = step * j := by
  induction fuel generalizing count i with
  | zero =>
    have hn : count = 0 := by simpa using hc
    simp [progressionBits, hn]
  | succ fuel ih =>
    have hhalf : count / 2 < 2 ^ fuel := by rw [pow_succ] at hc; omega
    have hlow : (progressionBits step fuel (count / 2)).testBit i = true ↔
        ∃ j < count / 2, i = step * j := ih _ _ hhalf
    have hhigh : ((progressionBits step fuel (count / 2)) <<< (step * (count / 2))).testBit i = true ↔
        ∃ j < count / 2, i = step * (count / 2 + j) := by
      rw [Nat.testBit_shiftLeft]
      simp only [Bool.and_eq_true, decide_eq_true_eq, ih _ _ hhalf]
      constructor
      · rintro ⟨hl, j, hj, he⟩
        exact ⟨j, hj, by rw [Nat.mul_add]; omega⟩
      · rintro ⟨j, hj, he⟩
        rw [Nat.mul_add] at he
        exact ⟨by omega, j, hj, by omega⟩
    have heven : ((progressionBits step fuel (count / 2)) |||
        ((progressionBits step fuel (count / 2)) <<< (step * (count / 2)))).testBit i = true ↔
        ∃ j < 2 * (count / 2), i = step * j := by
      rw [Nat.testBit_lor, Bool.or_eq_true, hlow, hhigh]
      constructor
      · rintro (⟨j, hj, he⟩ | ⟨j, hj, he⟩)
        · exact ⟨j, by omega, he⟩
        · exact ⟨count / 2 + j, by omega, he⟩
      · rintro ⟨j, hj, he⟩
        by_cases hl : j < count / 2
        · exact Or.inl ⟨j, hl, he⟩
        · exact Or.inr ⟨j - count / 2, by omega, by rwa [Nat.add_sub_of_le (by omega)]⟩
    by_cases hz : count % 2 = 0
    · rw [progressionBits, if_pos hz, heven]
      rw [show 2 * (count / 2) = count by omega]
    · have hs : count % 2 = 1 := by omega
      have hon : ((1 : ℕ) <<< (step * (count - 1))).testBit i = true ↔ i = step * (count - 1) := by
        rw [Nat.one_shiftLeft, Nat.testBit_two_pow]
        simp [eq_comm]
      rw [progressionBits, if_neg hz, Nat.testBit_lor, Bool.or_eq_true, hon, heven]
      have hlast : 2 * (count / 2) = count - 1 := by omega
      rw [hlast]
      constructor
      · rintro (⟨j, hj, he⟩ | h)
        · exact ⟨j, by omega, he⟩
        · exact ⟨count - 1, by omega, h⟩
      · rintro ⟨j, hj, he⟩
        by_cases h : j < count - 1
        · exact Or.inl ⟨j, h, he⟩
        · have hj' : j = count - 1 := by omega
          exact Or.inr (hj' ▸ he)


private def columnDigits (f : ℕ → Bool) : ℕ → List ℕ
  | 0 => []
  | n + 1 => (if f 0 then 1 else 0) :: columnDigits (fun j => f (j + 1)) n

private lemma columnDigits_length (f : ℕ → Bool) (n : ℕ) : (columnDigits f n).length = n := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp [columnDigits, ih]

private lemma columnDigits_sum (f : ℕ → Bool) (n : ℕ) :
    (columnDigits f n).sum = ∑ j ∈ Finset.range n, if f j then 1 else 0 := by
  induction n generalizing f with
  | zero => simp [columnDigits]
  | succ n ih =>
    rw [columnDigits, List.sum_cons, ih, Finset.sum_range_succ', Nat.add_comm]

private lemma columnDigits_sum_le (f : ℕ → Bool) (n : ℕ) : (columnDigits f n).sum ≤ n := by
  rw [columnDigits_sum]
  calc
    _ ≤ ∑ _j ∈ Finset.range n, 1 := Finset.sum_le_sum (fun j _ => by split <;> omega)
    _ = n := by simp

private lemma columnDigits_testBit (w n i : ℕ) (hw : 0 < w) (f : ℕ → Bool) :
    (Nat.ofDigits (2 ^ w : ℕ) (columnDigits f n)).testBit i = true ↔
      ∃ j < n, i = w * j ∧ f j = true := by
  induction n generalizing f i with
  | zero => simp [columnDigits, Nat.ofDigits]
  | succ n ih =>
    have hbase : 1 < (2 : ℕ) ^ w := one_lt_pow₀ (by decide) (by omega)
    have hbottom : (if f 0 then 1 else 0) < (2 : ℕ) ^ w := by split <;> omega
    rw [columnDigits, Nat.ofDigits_cons, Nat.add_comm, Nat.testBit_two_pow_mul_add _ hbottom]
    by_cases hi : i < w
    · rw [if_pos hi]
      have hb : (if f 0 then 1 else 0 : ℕ).testBit i = true ↔ (i = 0 ∧ f 0 = true) := by
        cases hf : f 0
        · simp [hf]
        · rw [if_pos (by simp [hf]), ← Nat.pow_zero 2, Nat.testBit_two_pow]
          simp [hf, eq_comm]
      rw [hb]
      constructor
      · rintro ⟨rfl, hf⟩
        exact ⟨0, by omega, by simp, hf⟩
      · rintro ⟨j, _, he, hj⟩
        have hz : j = 0 := by
          by_contra hn
          have hge := Nat.mul_le_mul_left w (show 1 ≤ j by omega)
          rw [Nat.mul_one, ← he] at hge
          omega
        subst j
        simpa using And.intro he hj
    · rw [if_neg hi, ih]
      constructor
      · rintro ⟨j, hj, he, hb⟩
        refine ⟨j + 1, by omega, ?_, hb⟩
        rw [Nat.mul_succ]
        omega
      · rintro ⟨j, hj, he, hb⟩
        cases j with
        | zero => simp at he; omega
        | succ j =>
          rw [Nat.mul_succ] at he
          exact ⟨j, by omega, by omega, hb⟩

private def laneCount (x w n lane fuel : ℕ) : ℕ :=
  (((x >>> lane) &&& progressionBits w fuel n) % ((2 : ℕ) ^ w - 1))

private lemma laneCount_spec (x w n lane fuel : ℕ) (hw : 0 < w)
    (hn : n < 2 ^ fuel) (hwcount : n < 2 ^ w - 1) :
    laneCount x w n lane fuel = ∑ j ∈ Finset.range n, if x.testBit (lane + w * j) then 1 else 0 := by
  have hmask : ((x >>> lane) &&& progressionBits w fuel n) =
      Nat.ofDigits (2 ^ w : ℕ) (columnDigits (fun j => x.testBit (lane + w * j)) n) := by
    apply Nat.eq_of_testBit_eq
    intro i
    apply Bool.eq_iff_iff.mpr
    rw [Nat.testBit_land, Bool.and_eq_true, progressionBits_get _ _ _ _ hn,
      columnDigits_testBit _ _ _ hw, Nat.testBit_shiftRight]
    constructor
    · rintro ⟨hx, j, hj, rfl⟩
      exact ⟨j, hj, rfl, hx⟩
    · rintro ⟨j, hj, rfl, hx⟩
      exact ⟨hx, j, hj, rfl⟩
  rw [laneCount, hmask]
  have hbase : (2 : ℕ) ^ w - 1 > 0 := by omega
  have hmod : (2 : ℕ) ^ w % (2 ^ w - 1) = 1 % (2 ^ w - 1) := by
    conv_lhs => rw [show (2 : ℕ) ^ w = 1 + (2 ^ w - 1) by omega]
    simp
  rw [← columnDigits_sum]
  let ds := columnDigits (fun j => x.testBit (lane + w * j)) n
  change Nat.ofDigits (2 ^ w : ℕ) ds % (2 ^ w - 1) = ds.sum
  have hm := Nat.ofDigits_modEq' (2 ^ w) 1 (2 ^ w - 1) hmod ds
  rwa [Nat.ModEq, Nat.ofDigits_one, Nat.mod_eq_of_lt ((columnDigits_sum_le _ _).trans_lt hwcount)] at hm

private lemma sum_bitGrid (f : ℕ → ℕ) (w n : ℕ) :
    (∑ lane ∈ Finset.range w, ∑ j ∈ Finset.range n, f (lane + w * j)) =
      ∑ i ∈ Finset.range (w * n), f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Finset.sum_range_succ (n := n), Finset.sum_add_distrib, ih, Nat.mul_succ]
    rw [Finset.sum_range_add]
    congr 1
    exact Finset.sum_congr rfl (by intro i _; rw [Nat.add_comm])

private def bitCount (x len width fuel : ℕ) : ℕ :=
  let count := (len + width - 1) / width
  let masked := x &&& (2 ^ len - 1)
  ((List.range width).map fun lane => laneCount masked width count lane fuel).sum

private lemma bitCount_spec (x len width fuel : ℕ) (hw : 0 < width)
    (hfuel : (len + width - 1) / width < 2 ^ fuel)
    (hwidth : (len + width - 1) / width < 2 ^ width - 1) :
    bitCount x len width fuel = ∑ i ∈ Finset.range len, if x.testBit i then 1 else 0 := by
  let masked := x &&& (2 ^ len - 1)
  let count := (len + width - 1) / width
  have hc : len ≤ width * count := by
    change len ≤ _ * ((len + width - 1) / width)
    have hle := (Nat.mod_lt (len + width - 1) hw)
    have he := Nat.mod_add_div (len + width - 1) width
    omega
  unfold bitCount
  change ((List.range width).map fun lane => laneCount masked width count lane fuel).sum = _
  rw [← List.sum_toFinset _ (List.nodup_range (n := width)), List.toFinset_range]
  simp_rw [laneCount_spec masked width count _ fuel hw hfuel hwidth]
  rw [sum_bitGrid (fun i => if masked.testBit i then 1 else 0) width count]
  have ht (i : ℕ) : masked.testBit i = (x.testBit i && decide (i < len)) := by
    simp only [masked, Nat.testBit_land, Nat.testBit_two_pow_sub_one]
  simp only [ht]
  trans ∑ i ∈ Finset.range len, if (x.testBit i && decide (i < len)) = true then 1 else 0
  · symm
    apply Finset.sum_subset (Finset.range_subset_range.mpr hc)
    intro i _ hi
    have hni : ¬i < len := fun h => hi (Finset.mem_range.mpr h)
    simp [hni]
  · exact Finset.sum_congr rfl (fun i hi => by simp [Finset.mem_range.mp hi])


private def geometricBits (step count : ℕ) : ℕ :=
  (2 ^ (step * count) - 1) / (2 ^ step - 1)

private lemma geometricBits_get (step count i : ℕ) (hstep : 0 < step) :
    (geometricBits step count).testBit i = true ↔ ∃ j < count, i = step * j := by
  have hbase : 2 ≤ (2 : ℕ) ^ step := one_lt_pow₀ (by decide : 1 < (2 : ℕ)) hstep.ne'
  have hd (n : ℕ) : Nat.ofDigits (2 ^ step : ℕ) (columnDigits (fun _ => true) n) =
      ∑ j ∈ Finset.range n, (2 ^ step : ℕ) ^ j := by
    induction n with
    | zero => simp [columnDigits]
    | succ n ih =>
      rw [columnDigits, Nat.ofDigits_cons, ih, Finset.sum_range_succ']
      simp only [if_true, pow_zero, pow_succ', ← Finset.mul_sum, Nat.add_comm]
  rw [geometricBits, pow_mul, ← Nat.geomSum_eq hbase, ← hd, columnDigits_testBit _ _ _ hstep]
  simp

private def ceilDiv (a d : ℕ) : ℕ := (a + (d - 1)) / d

private lemma lt_ceilDiv_iff {a d j : ℕ} (hd : 0 < d) :
    j < ceilDiv a d ↔ d * j < a := by
  unfold ceilDiv
  rw [← Nat.succ_le_iff, Nat.le_div_iff_mul_le hd, Nat.succ_mul, Nat.mul_comm j d]
  omega

private lemma ceilDiv_le_iff {a d j : ℕ} (hd : 0 < d) :
    ceilDiv a d ≤ j ↔ a ≤ d * j := by
  rw [← not_lt, lt_ceilDiv_iff hd, not_lt]

private def markKernel (lo len d : ℕ) : ℕ :=
  let base := d * d / 2
  let start := base + d * ceilDiv (lo - base) d - lo
  let count := ceilDiv (len - start) d
  geometricBits d count <<< start

private lemma markKernel_spec (lo len d i : ℕ) (hd : 0 < d) (hi : i < len)
    (hlen : len < 2 ^ 27) :
    (markKernel lo len d).testBit i = true ↔ ∃ j, lo + i = d * d / 2 + d * j := by
  let base := d * d / 2
  let shift := ceilDiv (lo - base) d
  let first := base + d * shift
  let start := first - lo
  let count := ceilDiv (len - start) d
  have hfirst : lo ≤ first := by
    have hneed := (ceilDiv_le_iff (a := lo - base) hd).1 (le_refl shift)
    dsimp [first]
    omega
  have hlen' : count ≤ len := by
    apply (ceilDiv_le_iff hd).2
    have hm := Nat.mul_le_mul_right len (show 1 ≤ d by omega)
    simp at hm
    omega
  change (geometricBits d count <<< start).testBit i = true ↔ _
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
    geometricBits_get _ _ _ hd]
  change (_ ↔ ∃ j, lo + i = base + d * j)
  constructor
  · rintro ⟨hsi, j, _, he⟩
    exact ⟨shift + j, by rw [Nat.mul_add]; dsimp [start, first] at *; omega⟩
  · rintro ⟨j, he⟩
    have hshift : shift ≤ j := (ceilDiv_le_iff hd).2 (by omega)
    have hdj : d * shift ≤ d * j := Nat.mul_le_mul_left d hshift
    have he' : d * (j - shift) = d * j - d * shift := Nat.mul_sub_left_distrib _ _ _
    refine ⟨by dsimp [start, first]; omega, j - shift, ?_, ?_⟩
    · apply (lt_ceilDiv_iff hd).2
      rw [he']
      dsimp [start, first]
      omega
    · rw [he']
      dsimp [start, first]
      omega

private def compositeKernel (lo len : ℕ) (trial : List ℕ) : ℕ :=
  trial.foldl (fun mask d => mask ||| markKernel lo len d) 0

private lemma compositeKernel_spec (lo len : ℕ) (trial : List ℕ) (i : ℕ)
    (hd : ∀ d ∈ trial, 0 < d) (hi : i < len) (hlen : len < 2 ^ 27) :
    (compositeKernel lo len trial).testBit i = true ↔ ∃ d ∈ trial, ∃ j, lo + i = d * d / 2 + d * j := by
  have go (mask : ℕ) (xs : List ℕ) (hp : ∀ d ∈ xs, 0 < d) :
      (xs.foldl (fun mask d => mask ||| markKernel lo len d) mask).testBit i = true ↔
        mask.testBit i = true ∨ ∃ d ∈ xs, ∃ j, lo + i = d * d / 2 + d * j := by
    induction xs generalizing mask with
    | nil => simp
    | cons d xs ih =>
      simp only [List.foldl_cons, ih _ (fun p hp' => hp p (by simp [hp'])), Nat.testBit_lor,
        Bool.or_eq_true, markKernel_spec _ _ _ _ (hp d (by simp)) hi hlen, List.mem_cons,
        or_and_right, exists_or, exists_eq_left, or_assoc]
  simp [compositeKernel, go _ _ hd]

private def sieveKernel (lo len : ℕ) (trial : List ℕ) : ℕ :=
  let candidates := (2 ^ len - 1) ^^^ (if lo = 0 then 1 else 0)
  candidates ^^^ compositeKernel lo len trial

private lemma oddIndexFactor (d t : ℕ) (hd : 0 < d) (ho : d % 2 = 1) :
    (∃ j, t = d * d / 2 + d * j) ↔ d * d ≤ 2 * t + 1 ∧ d ∣ 2 * t + 1 := by
  have hindex (j : ℕ) : d * d / 2 + d * j = (d * (d + 2 * j)) / 2 := by
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm d 2, Nat.mul_assoc]
    omega
  constructor
  · rintro ⟨j, hj⟩
    rw [hindex] at hj
    have he : d * (d + 2 * j) % 2 = 1 := Nat.odd_mul_odd ho (by omega)
    have heq : d * (d + 2 * j) = 2 * t + 1 := by omega
    rw [← heq]
    exact ⟨Nat.mul_le_mul_left _ (Nat.le_add_right _ _), dvd_mul_right _ _⟩
  · rintro ⟨hle, v, hv⟩
    rw [hv] at hle
    have hvd : d ≤ v := Nat.le_of_mul_le_mul_left hle hd
    have hpodd : d * v % 2 = 1 := by omega
    rw [Nat.mul_mod, ho, Nat.one_mul, Nat.mod_mod] at hpodd
    have hj : v = d + 2 * ((v - d) / 2) := by omega
    refine ⟨(v - d) / 2, ?_⟩
    rw [hindex, ← hj, ← hv]
    omega

private lemma sieveKernel_spec (lo len : ℕ) (trial : List ℕ) (i : ℕ)
    (htrial : ∀ d ∈ trial, 3 ≤ d ∧ d % 2 = 1)
    (hcover : ∀ d, d.Prime → d ≠ 2 → d * d ≤ 2 * (lo + i) + 1 → d ∈ trial)
    (hi : i < len) (hlen : len < 2 ^ 27) :
    (sieveKernel lo len trial).testBit i = true ↔ (2 * (lo + i) + 1).Prime := by
  have hcomp : (compositeKernel lo len trial).testBit i = true ↔
      ∃ d ∈ trial, d * d ≤ 2 * (lo + i) + 1 ∧ d ∣ 2 * (lo + i) + 1 := by
    rw [compositeKernel_spec _ _ _ _ (fun d hm => by have := (htrial d hm).1; omega) hi hlen]
    exact exists_congr fun d => and_congr_right fun hm =>
      oddIndexFactor d (lo + i) (by have := (htrial d hm).1; omega) (htrial d hm).2
  have hprime_iff : (2 * (lo + i) + 1).Prime ↔
      0 < lo + i ∧ (compositeKernel lo len trial).testBit i = false := by
    rw [← Bool.not_eq_true, hcomp]
    constructor
    · intro hp
      refine ⟨by have := hp.two_le; omega, ?_⟩
      rintro ⟨d, hm, hsq, hdiv⟩
      have hd := (htrial d hm).1
      rcases (Nat.dvd_prime hp).1 hdiv with he | he
      · omega
      · rw [← he] at hsq
        have := Nat.mul_le_mul_right d (show 2 ≤ d by omega)
        omega
    · rintro ⟨hp, hnone⟩
      by_contra hn
      let d := (2 * (lo + i) + 1).minFac
      have hdp : d.Prime := Nat.minFac_prime (by omega)
      have hdvd : d ∣ 2 * (lo + i) + 1 := Nat.minFac_dvd _
      have hd2 : d ≠ 2 := by
        intro he
        rw [he, Nat.dvd_iff_mod_eq_zero] at hdvd
        omega
      have hsq : d * d ≤ 2 * (lo + i) + 1 :=
        (Nat.le_div_iff_mul_le hdp.pos).mp (Nat.minFac_le_div (by omega) hn)
      exact hnone ⟨d, hcover d hdp hd2 hsq, hsq, hdvd⟩
  rw [hprime_iff, sieveKernel, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_two_pow_sub_one,
    decide_eq_true hi]
  have hspecial : (if lo = 0 then 1 else 0 : ℕ).testBit i = decide (lo + i = 0) := by
    by_cases hl : lo = 0
    · subst lo
      simp only [if_true, Nat.zero_add]
      rw [← Nat.pow_zero 2, Nat.testBit_two_pow]
      congr 1
      exact propext eq_comm
    · have hh : lo + i ≠ 0 := by omega
      simp [hl, hh]
  rw [hspecial]
  by_cases hz : lo + i = 0
  · have hno : (compositeKernel lo len trial).testBit i = false := by
      rw [← Bool.not_eq_true, hcomp]
      rintro ⟨d, hd, hs, _⟩
      have hp := (htrial d hd).1
      have hm := Nat.mul_le_mul_right d (show 1 ≤ d by omega)
      simp at hm
      omega
    simp [hi, hz, hno]
  · have hz' : 0 < lo + i := by omega
    rw [decide_eq_false hz]
    cases h : (compositeKernel lo len trial).testBit i <;> simp [hz']

private def indexBits (xs : List ℕ) : ℕ :=
  xs.foldl (fun bits i => bits ||| (1 <<< (i + 1))) 0

private lemma indexBits_get (xs : List ℕ) (i : ℕ) :
    (indexBits xs).testBit i = true ↔ ∃ j ∈ xs, i = j + 1 := by
  have go (xs : List ℕ) (bits : ℕ) :
      (xs.foldl (fun bits j => bits ||| (1 <<< (j + 1))) bits).testBit i = true ↔
        bits.testBit i = true ∨ ∃ j ∈ xs, i = j + 1 := by
    induction xs generalizing bits with
    | nil => simp
    | cons j xs ih =>
      rw [List.foldl_cons, ih]
      simp only [Nat.testBit_lor, Bool.or_eq_true, Nat.one_shiftLeft,
        Nat.testBit_two_pow, decide_eq_true_eq, List.mem_cons, or_and_right, exists_or, exists_eq_left,
        or_assoc, eq_comm (a := j + 1)]
  simp [indexBits, go]

private def trialSmall : List ℕ :=
  (List.range 102).filter (fun d => decide (3 ≤ d ∧ d % 2 = 1 ∧ d.Prime))

private lemma trialSmall_sound (d : ℕ) (hd : d ∈ trialSmall) : 3 ≤ d ∧ d % 2 = 1 := by
  simp [trialSmall] at hd
  omega

private lemma trialSmall_cover (i d : ℕ) (hi : i < 5100) (hp : d.Prime) (hn : d ≠ 2)
    (hs : d * d ≤ 2 * i + 1) : d ∈ trialSmall := by
  have hodd := Nat.odd_iff.mp (hp.odd_of_ne_two hn)
  have hlt : d < 102 := by
    by_contra! h
    have hk := Nat.mul_le_mul h h
    omega
  simp [trialSmall, hp, hlt, hodd, show 3 ≤ d by have := hp.two_le; omega]

-- Larger trial primes are represented by the index j for the odd number 2*(j+1)+1.
-- The list is checked against the small sieve by the kernel.
private def trialIndexPart0 : List ℕ := [0, 1, 2, 4, 5, 7, 8, 10, 13, 14, 17, 19, 20, 22, 25, 28, 29, 32, 34, 35, 38, 40, 43, 47, 49, 50, 52, 53, 55, 62, 64, 67, 68, 73, 74, 77, 80, 82, 85, 88, 89, 94, 95, 97, 98, 104, 110, 112, 113, 115, 118, 119, 124, 127, 130, 133, 134, 137, 139, 140, 145, 152, 154, 155, 157, 164, 167, 172, 173, 175, 178, 182, 185, 188, 190, 193, 197, 199, 203, 208, 209, 214, 215, 218, 220, 223, 227, 229, 230, 232, 238, 242, 244, 248, 250, 253, 259, 260, 269, 272, 277, 280, 283, 284, 287, 292, 295, 298, 299, 302, 305, 307, 308, 314, 319, 320, 322, 325, 328, 329]
private def trialIndexPart120 : List ℕ := [335, 337, 340, 344, 349, 353, 358, 362, 365, 368, 370, 374, 377, 379, 383, 385, 392, 397, 403, 404, 409, 410, 412, 413, 418, 425, 427, 428, 430, 437, 439, 440, 442, 452, 454, 458, 463, 467, 469, 472, 475, 482, 484, 487, 490, 494, 497, 503, 505, 508, 509, 514, 515, 518, 523, 524, 529, 530, 533, 542, 544, 545, 547, 550, 553, 557, 560, 563, 574, 575, 580, 584, 589, 592, 595, 599, 605, 607, 610, 613, 614, 617, 623, 628, 637, 638, 640, 643, 644, 647, 649, 650, 652, 658, 659, 662, 679, 682, 685, 689, 698, 703, 710, 712, 713, 715, 718, 722, 724, 725, 728, 734, 739, 740, 742, 743, 745, 748, 754, 760]
private def trialIndexPart240 : List ℕ := [764, 770, 773, 775, 778, 782, 784, 788, 790, 797, 799, 802, 803, 805, 808, 809, 812, 817, 827, 830, 832, 833, 845, 847, 848, 853, 859, 860, 865, 869, 872, 875, 878, 887, 890, 892, 893, 899, 904, 910, 914, 922, 929, 932, 934, 935, 937, 938, 943, 949, 952, 955, 964, 965, 973, 974, 985, 988, 992, 995, 997, 998, 1000, 1004, 1007, 1012, 1013, 1018, 1025, 1030, 1033, 1039, 1040, 1042, 1043, 1048, 1054, 1055, 1063, 1064, 1067, 1069, 1070, 1075, 1079, 1088, 1100, 1102, 1105, 1109, 1117, 1118, 1120, 1124, 1132, 1133, 1135, 1139, 1142, 1145, 1147, 1153, 1154, 1165, 1168, 1169, 1172, 1174, 1177, 1184, 1187, 1189, 1190, 1193, 1195, 1198, 1204, 1207, 1210, 1217]
private def trialIndexPart360 : List ℕ := [1219, 1222, 1228, 1232, 1235, 1237, 1250, 1259, 1264, 1268, 1270, 1273, 1274, 1277, 1288, 1294, 1295, 1303, 1307, 1309, 1315, 1322, 1327, 1328, 1330, 1334, 1337, 1340, 1342, 1343, 1345, 1348, 1352, 1354, 1355, 1358, 1363, 1364, 1369, 1373, 1375, 1382, 1387, 1393, 1394, 1397, 1399, 1400, 1408, 1415, 1417, 1420, 1424, 1427, 1429, 1438, 1442, 1447, 1450, 1453, 1457, 1462, 1468, 1475, 1477, 1480, 1483, 1484, 1498, 1499, 1504, 1508, 1510, 1517, 1519, 1523, 1529, 1532, 1538, 1540, 1543, 1553, 1558, 1559, 1567, 1580, 1582, 1583, 1589, 1592, 1594, 1600, 1603, 1607, 1609, 1613, 1624, 1625, 1627, 1628, 1634, 1648, 1649, 1652, 1655, 1658, 1660, 1663, 1664, 1670, 1672, 1678, 1679, 1684, 1685, 1693, 1694, 1702, 1705, 1715]
private def trialIndexPart480 : List ℕ := [1723, 1727, 1729, 1730, 1732, 1733, 1744, 1748, 1754, 1757, 1762, 1763, 1765, 1768, 1769, 1772, 1777, 1778, 1784, 1789, 1790, 1795, 1802, 1805, 1807, 1810, 1814, 1817, 1820, 1828, 1834, 1835, 1837, 1844, 1847, 1849, 1853, 1858, 1862, 1865, 1868, 1879, 1882, 1883, 1888, 1895, 1897, 1900, 1909, 1910, 1915, 1922, 1924, 1925, 1930, 1937, 1939, 1943, 1952, 1954, 1957, 1958, 1960, 1963, 1964, 1970, 1972, 1982, 1993, 1999, 2000, 2002, 2005, 2008, 2009, 2012, 2023, 2024, 2027, 2035, 2038, 2044, 2045, 2048, 2054, 2062, 2063, 2065, 2068, 2075, 2077, 2078, 2087, 2099, 2104, 2107, 2108, 2113, 2114, 2119, 2120, 2125, 2128, 2129, 2134, 2135, 2140, 2143, 2147, 2162, 2167, 2168, 2173, 2177, 2180, 2185, 2194, 2197, 2203, 2209]
private def trialIndexPart600 : List ℕ := [2210, 2219, 2222, 2224, 2227, 2230, 2239, 2240, 2245, 2252, 2255, 2257, 2258, 2260, 2272, 2273, 2279, 2282, 2290, 2294, 2297, 2300, 2309, 2317, 2318, 2320, 2323, 2324, 2327, 2330, 2335, 2338, 2344, 2350, 2359, 2360, 2363, 2365, 2374, 2378, 2390, 2392, 2393, 2395, 2398, 2399, 2405, 2407, 2414, 2429, 2434, 2437, 2443, 2450, 2453, 2458, 2464, 2465, 2467, 2470, 2474, 2477, 2482, 2483, 2485, 2492, 2495, 2498, 2500, 2503, 2504, 2509, 2510, 2518, 2524, 2528, 2537, 2539, 2542, 2548, 2549, 2552, 2555, 2558, 2572, 2575, 2582, 2584, 2588, 2593, 2597, 2603, 2612, 2614, 2615, 2617, 2629, 2635, 2638, 2639, 2647, 2650, 2653, 2660, 2665, 2672, 2674, 2689, 2692, 2695, 2698, 2702, 2705, 2707, 2708, 2714, 2717, 2719, 2720, 2723]
private def trialIndexPart720 : List ℕ := [2734, 2737, 2738, 2740, 2749, 2750, 2752, 2758, 2759, 2762, 2764, 2777, 2780, 2783, 2785, 2789, 2794, 2810, 2818, 2819, 2822, 2824, 2825, 2827, 2828, 2833, 2840, 2843, 2845, 2849, 2854, 2857, 2867, 2869, 2870, 2873, 2888, 2890, 2894, 2899, 2902, 2905, 2909, 2912, 2918, 2920, 2923, 2924, 2927, 2929, 2932, 2933, 2938, 2939, 2947, 2950, 2960, 2962, 2968, 2975, 2989, 2992, 3002, 3004, 3013, 3017, 3020, 3022, 3025, 3032, 3035, 3038, 3043, 3044, 3049, 3055, 3059, 3064, 3065, 3070, 3074, 3080, 3085, 3097, 3098, 3100, 3104, 3107, 3109, 3113, 3122, 3127, 3130, 3133, 3134, 3137, 3142, 3148, 3149, 3154, 3157, 3160, 3163, 3167, 3170, 3175, 3178, 3179, 3182, 3185, 3188, 3193, 3197, 3209, 3212, 3223, 3224, 3233, 3235, 3239]
private def trialIndexPart840 : List ℕ := [3244, 3259, 3263, 3272, 3274, 3275, 3280, 3283, 3284, 3287, 3289, 3298, 3302, 3308, 3317, 3325, 3328, 3329, 3335, 3338, 3343, 3344, 3349, 3350, 3353, 3358, 3365, 3367, 3379, 3380, 3388, 3389, 3394, 3395, 3400, 3410, 3412, 3413, 3415, 3419, 3427, 3430, 3433, 3434, 3440, 3448, 3452, 3454, 3457, 3472, 3473, 3478, 3479, 3482, 3484, 3487, 3490, 3494, 3497, 3499, 3505, 3508, 3512, 3518, 3520, 3527, 3533, 3538, 3550, 3553, 3559, 3562, 3563, 3574, 3578, 3587, 3592, 3595, 3602, 3604, 3605, 3608, 3613, 3617, 3620, 3622, 3625, 3640, 3647, 3652, 3653, 3659, 3664, 3665, 3673, 3674, 3683, 3695, 3704, 3707, 3715, 3724, 3727, 3728, 3737, 3739, 3742, 3743, 3748, 3752, 3757, 3760, 3763, 3767, 3769, 3772, 3773, 3778, 3779, 3785]
private def trialIndexPart960 : List ℕ := [3787, 3790, 3793, 3794, 3800, 3802, 3809, 3818, 3820, 3823, 3833, 3835, 3839, 3842, 3844, 3848, 3850, 3857, 3860, 3862, 3869, 3875, 3877, 3878, 3893, 3895, 3907, 3910, 3913, 3919, 3925, 3932, 3935, 3937, 3938, 3940, 3949, 3952, 3958, 3962, 3965, 3967, 3973, 3974, 3980, 3995, 4003, 4004, 4007, 4018, 4025, 4028, 4033, 4039, 4042, 4043, 4045, 4049, 4054, 4057, 4060, 4072, 4079, 4082, 4084, 4088, 4094, 4103, 4108, 4109, 4114, 4115, 4117, 4120, 4130, 4133, 4135, 4142, 4144, 4145, 4147, 4154, 4157, 4163, 4175, 4180, 4183, 4187, 4192, 4193, 4208, 4210, 4213, 4214, 4220, 4222, 4229, 4232, 4249, 4255, 4259, 4262, 4267, 4268, 4270, 4280, 4285, 4289, 4297, 4298, 4303, 4310, 4312, 4313, 4319, 4322, 4330, 4333, 4337, 4339]
private def trialIndexPart1080 : List ℕ := [4343, 4345, 4348, 4352, 4355, 4358, 4364, 4367, 4369, 4372, 4375, 4379, 4388, 4390, 4400, 4402, 4408, 4409, 4414, 4417, 4418, 4423, 4429, 4430, 4432, 4442, 4445, 4460, 4463, 4465, 4469, 4474, 4480, 4483, 4484, 4498, 4499, 4502, 4504, 4505, 4513, 4519, 4520, 4523, 4528, 4532, 4544, 4550, 4553, 4562, 4565, 4567, 4574, 4577, 4579, 4585, 4589, 4592, 4598, 4600, 4603, 4609, 4612, 4618, 4619, 4627, 4637, 4639, 4640, 4645, 4654, 4658, 4660, 4667, 4669, 4670, 4673, 4684, 4687, 4694, 4697, 4700, 4705, 4708, 4709, 4714, 4715, 4717, 4718, 4729, 4730, 4732, 4735, 4738, 4744, 4747, 4754, 4759, 4765, 4768, 4772, 4774, 4792, 4799, 4805, 4808, 4810, 4813, 4814, 4820, 4823, 4829, 4837, 4838, 4843, 4847, 4858, 4859, 4865, 4868]
private def trialIndexPart1200 : List ℕ := [4870, 4873, 4882, 4883, 4889, 4892, 4894, 4900, 4904, 4907, 4913, 4915, 4918, 4924, 4927, 4928, 4934, 4940, 4942, 4949, 4952, 4960, 4963, 4964, 4969, 4973, 4982, 4985, 5002, 5003, 5017, 5018, 5029, 5032, 5033, 5038, 5044, 5045, 5048, 5050, 5054, 5065, 5068, 5069, 5074, 5078, 5080, 5083, 5087, 5089, 5095]
private def trialIndices : List ℕ := trialIndexPart0 ++ trialIndexPart120 ++ trialIndexPart240 ++ trialIndexPart360 ++ trialIndexPart480 ++ trialIndexPart600 ++ trialIndexPart720 ++ trialIndexPart840 ++ trialIndexPart960 ++ trialIndexPart1080 ++ trialIndexPart1200

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem trialIndices_verified :
    indexBits trialIndices = sieveKernel 0 5100 trialSmall := by decide +kernel

private def trialLarge : List ℕ := trialIndices.map (fun i => 2 * (i + 1) + 1)

private lemma trialLarge_sound (d : ℕ) (hd : d ∈ trialLarge) : 3 ≤ d ∧ d % 2 = 1 := by
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hd
  omega

private lemma trialLarge_cover (d : ℕ) (hp : d.Prime) (hn : d ≠ 2) (h : d ≤ 10199) : d ∈ trialLarge := by
  have hodd := Nat.odd_iff.mp (hp.odd_of_ne_two hn)
  let i := d / 2
  have hi : i < 5100 := by dsimp [i]; omega
  have he : 2 * (0 + i) + 1 = d := by dsimp [i]; omega
  have hp' := (sieveKernel_spec 0 5100 trialSmall i trialSmall_sound
    (fun p hp hn hs => trialSmall_cover i p hi hp hn (by simpa using hs)) hi (by decide)).2 (he ▸ hp)
  rw [← trialIndices_verified, indexBits_get] at hp'
  obtain ⟨j, hj, he'⟩ := hp'
  exact List.mem_map.mpr ⟨j, hj, by rw [← he']; simpa using he⟩

private def primesWithin (a b : ℕ) : Finset ℕ := b.primesLE \ a.primesLE

private lemma mem_primesWithin {a b p : ℕ} : p ∈ primesWithin a b ↔ a < p ∧ p ≤ b ∧ p.Prime := by
  simp only [primesWithin, Finset.mem_sdiff, Nat.mem_primesLE]
  by_cases hp : p.Prime <;> simp [hp, Nat.not_le, and_comm]

private structure PrimeBin where
  lo : ℕ
  hi : ℕ
  count : ℕ

private def PrimeBin.Valid (bin : PrimeBin) : Prop :=
  bin.lo ≤ bin.hi ∧ bin.count = (primesWithin bin.lo bin.hi).card

private def countPrimeBin (base bits : ℕ) (bin : PrimeBin) : ℕ :=
  let start := (bin.lo + 1) / 2
  let stop := (bin.hi + 1) / 2
  bitCount (bits >>> (start - base)) (stop - start) 20 27 +
    if bin.lo < 2 ∧ 2 ≤ bin.hi then 1 else 0

private lemma countPrimeBin_spec (base len : ℕ) (bin : PrimeBin) (hab : bin.lo ≤ bin.hi)
    (hbase : base ≤ (bin.lo + 1) / 2) (hstop : (bin.hi + 1) / 2 ≤ base + len)
    (hcap : base + len ≤ 52000000) (hlen : len ≤ 4000000) :
    countPrimeBin base (sieveKernel base len trialLarge) bin = (primesWithin bin.lo bin.hi).card := by
  let start := (bin.lo + 1) / 2
  let stop := (bin.hi + 1) / 2
  have hab' : start ≤ stop := by dsimp [start, stop]; omega
  have hn : stop - start ≤ len := by omega
  unfold countPrimeBin
  change bitCount (sieveKernel base len trialLarge >>> (start - base)) (stop - start) 20 27 +
    (if bin.lo < 2 ∧ 2 ≤ bin.hi then 1 else 0) = _
  rw [bitCount_spec _ _ _ _ (by decide) (by omega) (by omega)]
  let f (i : ℕ) := 2 * (start + i) + 1
  have hf : Function.Injective f := by intro i j h; dsimp [f] at h; omega
  have hprime (i : ℕ) (hi : i < stop - start) :
      (sieveKernel base len trialLarge >>> (start - base)).testBit i = true ↔ (f i).Prime := by
    rw [Nat.testBit_shiftRight,
      sieveKernel_spec base len trialLarge (start - base + i) trialLarge_sound ?_ (by omega) (by omega)]
    · suffices base + (start - base + i) = start + i by simpa [f, this]
      omega
    · intro d hp htwo hsq
      apply trialLarge_cover d hp htwo
      by_contra! hh
      have hm := Nat.mul_le_mul hh hh
      omega
  have hsum (i : ℕ) (hi : i ∈ Finset.range (stop - start)) :
      (if (sieveKernel base len trialLarge >>> (start - base)).testBit i then 1 else 0) =
        if (f i).Prime then 1 else 0 := by
    exact if_congr (hprime i (Finset.mem_range.mp hi)) rfl rfl
  rw [Finset.sum_congr rfl hsum, Finset.sum_boole]
  let iset := (Finset.range (stop - start)).filter (fun i => (f i).Prime)
  have hset : iset.image f = (primesWithin bin.lo bin.hi).erase 2 := by
    ext p
    simp only [iset, Finset.mem_image, Finset.mem_filter, Finset.mem_range, Finset.mem_erase, mem_primesWithin]
    constructor
    · rintro ⟨i, ⟨hi, hp⟩, rfl⟩
      dsimp [f, start, stop] at *
      exact ⟨by omega, by omega, by omega, hp⟩
    · rintro ⟨h2, ha, hb, hp⟩
      have hodd := Nat.odd_iff.mp (hp.odd_of_ne_two h2)
      let i := p / 2 - start
      have he : f i = p := by dsimp [i, f, start]; omega
      exact ⟨i, ⟨by dsimp [i, start, stop]; omega, he ▸ hp⟩, he⟩
  change iset.card + _ = _
  rw [← Finset.card_image_of_injective iset hf, hset]
  by_cases h : bin.lo < 2 ∧ 2 ≤ bin.hi
  · have hm : 2 ∈ primesWithin bin.lo bin.hi := mem_primesWithin.mpr ⟨h.1, h.2, Nat.prime_two⟩
    rw [if_pos h, Finset.card_erase_of_mem hm, Nat.sub_add_cancel (Finset.card_pos.mpr ⟨2, hm⟩)]
  · have hm : 2 ∉ primesWithin bin.lo bin.hi := fun hm => h ⟨(mem_primesWithin.mp hm).1, (mem_primesWithin.mp hm).2.1⟩
    rw [if_neg h, Finset.erase_eq_of_notMem hm, Nat.add_zero]

private def checkPrimeBins (base len : ℕ) (bins : List PrimeBin) : Bool :=
  let bits := sieveKernel base len trialLarge
  decide (base + len ≤ 52000000 ∧ len ≤ 4000000) &&
  bins.all (fun bin => decide (bin.lo ≤ bin.hi ∧ base ≤ (bin.lo + 1) / 2 ∧
    (bin.hi + 1) / 2 ≤ base + len) && (countPrimeBin base bits bin == bin.count))

private lemma checkPrimeBins_sound {base len : ℕ} {bins : List PrimeBin}
    (h : checkPrimeBins base len bins = true) (bin : PrimeBin) (hm : bin ∈ bins) : bin.Valid := by
  simp only [checkPrimeBins, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hlo, hbase, hstop⟩, hcount⟩ := h.2 bin hm
  exact ⟨hlo, hcount.symm.trans (countPrimeBin_spec base len bin hlo hbase hstop h.1.1 h.1.2)⟩


private def kernelPrecision : ℕ := 2 ^ 48

private structure BinEstimate where
  count : ℕ
  inverse : ℕ
  inverseSquare : ℕ
  lowerLog : ℕ
  upperLog : ℕ

private def BinEstimate.zero : BinEstimate := ⟨0, 0, 0, 0, 0⟩

private def BinEstimate.add (x y : BinEstimate) : BinEstimate :=
  ⟨x.count + y.count, x.inverse + y.inverse, x.inverseSquare + y.inverseSquare,
    x.lowerLog + y.lowerLog, x.upperLog + y.upperLog⟩

private def BinEstimate.ValidOn (e : BinEstimate) (ps : Finset ℕ) : Prop :=
  e.count = ps.card ∧
  (∑ p ∈ ps, ceilDiv kernelPrecision p) ≤ e.inverse ∧
  (∑ p ∈ ps, ceilDiv kernelPrecision (p * p)) ≤ e.inverseSquare ∧
  e.lowerLog ≤ (∑ p ∈ ps, Nat.log2 p) ∧
  (∑ p ∈ ps, (2 : ℕ).clog p) ≤ e.upperLog

private lemma BinEstimate.valid_empty : BinEstimate.zero.ValidOn ∅ := by
  simp [BinEstimate.ValidOn, BinEstimate.zero]

private lemma BinEstimate.valid_union {x y : BinEstimate} {s t : Finset ℕ} (hd : Disjoint s t)
    (hx : x.ValidOn s) (hy : y.ValidOn t) : (x.add y).ValidOn (s ∪ t) := by
  obtain ⟨hxc, hx1, hx2, hx3, hx4⟩ := hx
  obtain ⟨hyc, hy1, hy2, hy3, hy4⟩ := hy
  simp only [BinEstimate.ValidOn, BinEstimate.add, Finset.card_union_of_disjoint hd,
    Finset.sum_union hd]
  exact ⟨by omega, Nat.add_le_add hx1 hy1, Nat.add_le_add hx2 hy2, Nat.add_le_add hx3 hy3,
    Nat.add_le_add hx4 hy4⟩

private lemma ceilDiv_antitone {a b n : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    ceilDiv n b ≤ ceilDiv n a :=
  (ceilDiv_le_iff (ha.trans_le hab)).2 (((ceilDiv_le_iff ha).1 le_rfl).trans
    (Nat.mul_le_mul_right _ hab))

private def PrimeBin.estimate (x : PrimeBin) : BinEstimate :=
  let start := x.lo + 1
  ⟨x.count, x.count * ceilDiv kernelPrecision start,
    x.count * ceilDiv kernelPrecision (start * start),
    x.count * start.log2, x.count * (2 : ℕ).clog x.hi⟩

private lemma PrimeBin.estimate_valid {bin : PrimeBin} (h : bin.Valid) :
    bin.estimate.ValidOn (primesWithin bin.lo bin.hi) := by
  obtain ⟨_, hc⟩ := h
  let ps := primesWithin bin.lo bin.hi
  have hmin (p : ℕ) (hp : p ∈ ps) : bin.lo + 1 ≤ p := (mem_primesWithin.mp hp).1
  have hmax (p : ℕ) (hp : p ∈ ps) : p ≤ bin.hi := (mem_primesWithin.mp hp).2.1
  refine ⟨hc, ?_, ?_, ?_, ?_⟩
  · change (∑ p ∈ ps, ceilDiv kernelPrecision p) ≤ bin.count * ceilDiv kernelPrecision (bin.lo + 1)
    rw [hc, ← Finset.sum_const_nat (fun _ _ => rfl)]
    exact Finset.sum_le_sum (fun p hp => ceilDiv_antitone (by omega) (hmin p hp))
  · change (∑ p ∈ ps, ceilDiv kernelPrecision (p * p)) ≤ bin.count * ceilDiv kernelPrecision ((bin.lo + 1) * (bin.lo + 1))
    rw [hc, ← Finset.sum_const_nat (fun _ _ => rfl)]
    exact Finset.sum_le_sum (fun p hp => ceilDiv_antitone (Nat.mul_pos (by omega) (by omega))
      (Nat.mul_le_mul (hmin p hp) (hmin p hp)))
  · change bin.count * (bin.lo + 1).log2 ≤ ∑ p ∈ ps, Nat.log2 p
    rw [hc, ← Finset.sum_const_nat (fun _ _ => rfl)]
    apply Finset.sum_le_sum
    intro p hp
    have hn := hmin p hp
    exact (Nat.le_log2 (by omega)).mpr ((Nat.log2_self_le (by omega)).trans hn)
  · change (∑ p ∈ ps, (2 : ℕ).clog p) ≤ bin.count * (2 : ℕ).clog bin.hi
    rw [hc, ← Finset.sum_const_nat (fun _ _ => rfl)]
    exact Finset.sum_le_sum (fun p hp => Nat.clog_mono_right 2 (hmax p hp))

private inductive PrimeTree where
  | leaf : PrimeBin → PrimeTree
  | branch : ℕ → ℕ → BinEstimate → PrimeTree → PrimeTree → PrimeTree

private def PrimeTree.lo : PrimeTree → ℕ
  | .leaf x => x.lo
  | .branch lo _ _ _ _ => lo

private def PrimeTree.hi : PrimeTree → ℕ
  | .leaf x => x.hi
  | .branch _ hi _ _ _ => hi

private def PrimeTree.estimate : PrimeTree → BinEstimate
  | .leaf x => x.estimate
  | .branch _ _ e _ _ => e

private def PrimeTree.Valid : PrimeTree → Prop
  | .leaf x => x.Valid
  | .branch lo hi e l r => l.Valid ∧ r.Valid ∧
      lo = l.lo ∧ l.hi = r.lo ∧ hi = r.hi ∧ e = l.estimate.add r.estimate

private lemma PrimeTree.ordered {t : PrimeTree} (h : t.Valid) : t.lo ≤ t.hi := by
  induction t with
  | leaf b => exact h.1
  | branch lo hi e l r ihl ihr =>
    obtain ⟨hl, hr, rfl, he, rfl, _⟩ := h
    exact (ihl hl).trans (he ▸ ihr hr)

private lemma primesWithin_split {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    primesWithin a c = primesWithin a b ∪ primesWithin b c := by
  ext p
  simp only [mem_primesWithin, Finset.mem_union]
  by_cases h : p.Prime <;> simp [h] <;> omega

private lemma primesWithin_disjoint (a b c : ℕ) : Disjoint (primesWithin a b) (primesWithin b c) := by
  rw [Finset.disjoint_left]
  intro p ha hb
  have h1 := (mem_primesWithin.mp ha).2.1
  have h2 := (mem_primesWithin.mp hb).1
  omega

private lemma PrimeTree.estimate_valid {t : PrimeTree} (h : t.Valid) :
    t.estimate.ValidOn (primesWithin t.lo t.hi) := by
  induction t with
  | leaf x => exact PrimeBin.estimate_valid h
  | branch lo hi e l r ihl ihr =>
    obtain ⟨hl, hr, rfl, he, rfl, rfl⟩ := h
    change (l.estimate.add r.estimate).ValidOn (primesWithin l.lo r.hi)
    rw [primesWithin_split (PrimeTree.ordered hl) (he ▸ PrimeTree.ordered hr)]
    have hright : r.estimate.ValidOn (primesWithin l.hi r.hi) := he.symm ▸ (ihr hr)
    exact BinEstimate.valid_union (primesWithin_disjoint l.lo l.hi r.hi) (ihl hl) hright

private def PrimeTree.query (a b : ℕ) (t : PrimeTree) : Option BinEstimate :=
  if a ≤ t.lo ∧ t.hi ≤ b then some t.estimate
  else if t.hi ≤ a ∨ b ≤ t.lo then some BinEstimate.zero
  else match t with
    | .leaf _ => none
    | .branch _ _ _ l r => do
      let le ← l.query a b
      let re ← r.query a b
      pure (le.add re)

private lemma PrimeTree.query_sound {a b : ℕ} {t : PrimeTree} (ht : t.Valid) {est : BinEstimate}
    (h : t.query a b = some est) : est.ValidOn ((primesWithin t.lo t.hi).filter (fun p => a < p ∧ p ≤ b)) := by
  induction t generalizing est with
  | leaf bin =>
    rw [PrimeTree.query] at h
    split at h
    · rename_i hfit
      cases h
      rw [Finset.filter_true_of_mem (fun p hp =>
        ⟨hfit.1.trans_lt (mem_primesWithin.mp hp).1, (mem_primesWithin.mp hp).2.1.trans hfit.2⟩)]
      exact PrimeTree.estimate_valid ht
    · split at h
      · rename_i hdis
        cases h
        have hempty : (primesWithin (PrimeTree.leaf bin).lo (PrimeTree.leaf bin).hi).filter
            (fun p => a < p ∧ p ≤ b) = ∅ := by
          ext p
          simp only [Finset.mem_filter, mem_primesWithin, Finset.notMem_empty, iff_false]
          omega
        rw [hempty]
        exact BinEstimate.valid_empty
      · contradiction
  | branch lo hi e l r lIH rIH =>
    rw [PrimeTree.query] at h
    split at h
    · rename_i hfit
      cases h
      rw [Finset.filter_true_of_mem (fun p hp =>
        ⟨hfit.1.trans_lt (mem_primesWithin.mp hp).1, (mem_primesWithin.mp hp).2.1.trans hfit.2⟩)]
      exact PrimeTree.estimate_valid ht
    · split at h
      · rename_i hdis
        cases h
        have hempty : (primesWithin (PrimeTree.branch lo hi e l r).lo (PrimeTree.branch lo hi e l r).hi).filter
            (fun p => a < p ∧ p ≤ b) = ∅ := by
          ext p
          simp only [Finset.mem_filter, mem_primesWithin, Finset.notMem_empty, iff_false]
          omega
        rw [hempty]
        exact BinEstimate.valid_empty
      · obtain ⟨hl, hr, rfl, he, rfl, rfl⟩ := ht
        cases hle : l.query a b with
        | none => simp [hle] at h
        | some le =>
          cases hre : r.query a b with
          | none => simp [hle, hre] at h
          | some re =>
            rw [hle, hre] at h
            change some (le.add re) = some est at h
            cases h
            change (le.add re).ValidOn ((primesWithin l.lo r.hi).filter _)
            rw [primesWithin_split (PrimeTree.ordered hl) (he ▸ PrimeTree.ordered hr), Finset.filter_union]
            refine BinEstimate.valid_union ?_ (lIH hl hle) ?_
            · exact (primesWithin_disjoint l.lo l.hi r.hi).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
            · exact he.symm ▸ rIH hr hre

private lemma PrimeTree.query_valid {a b : ℕ} {t : PrimeTree} (ht : t.Valid) {e : BinEstimate}
    (ha : t.lo ≤ a) (hb : b ≤ t.hi) (h : t.query a b = some e) : e.ValidOn (primesWithin a b) := by
  have hc := t.query_sound ht h
  have he : ((primesWithin t.lo t.hi).filter (fun p => a < p ∧ p ≤ b)) = primesWithin a b := by
    ext p
    simp only [Finset.mem_filter, mem_primesWithin]
    constructor
    · rintro ⟨⟨_, _, hp⟩, h1, h2⟩
      exact ⟨h1, h2, hp⟩
    · rintro ⟨h1, h2, hp⟩
      exact ⟨⟨ha.trans_lt h1, h2.trans hb, hp⟩, h1, h2⟩
  rwa [he] at hc

private def pairPrimeTrees : List PrimeTree → Option (List PrimeTree)
  | [] => some []
  | [x] => some [x]
  | l :: r :: rest =>
    if l.hi = r.lo then do
      let tail ← pairPrimeTrees rest
      pure (.branch l.lo r.hi (l.estimate.add r.estimate) l r :: tail)
    else none

private lemma pairPrimeTrees_valid {xs ys : List PrimeTree} (h : pairPrimeTrees xs = some ys)
    (hx : ∀ x ∈ xs, x.Valid) : ∀ y ∈ ys, y.Valid := by
  induction xs using pairPrimeTrees.induct generalizing ys with
  | case1 =>
    have he : ([] : List PrimeTree) = ys := Option.some.inj h
    subst ys
    simp
  | case2 t =>
    simp only [pairPrimeTrees, Option.some.injEq] at h
    subst ys
    exact hx
  | case3 l r rest he ih =>
    rw [pairPrimeTrees, if_pos he] at h
    cases hpair : pairPrimeTrees rest with
    | none => simp [hpair] at h
    | some tail =>
      rw [hpair] at h
      change some (.branch l.lo r.hi (l.estimate.add r.estimate) l r :: tail) = some ys at h
      cases h
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨hx l (by simp), hx r (by simp), rfl, he, rfl, rfl⟩
      · exact ih hpair (fun y hm => hx y (by simp [hm])) y hy
  | case4 l r rest hne => simp [pairPrimeTrees, hne] at h

private def buildPrimeTree : ℕ → List PrimeTree → Option PrimeTree
  | _, [] => none
  | _, [x] => some x
  | 0, _ :: _ :: _ => none
  | fuel + 1, x :: y :: xs => do
    let ys ← pairPrimeTrees (x :: y :: xs)
    buildPrimeTree fuel ys

private lemma buildPrimeTree_valid {fuel : ℕ} {xs : List PrimeTree} {t : PrimeTree}
    (h : buildPrimeTree fuel xs = some t) (hx : ∀ x ∈ xs, x.Valid) : t.Valid := by
  induction fuel generalizing xs with
  | zero =>
    cases xs with
    | nil => simp [buildPrimeTree] at h
    | cons x xs =>
      cases xs with
      | nil =>
        have he : x = t := Option.some.inj h
        exact he ▸ hx x (by simp)
      | cons y ys => simp [buildPrimeTree] at h
  | succ n ih =>
    cases xs with
    | nil => simp [buildPrimeTree] at h
    | cons x rest =>
      cases rest with
      | nil =>
        have hx' : x = t := by simpa [buildPrimeTree] using h
        exact hx' ▸ hx x (by simp)
      | cons y ys =>
        rw [buildPrimeTree] at h
        cases hpair : pairPrimeTrees (x :: y :: ys) with
        | none => simp [hpair] at h
        | some zs => exact ih (by simpa [hpair] using h) (pairPrimeTrees_valid hpair hx)


namespace Erdos1095.Effective

private lemma primesWithin_zero (b : ℕ) : primesWithin 0 b = b.primesLE := by
  ext p
  simp only [mem_primesWithin, Nat.mem_primesLE]
  exact ⟨fun h => h.2, fun h => ⟨h.2.pos, h⟩⟩

private lemma filteredPrimeSum {a b B : ℕ} (hb : b ≤ B) (f : ℕ → ℕ) :
    filteredSum f (fun p => decide (a < p ∧ p ≤ b)) (certificatePrimes B) =
      ∑ p ∈ primesWithin a b, f p := by
  unfold filteredSum
  rw [← List.sum_toFinset _ ((certificatePrimes_nodup B).filter _)]
  congr 1
  ext p
  simp only [List.mem_toFinset, List.mem_filter, certificatePrimes_mem, Nat.mem_primesLE,
    decide_eq_true_eq, mem_primesWithin]
  exact ⟨fun h => ⟨h.2.1, h.2.2, h.1.2⟩,
    fun h => ⟨⟨h.2.1.trans hb, h.2.2⟩, h.1, h.2.1⟩⟩

private lemma fixedRoundedQuotient (p : ℕ) : ceilDiv kernelPrecision p = roundedQuotient blockPrecision p := by
  by_cases hp : p = 0
  · simp [hp, ceilDiv, roundedQuotient]
  · unfold ceilDiv roundedQuotient kernelPrecision blockPrecision
    rw [Nat.add_sub_assoc (show 1 ≤ p by omega)]

private def checkKernelBlock (tree : PrimeTree) (row : BlockCertificate) : Bool :=
  let ⟨a, b, y, z, m, H⟩ := row
  decide (b ≤ tree.hi ∧ 3 ≤ a ∧ a ≤ b ∧ 3 ≤ y ∧ y ≤ z ∧ z ≤ a ∧ 2 * b < (y + 1) * (y + 1) ∧
    b ≤ 2 * z ∧ 2 * (b + 1) ≤ 3 * (z + 1) ∧ 1 ≤ m ∧
    2 * (6 * m - 1) * (b.log2 + 1) + 5 * m + 2 ≤ H) &&
  match tree.query y b, tree.query z a, tree.query 0 y with
  | some eyb, some eza, some e0y =>
    decide (b * eyb.inverseSquare + ((b + 1) * eza.inverse - blockPrecision * eza.count) ≤
      m * blockPrecision) && decide (H + e0y.upperLog ≤ eza.lowerLog)
  | _, _, _ => false

private lemma checkKernelBlock_sound {tree : PrimeTree} (ht : tree.Valid) (hlo : tree.lo = 0)
    {row : BlockCertificate} (hc : checkKernelBlock tree row = true) : checkBlock row = true := by
  obtain ⟨a, b, y, z, m, H⟩ := row
  simp only [checkKernelBlock, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨hB, h3, hab, hy, hyz, hza, hsq, htop, hhalf, hm, hbits⟩, hcalc⟩ := hc
  cases hyb : tree.query y b with
  | none => simp [hyb] at hcalc
  | some eyb =>
    cases hzb : tree.query z a with
    | none => simp [hyb, hzb] at hcalc
    | some eza =>
      cases h0y : tree.query 0 y with
      | none => simp [hyb, hzb, h0y] at hcalc
      | some e0y =>
        simp only [hyb, hzb, h0y, Bool.and_eq_true, decide_eq_true_eq] at hcalc
        have eyb' := tree.query_valid ht (by omega) hB hyb
        have eza' := tree.query_valid ht (by omega) (hab.trans hB) hzb
        have e0y' := tree.query_valid ht (by omega) (hyz.trans (hza.trans (hab.trans hB))) h0y
        simp only [checkBlock, Bool.and_eq_true, decide_eq_true_eq, sum_primesAbove, sum_certificatePrimes]
        refine ⟨⟨⟨h3, hab, hy, hyz, hsq, htop, hhalf, hm,
          by simpa only [Nat.log2_eq_log_two] using hbits⟩, ?_⟩, ?_⟩
        · change (∑ p ∈ primesWithin y b, blockWeight ⟨a,b,y,z,m,H⟩ p) ≤ m * blockPrecision
          have hraw := aggregateRoundedWeight (certificatePrimes b) a b y z blockPrecision hyz hab
            (fun p hp => (Nat.mem_primesLE.mp (certificatePrimes_mem.mp hp)).2.pos)
          rw [filteredPrimeSum (le_refl b), filteredPrimeSum (le_refl b), filteredPrimeSum hab,
            filteredPrimeSum hab, Finset.sum_const, nsmul_eq_mul, mul_one] at hraw
          apply hraw.trans
          refine le_trans ?_ hcalc.1
          apply Nat.add_le_add
          · apply Nat.mul_le_mul_left
            simpa only [fixedRoundedQuotient] using eyb'.2.2.1
          · rw [eza'.1]
            apply Nat.sub_le_sub_right
            apply Nat.mul_le_mul_left
            simpa only [fixedRoundedQuotient] using eza'.2.1
        · change H + (∑ p ∈ y.primesLE, (2 : ℕ).clog p) ≤ ∑ p ∈ primesWithin z a, (2 : ℕ).log p
          rw [← primesWithin_zero y]
          have hf := (Nat.add_le_add_left e0y'.2.2.2.2 H).trans (hcalc.2.trans eza'.2.2.2.1)
          simpa only [Nat.log2_eq_log_two] using hf

private def checkKernelBlockRows (tree : PrimeTree) (finish : ℕ) : ℕ → List BlockCertificate → Bool
  | start, [] => decide (finish ≤ start)
  | start, row :: rows => (row.lo == start) && checkKernelBlock tree row &&
      checkKernelBlockRows tree finish (row.hi + 1) rows

private lemma checkKernelBlockRows_sound {tree : PrimeTree} (ht : tree.Valid) (hzero : tree.lo = 0)
    {rows : List BlockCertificate} {start finish k : ℕ}
    (h : checkKernelBlockRows tree finish start rows = true) (hstart : start ≤ k) (hfinish : k < finish) :
    ∃ n : ℕ, k + 1 < n ∧ n < Nat.lcmUpto k ∧ ∀ p : ℕ, p.Prime → p ∣ n.choose k → k < p := by
  induction rows generalizing start with
  | nil => simp [checkKernelBlockRows] at h; omega
  | cons row rows ih =>
    simp only [checkKernelBlockRows, Bool.and_eq_true, beq_iff_eq] at h
    by_cases hk : k ≤ row.hi
    · exact checkBlock_sound (checkKernelBlock_sound ht hzero h.1.2) (h.1.1 ▸ hstart) hk
    · exact ih h.2 (by omega)

private def kernelPrimeTree (bins : List PrimeBin) : Option PrimeTree :=
  buildPrimeTree 20 (bins.map PrimeTree.leaf)

private def checkKernelWide (bins : List PrimeBin) (start finish : ℕ) (rows : List BlockCertificate) : Bool :=
  match kernelPrimeTree bins with
  | some tree => (tree.lo == 0) && checkKernelBlockRows tree finish start rows
  | none => false

private lemma checkKernelWide_sound {bins : List PrimeBin} (hb : ∀ b ∈ bins, b.Valid)
    {rows : List BlockCertificate} {start finish k : ℕ}
    (h : checkKernelWide bins start finish rows = true) (hstart : start ≤ k) (hfinish : k < finish) :
    ∃ n : ℕ, k + 1 < n ∧ n < Nat.lcmUpto k ∧ ∀ p : ℕ, p.Prime → p ∣ n.choose k → k < p := by
  unfold checkKernelWide at h
  cases ht : kernelPrimeTree bins with
  | none => simp [ht] at h
  | some tree =>
    simp only [ht, Bool.and_eq_true, beq_iff_eq] at h
    have hvalid := buildPrimeTree_valid ht (by
      intro t hm
      obtain ⟨bin, hin, rfl⟩ := List.mem_map.mp hm
      exact hb bin hin)
    exact checkKernelBlockRows_sound hvalid h.1 h.2 hstart hfinish

end Erdos1095.Effective

set_option Elab.async false

private def countBins0 : List PrimeBin := [
  ⟨0, 1, 0⟩,
  ⟨1, 2, 1⟩,
  ⟨2, 3, 1⟩,
  ⟨3, 4, 0⟩,
  ⟨4, 5, 1⟩,
  ⟨5, 6, 0⟩,
  ⟨6, 7, 1⟩,
  ⟨7, 8, 0⟩,
  ⟨8, 9, 0⟩,
  ⟨9, 10, 0⟩,
  ⟨10, 11, 1⟩,
  ⟨11, 12, 0⟩,
  ⟨12, 13, 1⟩,
  ⟨13, 14, 0⟩,
  ⟨14, 15, 0⟩,
  ⟨15, 16, 0⟩,
  ⟨16, 17, 1⟩,
  ⟨17, 18, 0⟩,
  ⟨18, 19, 1⟩,
  ⟨19, 20, 0⟩,
  ⟨20, 21, 0⟩,
  ⟨21, 22, 0⟩,
  ⟨22, 23, 1⟩,
  ⟨23, 24, 0⟩,
  ⟨24, 25, 0⟩,
  ⟨25, 26, 0⟩,
  ⟨26, 27, 0⟩,
  ⟨27, 28, 0⟩,
  ⟨28, 29, 1⟩,
  ⟨29, 30, 0⟩,
  ⟨30, 31, 1⟩,
  ⟨31, 32, 0⟩,
  ⟨32, 33, 0⟩,
  ⟨33, 34, 0⟩,
  ⟨34, 35, 0⟩,
  ⟨35, 36, 0⟩,
  ⟨36, 37, 1⟩,
  ⟨37, 38, 0⟩,
  ⟨38, 39, 0⟩,
  ⟨39, 40, 0⟩,
  ⟨40, 41, 1⟩,
  ⟨41, 42, 0⟩,
  ⟨42, 43, 1⟩,
  ⟨43, 44, 0⟩,
  ⟨44, 45, 0⟩,
  ⟨45, 46, 0⟩,
  ⟨46, 47, 1⟩,
  ⟨47, 48, 0⟩,
  ⟨48, 49, 0⟩,
  ⟨49, 50, 0⟩,
  ⟨50, 51, 0⟩,
  ⟨51, 52, 0⟩,
  ⟨52, 53, 1⟩,
  ⟨53, 54, 0⟩,
  ⟨54, 55, 0⟩,
  ⟨55, 56, 0⟩,
  ⟨56, 57, 0⟩,
  ⟨57, 58, 0⟩,
  ⟨58, 59, 1⟩,
  ⟨59, 60, 0⟩,
  ⟨60, 61, 1⟩,
  ⟨61, 62, 0⟩,
  ⟨62, 63, 0⟩,
  ⟨63, 64, 0⟩,
  ⟨64, 65, 0⟩,
  ⟨65, 66, 0⟩,
  ⟨66, 67, 1⟩,
  ⟨67, 68, 0⟩,
  ⟨68, 69, 0⟩,
  ⟨69, 70, 0⟩,
  ⟨70, 71, 1⟩,
  ⟨71, 72, 0⟩,
  ⟨72, 73, 1⟩,
  ⟨73, 74, 0⟩,
  ⟨74, 75, 0⟩,
  ⟨75, 76, 0⟩,
  ⟨76, 77, 0⟩,
  ⟨77, 78, 0⟩,
  ⟨78, 79, 1⟩,
  ⟨79, 80, 0⟩,
  ⟨80, 81, 0⟩,
  ⟨81, 82, 0⟩,
  ⟨82, 83, 1⟩,
  ⟨83, 84, 0⟩,
  ⟨84, 85, 0⟩,
  ⟨85, 86, 0⟩,
  ⟨86, 87, 0⟩,
  ⟨87, 88, 0⟩,
  ⟨88, 89, 1⟩,
  ⟨89, 90, 0⟩,
  ⟨90, 91, 0⟩,
  ⟨91, 92, 0⟩,
  ⟨92, 93, 0⟩,
  ⟨93, 94, 0⟩,
  ⟨94, 95, 0⟩,
  ⟨95, 96, 0⟩,
  ⟨96, 97, 1⟩,
  ⟨97, 98, 0⟩,
  ⟨98, 99, 0⟩,
  ⟨99, 100, 0⟩,
  ⟨100, 101, 1⟩,
  ⟨101, 102, 0⟩,
  ⟨102, 103, 1⟩,
  ⟨103, 104, 0⟩,
  ⟨104, 105, 0⟩,
  ⟨105, 106, 0⟩,
  ⟨106, 107, 1⟩,
  ⟨107, 108, 0⟩,
  ⟨108, 109, 1⟩,
  ⟨109, 110, 0⟩,
  ⟨110, 111, 0⟩,
  ⟨111, 112, 0⟩,
  ⟨112, 113, 1⟩,
  ⟨113, 114, 0⟩,
  ⟨114, 115, 0⟩,
  ⟨115, 116, 0⟩,
  ⟨116, 117, 0⟩,
  ⟨117, 118, 0⟩,
  ⟨118, 119, 0⟩,
  ⟨119, 120, 0⟩,
  ⟨120, 121, 0⟩,
  ⟨121, 122, 0⟩,
  ⟨122, 123, 0⟩,
  ⟨123, 124, 0⟩,
  ⟨124, 125, 0⟩,
  ⟨125, 126, 0⟩,
  ⟨126, 127, 1⟩,
  ⟨127, 128, 0⟩,
  ⟨128, 129, 0⟩,
  ⟨129, 130, 0⟩,
  ⟨130, 131, 1⟩,
  ⟨131, 132, 0⟩,
  ⟨132, 133, 0⟩,
  ⟨133, 134, 0⟩,
  ⟨134, 135, 0⟩,
  ⟨135, 136, 0⟩,
  ⟨136, 137, 1⟩,
  ⟨137, 138, 0⟩,
  ⟨138, 139, 1⟩,
  ⟨139, 140, 0⟩,
  ⟨140, 141, 0⟩,
  ⟨141, 142, 0⟩,
  ⟨142, 143, 0⟩,
  ⟨143, 144, 0⟩,
  ⟨144, 145, 0⟩,
  ⟨145, 146, 0⟩,
  ⟨146, 147, 0⟩,
  ⟨147, 148, 0⟩,
  ⟨148, 149, 1⟩,
  ⟨149, 150, 0⟩,
  ⟨150, 151, 1⟩,
  ⟨151, 152, 0⟩,
  ⟨152, 153, 0⟩,
  ⟨153, 154, 0⟩,
  ⟨154, 155, 0⟩,
  ⟨155, 156, 0⟩,
  ⟨156, 157, 1⟩,
  ⟨157, 158, 0⟩,
  ⟨158, 159, 0⟩,
  ⟨159, 160, 0⟩,
  ⟨160, 161, 0⟩,
  ⟨161, 162, 0⟩,
  ⟨162, 163, 1⟩,
  ⟨163, 164, 0⟩,
  ⟨164, 165, 0⟩,
  ⟨165, 166, 0⟩,
  ⟨166, 167, 1⟩,
  ⟨167, 168, 0⟩,
  ⟨168, 169, 0⟩,
  ⟨169, 170, 0⟩,
  ⟨170, 171, 0⟩,
  ⟨171, 172, 0⟩,
  ⟨172, 173, 1⟩,
  ⟨173, 174, 0⟩,
  ⟨174, 175, 0⟩,
  ⟨175, 176, 0⟩,
  ⟨176, 177, 0⟩,
  ⟨177, 178, 0⟩,
  ⟨178, 179, 1⟩,
  ⟨179, 180, 0⟩]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem countBins0_verified : checkPrimeBins 0 90 countBins0 = true := by
  decide +kernel

private def countBins1 : List PrimeBin := [
  ⟨180, 181, 1⟩,
  ⟨181, 182, 0⟩,
  ⟨182, 183, 0⟩,
  ⟨183, 184, 0⟩,
  ⟨184, 185, 0⟩,
  ⟨185, 186, 0⟩,
  ⟨186, 187, 0⟩,
  ⟨187, 188, 0⟩,
  ⟨188, 189, 0⟩,
  ⟨189, 190, 0⟩,
  ⟨190, 191, 1⟩,
  ⟨191, 192, 0⟩,
  ⟨192, 193, 1⟩,
  ⟨193, 194, 0⟩,
  ⟨194, 195, 0⟩,
  ⟨195, 196, 0⟩,
  ⟨196, 197, 1⟩,
  ⟨197, 198, 0⟩,
  ⟨198, 199, 1⟩,
  ⟨199, 200, 0⟩,
  ⟨200, 201, 0⟩,
  ⟨201, 202, 0⟩,
  ⟨202, 203, 0⟩,
  ⟨203, 204, 0⟩,
  ⟨204, 205, 0⟩,
  ⟨205, 206, 0⟩,
  ⟨206, 207, 0⟩,
  ⟨207, 208, 0⟩,
  ⟨208, 209, 0⟩,
  ⟨209, 210, 0⟩,
  ⟨210, 211, 1⟩,
  ⟨211, 212, 0⟩,
  ⟨212, 213, 0⟩,
  ⟨213, 214, 0⟩,
  ⟨214, 215, 0⟩,
  ⟨215, 216, 0⟩,
  ⟨216, 217, 0⟩,
  ⟨217, 218, 0⟩,
  ⟨218, 219, 0⟩,
  ⟨219, 220, 0⟩,
  ⟨220, 221, 0⟩,
  ⟨221, 222, 0⟩,
  ⟨222, 223, 1⟩,
  ⟨223, 224, 0⟩,
  ⟨224, 225, 0⟩,
  ⟨225, 226, 0⟩,
  ⟨226, 227, 1⟩,
  ⟨227, 228, 0⟩,
  ⟨228, 229, 1⟩,
  ⟨229, 230, 0⟩,
  ⟨230, 231, 0⟩,
  ⟨231, 232, 0⟩,
  ⟨232, 233, 1⟩,
  ⟨233, 234, 0⟩,
  ⟨234, 235, 0⟩,
  ⟨235, 236, 0⟩,
  ⟨236, 237, 0⟩,
  ⟨237, 238, 0⟩,
  ⟨238, 239, 1⟩,
  ⟨239, 240, 0⟩,
  ⟨240, 241, 1⟩,
  ⟨241, 242, 0⟩,
  ⟨242, 243, 0⟩,
  ⟨243, 244, 0⟩,
  ⟨244, 245, 0⟩,
  ⟨245, 246, 0⟩,
  ⟨246, 247, 0⟩,
  ⟨247, 248, 0⟩,
  ⟨248, 249, 0⟩,
  ⟨249, 250, 0⟩,
  ⟨250, 251, 1⟩,
  ⟨251, 252, 0⟩,
  ⟨252, 253, 0⟩,
  ⟨253, 254, 0⟩,
  ⟨254, 255, 0⟩,
  ⟨255, 256, 0⟩,
  ⟨256, 258, 1⟩,
  ⟨258, 260, 0⟩,
  ⟨260, 262, 0⟩,
  ⟨262, 264, 1⟩,
  ⟨264, 266, 0⟩,
  ⟨266, 268, 0⟩,
  ⟨268, 270, 1⟩,
  ⟨270, 272, 1⟩,
  ⟨272, 274, 0⟩,
  ⟨274, 276, 0⟩,
  ⟨276, 278, 1⟩,
  ⟨278, 280, 0⟩,
  ⟨280, 282, 1⟩,
  ⟨282, 284, 1⟩,
  ⟨284, 286, 0⟩,
  ⟨286, 288, 0⟩,
  ⟨288, 290, 0⟩,
  ⟨290, 292, 0⟩,
  ⟨292, 294, 1⟩,
  ⟨294, 296, 0⟩,
  ⟨296, 298, 0⟩,
  ⟨298, 300, 0⟩,
  ⟨300, 302, 0⟩,
  ⟨302, 304, 0⟩,
  ⟨304, 306, 0⟩,
  ⟨306, 308, 1⟩,
  ⟨308, 310, 0⟩,
  ⟨310, 312, 1⟩,
  ⟨312, 314, 1⟩,
  ⟨314, 316, 0⟩,
  ⟨316, 318, 1⟩,
  ⟨318, 320, 0⟩,
  ⟨320, 322, 0⟩,
  ⟨322, 324, 0⟩,
  ⟨324, 326, 0⟩,
  ⟨326, 328, 0⟩,
  ⟨328, 330, 0⟩,
  ⟨330, 332, 1⟩,
  ⟨332, 334, 0⟩,
  ⟨334, 336, 0⟩,
  ⟨336, 338, 1⟩,
  ⟨338, 340, 0⟩,
  ⟨340, 342, 0⟩,
  ⟨342, 344, 0⟩,
  ⟨344, 346, 0⟩,
  ⟨346, 348, 1⟩,
  ⟨348, 350, 1⟩,
  ⟨350, 352, 0⟩,
  ⟨352, 354, 1⟩,
  ⟨354, 356, 0⟩,
  ⟨356, 358, 0⟩,
  ⟨358, 360, 1⟩,
  ⟨360, 362, 0⟩,
  ⟨362, 364, 0⟩,
  ⟨364, 366, 0⟩,
  ⟨366, 368, 1⟩,
  ⟨368, 370, 0⟩,
  ⟨370, 372, 0⟩,
  ⟨372, 374, 1⟩,
  ⟨374, 376, 0⟩,
  ⟨376, 378, 0⟩,
  ⟨378, 380, 1⟩,
  ⟨380, 382, 0⟩,
  ⟨382, 384, 1⟩,
  ⟨384, 387, 0⟩,
  ⟨387, 390, 1⟩,
  ⟨390, 393, 0⟩,
  ⟨393, 396, 0⟩,
  ⟨396, 399, 1⟩,
  ⟨399, 402, 1⟩,
  ⟨402, 405, 0⟩,
  ⟨405, 408, 0⟩,
  ⟨408, 411, 1⟩,
  ⟨411, 414, 0⟩,
  ⟨414, 417, 0⟩,
  ⟨417, 420, 1⟩,
  ⟨420, 423, 1⟩,
  ⟨423, 426, 0⟩,
  ⟨426, 429, 0⟩,
  ⟨429, 432, 1⟩,
  ⟨432, 435, 1⟩,
  ⟨435, 438, 0⟩,
  ⟨438, 441, 1⟩,
  ⟨441, 444, 1⟩,
  ⟨444, 447, 0⟩,
  ⟨447, 450, 1⟩,
  ⟨450, 453, 0⟩,
  ⟨453, 456, 0⟩,
  ⟨456, 459, 1⟩,
  ⟨459, 462, 1⟩,
  ⟨462, 465, 1⟩,
  ⟨465, 468, 1⟩,
  ⟨468, 471, 0⟩,
  ⟨471, 474, 0⟩,
  ⟨474, 477, 0⟩,
  ⟨477, 480, 1⟩,
  ⟨480, 483, 0⟩,
  ⟨483, 486, 0⟩,
  ⟨486, 489, 1⟩,
  ⟨489, 492, 1⟩,
  ⟨492, 495, 0⟩,
  ⟨495, 498, 0⟩,
  ⟨498, 501, 1⟩,
  ⟨501, 504, 1⟩]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem countBins1_verified : checkPrimeBins 90 162 countBins1 = true := by
  decide +kernel

private def countBins2 : List PrimeBin := [
  ⟨504, 507, 0⟩,
  ⟨507, 510, 1⟩,
  ⟨510, 511, 0⟩,
  ⟨511, 512, 0⟩,
  ⟨512, 513, 0⟩,
  ⟨513, 517, 0⟩,
  ⟨517, 521, 1⟩,
  ⟨521, 525, 1⟩,
  ⟨525, 529, 0⟩,
  ⟨529, 533, 0⟩,
  ⟨533, 537, 0⟩,
  ⟨537, 541, 1⟩,
  ⟨541, 545, 0⟩,
  ⟨545, 549, 1⟩,
  ⟨549, 553, 0⟩,
  ⟨553, 557, 1⟩,
  ⟨557, 561, 0⟩,
  ⟨561, 565, 1⟩,
  ⟨565, 569, 1⟩,
  ⟨569, 573, 1⟩,
  ⟨573, 577, 1⟩,
  ⟨577, 581, 0⟩,
  ⟨581, 585, 0⟩,
  ⟨585, 589, 1⟩,
  ⟨589, 593, 1⟩,
  ⟨593, 597, 0⟩,
  ⟨597, 601, 2⟩,
  ⟨601, 605, 0⟩,
  ⟨605, 609, 1⟩,
  ⟨609, 613, 1⟩,
  ⟨613, 617, 1⟩,
  ⟨617, 621, 1⟩,
  ⟨621, 625, 0⟩,
  ⟨625, 629, 0⟩,
  ⟨629, 633, 1⟩,
  ⟨633, 637, 0⟩,
  ⟨637, 641, 1⟩,
  ⟨641, 646, 1⟩,
  ⟨646, 651, 1⟩,
  ⟨651, 656, 1⟩,
  ⟨656, 661, 2⟩,
  ⟨661, 666, 0⟩,
  ⟨666, 671, 0⟩,
  ⟨671, 676, 1⟩,
  ⟨676, 681, 1⟩,
  ⟨681, 686, 1⟩,
  ⟨686, 691, 1⟩,
  ⟨691, 696, 0⟩,
  ⟨696, 701, 1⟩,
  ⟨701, 706, 0⟩,
  ⟨706, 711, 1⟩,
  ⟨711, 716, 0⟩,
  ⟨716, 721, 1⟩,
  ⟨721, 726, 0⟩,
  ⟨726, 731, 1⟩,
  ⟨731, 736, 1⟩,
  ⟨736, 741, 1⟩,
  ⟨741, 746, 1⟩,
  ⟨746, 751, 1⟩,
  ⟨751, 756, 0⟩,
  ⟨756, 761, 2⟩,
  ⟨761, 766, 0⟩,
  ⟨766, 771, 1⟩,
  ⟨771, 777, 1⟩,
  ⟨777, 783, 0⟩,
  ⟨783, 789, 1⟩,
  ⟨789, 795, 0⟩,
  ⟨795, 801, 1⟩,
  ⟨801, 807, 0⟩,
  ⟨807, 813, 2⟩,
  ⟨813, 819, 0⟩,
  ⟨819, 825, 2⟩,
  ⟨825, 831, 2⟩,
  ⟨831, 837, 0⟩,
  ⟨837, 843, 1⟩,
  ⟨843, 849, 0⟩,
  ⟨849, 855, 1⟩,
  ⟨855, 861, 2⟩,
  ⟨861, 867, 1⟩,
  ⟨867, 873, 0⟩,
  ⟨873, 879, 1⟩,
  ⟨879, 885, 2⟩,
  ⟨885, 891, 1⟩,
  ⟨891, 897, 0⟩,
  ⟨897, 904, 0⟩,
  ⟨904, 911, 2⟩,
  ⟨911, 918, 0⟩,
  ⟨918, 925, 1⟩,
  ⟨925, 932, 1⟩,
  ⟨932, 939, 1⟩,
  ⟨939, 946, 1⟩,
  ⟨946, 953, 2⟩,
  ⟨953, 960, 0⟩,
  ⟨960, 967, 1⟩,
  ⟨967, 974, 1⟩,
  ⟨974, 981, 1⟩,
  ⟨981, 988, 1⟩,
  ⟨988, 995, 1⟩,
  ⟨995, 1002, 1⟩,
  ⟨1002, 1009, 1⟩,
  ⟨1009, 1016, 1⟩,
  ⟨1016, 1023, 2⟩,
  ⟨1023, 1024, 0⟩,
  ⟨1024, 1030, 0⟩,
  ⟨1030, 1038, 2⟩,
  ⟨1038, 1046, 1⟩,
  ⟨1046, 1054, 2⟩,
  ⟨1054, 1062, 1⟩,
  ⟨1062, 1070, 2⟩,
  ⟨1070, 1078, 0⟩,
  ⟨1078, 1086, 0⟩,
  ⟨1086, 1094, 3⟩,
  ⟨1094, 1102, 1⟩,
  ⟨1102, 1110, 2⟩,
  ⟨1110, 1118, 1⟩,
  ⟨1118, 1126, 1⟩,
  ⟨1126, 1134, 1⟩,
  ⟨1134, 1142, 0⟩,
  ⟨1142, 1150, 0⟩,
  ⟨1150, 1158, 2⟩,
  ⟨1158, 1167, 1⟩,
  ⟨1167, 1176, 1⟩,
  ⟨1176, 1185, 1⟩,
  ⟨1185, 1194, 2⟩,
  ⟨1194, 1203, 1⟩,
  ⟨1203, 1212, 0⟩,
  ⟨1212, 1221, 2⟩,
  ⟨1221, 1230, 2⟩,
  ⟨1230, 1239, 2⟩,
  ⟨1239, 1248, 0⟩,
  ⟨1248, 1257, 1⟩,
  ⟨1257, 1266, 1⟩,
  ⟨1266, 1275, 0⟩,
  ⟨1275, 1284, 3⟩,
  ⟨1284, 1294, 2⟩,
  ⟨1294, 1304, 3⟩,
  ⟨1304, 1314, 1⟩,
  ⟨1314, 1324, 2⟩,
  ⟨1324, 1334, 1⟩,
  ⟨1334, 1344, 0⟩,
  ⟨1344, 1354, 0⟩,
  ⟨1354, 1364, 1⟩,
  ⟨1364, 1374, 2⟩,
  ⟨1374, 1384, 1⟩,
  ⟨1384, 1388, 0⟩,
  ⟨1388, 1394, 0⟩,
  ⟨1394, 1395, 0⟩,
  ⟨1395, 1402, 1⟩,
  ⟨1402, 1404, 0⟩,
  ⟨1404, 1409, 1⟩,
  ⟨1409, 1414, 0⟩,
  ⟨1414, 1416, 0⟩,
  ⟨1416, 1424, 1⟩,
  ⟨1424, 1425, 0⟩,
  ⟨1425, 1431, 2⟩,
  ⟨1431, 1436, 1⟩,
  ⟨1436, 1438, 0⟩,
  ⟨1438, 1445, 1⟩,
  ⟨1445, 1447, 1⟩,
  ⟨1447, 1452, 1⟩,
  ⟨1452, 1458, 1⟩,
  ⟨1458, 1460, 1⟩,
  ⟨1460, 1467, 0⟩,
  ⟨1467, 1469, 0⟩,
  ⟨1469, 1474, 1⟩,
  ⟨1474, 1480, 0⟩,
  ⟨1480, 1482, 1⟩,
  ⟨1482, 1489, 3⟩,
  ⟨1489, 1491, 0⟩,
  ⟨1491, 1496, 1⟩,
  ⟨1496, 1502, 1⟩,
  ⟨1502, 1504, 0⟩,
  ⟨1504, 1511, 1⟩,
  ⟨1511, 1513, 0⟩,
  ⟨1513, 1519, 0⟩,
  ⟨1519, 1524, 1⟩,
  ⟨1524, 1527, 0⟩,
  ⟨1527, 1534, 1⟩,
  ⟨1534, 1535, 0⟩,
  ⟨1535, 1542, 0⟩]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem countBins2_verified : checkPrimeBins 252 519 countBins2 = true := by
  decide +kernel

private def countBins3 : List PrimeBin := [
  ⟨1542, 1546, 1⟩,
  ⟨1546, 1550, 1⟩,
  ⟨1550, 1557, 1⟩,
  ⟨1557, 1558, 0⟩,
  ⟨1558, 1565, 1⟩,
  ⟨1565, 1570, 1⟩,
  ⟨1570, 1573, 1⟩,
  ⟨1573, 1581, 1⟩,
  ⟨1581, 1582, 0⟩,
  ⟨1582, 1589, 1⟩,
  ⟨1589, 1594, 0⟩,
  ⟨1594, 1597, 1⟩,
  ⟨1597, 1605, 1⟩,
  ⟨1605, 1606, 0⟩,
  ⟨1606, 1613, 3⟩,
  ⟨1613, 1618, 0⟩,
  ⟨1618, 1621, 2⟩,
  ⟨1621, 1629, 1⟩,
  ⟨1629, 1630, 0⟩,
  ⟨1630, 1637, 1⟩,
  ⟨1637, 1642, 0⟩,
  ⟨1642, 1645, 0⟩,
  ⟨1645, 1654, 0⟩,
  ⟨1654, 1662, 1⟩,
  ⟨1662, 1666, 1⟩,
  ⟨1666, 1670, 2⟩,
  ⟨1670, 1679, 0⟩,
  ⟨1679, 1687, 0⟩,
  ⟨1687, 1692, 0⟩,
  ⟨1692, 1695, 1⟩,
  ⟨1695, 1704, 2⟩,
  ⟨1704, 1705, 0⟩,
  ⟨1705, 1712, 1⟩,
  ⟨1712, 1718, 0⟩,
  ⟨1718, 1721, 1⟩,
  ⟨1721, 1730, 1⟩,
  ⟨1730, 1731, 0⟩,
  ⟨1731, 1738, 1⟩,
  ⟨1738, 1744, 1⟩,
  ⟨1744, 1747, 1⟩,
  ⟨1747, 1756, 1⟩,
  ⟨1756, 1757, 0⟩,
  ⟨1757, 1764, 1⟩,
  ⟨1764, 1770, 0⟩,
  ⟨1770, 1773, 0⟩,
  ⟨1773, 1782, 1⟩,
  ⟨1782, 1783, 1⟩,
  ⟨1783, 1791, 2⟩,
  ⟨1791, 1796, 0⟩,
  ⟨1796, 1800, 0⟩,
  ⟨1800, 1809, 1⟩,
  ⟨1809, 1810, 0⟩,
  ⟨1810, 1818, 1⟩,
  ⟨1818, 1824, 1⟩,
  ⟨1824, 1827, 0⟩,
  ⟨1827, 1836, 1⟩,
  ⟨1836, 1838, 0⟩,
  ⟨1838, 1846, 0⟩,
  ⟨1846, 1852, 1⟩,
  ⟨1852, 1855, 0⟩,
  ⟨1855, 1864, 1⟩,
  ⟨1864, 1866, 0⟩,
  ⟨1866, 1873, 3⟩,
  ⟨1873, 1880, 2⟩,
  ⟨1880, 1883, 0⟩,
  ⟨1883, 1892, 1⟩,
  ⟨1892, 1894, 0⟩,
  ⟨1894, 1902, 1⟩,
  ⟨1902, 1908, 1⟩,
  ⟨1908, 1911, 0⟩,
  ⟨1911, 1921, 1⟩,
  ⟨1921, 1922, 0⟩,
  ⟨1922, 1930, 0⟩,
  ⟨1930, 1937, 2⟩,
  ⟨1937, 1940, 0⟩,
  ⟨1940, 1950, 1⟩,
  ⟨1950, 1952, 1⟩,
  ⟨1952, 1960, 0⟩,
  ⟨1960, 1967, 0⟩,
  ⟨1967, 1969, 0⟩,
  ⟨1969, 1979, 2⟩,
  ⟨1979, 1982, 0⟩,
  ⟨1982, 1989, 1⟩,
  ⟨1989, 1997, 2⟩,
  ⟨1997, 1999, 1⟩,
  ⟨1999, 2009, 1⟩,
  ⟨2009, 2012, 1⟩,
  ⟨2012, 2019, 1⟩,
  ⟨2019, 2027, 1⟩,
  ⟨2027, 2029, 1⟩,
  ⟨2029, 2039, 1⟩,
  ⟨2039, 2042, 0⟩,
  ⟨2042, 2047, 0⟩,
  ⟨2047, 2048, 0⟩,
  ⟨2048, 2050, 0⟩,
  ⟨2050, 2057, 1⟩,
  ⟨2057, 2060, 0⟩,
  ⟨2060, 2070, 2⟩,
  ⟨2070, 2073, 0⟩,
  ⟨2073, 2080, 0⟩,
  ⟨2080, 2089, 4⟩,
  ⟨2089, 2091, 0⟩,
  ⟨2091, 2101, 1⟩,
  ⟨2101, 2105, 0⟩,
  ⟨2105, 2112, 1⟩,
  ⟨2112, 2121, 1⟩,
  ⟨2121, 2122, 0⟩,
  ⟨2122, 2133, 2⟩,
  ⟨2133, 2137, 1⟩,
  ⟨2137, 2144, 2⟩,
  ⟨2144, 2153, 1⟩,
  ⟨2153, 2154, 0⟩,
  ⟨2154, 2165, 1⟩,
  ⟨2165, 2169, 0⟩,
  ⟨2169, 2176, 0⟩,
  ⟨2176, 2185, 1⟩,
  ⟨2185, 2187, 0⟩,
  ⟨2187, 2198, 0⟩,
  ⟨2198, 2202, 0⟩,
  ⟨2202, 2209, 2⟩,
  ⟨2209, 2219, 1⟩,
  ⟨2219, 2220, 0⟩,
  ⟨2220, 2231, 1⟩,
  ⟨2231, 2236, 0⟩,
  ⟨2236, 2242, 2⟩,
  ⟨2242, 2253, 2⟩,
  ⟨2253, 2265, 0⟩,
  ⟨2265, 2270, 2⟩,
  ⟨2270, 2276, 1⟩,
  ⟨2276, 2287, 2⟩,
  ⟨2287, 2299, 2⟩,
  ⟨2299, 2304, 0⟩,
  ⟨2304, 2310, 1⟩,
  ⟨2310, 2322, 1⟩,
  ⟨2322, 2334, 1⟩,
  ⟨2334, 2340, 1⟩,
  ⟨2340, 2345, 1⟩,
  ⟨2345, 2357, 3⟩,
  ⟨2357, 2358, 0⟩,
  ⟨2358, 2369, 0⟩,
  ⟨2369, 2376, 1⟩,
  ⟨2376, 2381, 2⟩,
  ⟨2381, 2393, 3⟩,
  ⟨2393, 2394, 0⟩,
  ⟨2394, 2405, 1⟩,
  ⟨2405, 2412, 1⟩,
  ⟨2412, 2417, 1⟩,
  ⟨2417, 2429, 1⟩,
  ⟨2429, 2430, 0⟩,
  ⟨2430, 2441, 2⟩,
  ⟨2441, 2448, 1⟩,
  ⟨2448, 2453, 0⟩,
  ⟨2453, 2465, 1⟩,
  ⟨2465, 2467, 1⟩,
  ⟨2467, 2478, 2⟩,
  ⟨2478, 2486, 0⟩,
  ⟨2486, 2490, 0⟩,
  ⟨2490, 2503, 1⟩,
  ⟨2503, 2505, 0⟩,
  ⟨2505, 2515, 0⟩,
  ⟨2515, 2524, 1⟩,
  ⟨2524, 2528, 0⟩,
  ⟨2528, 2540, 2⟩,
  ⟨2540, 2543, 1⟩,
  ⟨2543, 2553, 2⟩,
  ⟨2553, 2562, 1⟩,
  ⟨2562, 2566, 0⟩,
  ⟨2566, 2579, 1⟩,
  ⟨2579, 2582, 0⟩,
  ⟨2582, 2591, 1⟩,
  ⟨2591, 2602, 1⟩,
  ⟨2602, 2604, 0⟩,
  ⟨2604, 2617, 2⟩,
  ⟨2617, 2622, 1⟩,
  ⟨2622, 2631, 0⟩,
  ⟨2631, 2642, 1⟩,
  ⟨2642, 2644, 0⟩,
  ⟨2644, 2657, 2⟩,
  ⟨2657, 2662, 1⟩,
  ⟨2662, 2670, 1⟩]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem countBins3_verified : checkPrimeBins 771 564 countBins3 = true := by
  decide +kernel

private def countBins4 : List PrimeBin := [
  ⟨2670, 2682, 2⟩,
  ⟨2682, 2684, 1⟩,
  ⟨2684, 2697, 3⟩,
  ⟨2697, 2702, 1⟩,
  ⟨2702, 2711, 2⟩,
  ⟨2711, 2723, 2⟩,
  ⟨2723, 2724, 0⟩,
  ⟨2724, 2738, 2⟩,
  ⟨2738, 2744, 1⟩,
  ⟨2744, 2751, 1⟩,
  ⟨2751, 2765, 1⟩,
  ⟨2765, 2779, 2⟩,
  ⟨2779, 2786, 0⟩,
  ⟨2786, 2793, 2⟩,
  ⟨2793, 2807, 3⟩,
  ⟨2807, 2821, 1⟩,
  ⟨2821, 2828, 0⟩,
  ⟨2828, 2835, 1⟩,
  ⟨2835, 2849, 2⟩,
  ⟨2849, 2850, 0⟩,
  ⟨2850, 2863, 3⟩,
  ⟨2863, 2872, 0⟩,
  ⟨2872, 2878, 0⟩,
  ⟨2878, 2892, 2⟩,
  ⟨2892, 2894, 0⟩,
  ⟨2894, 2907, 2⟩,
  ⟨2907, 2916, 1⟩,
  ⟨2916, 2921, 1⟩,
  ⟨2921, 2936, 1⟩,
  ⟨2936, 2938, 0⟩,
  ⟨2938, 2951, 1⟩,
  ⟨2951, 2960, 2⟩,
  ⟨2960, 2965, 1⟩,
  ⟨2965, 2980, 2⟩,
  ⟨2980, 2983, 0⟩,
  ⟨2983, 2995, 0⟩,
  ⟨2995, 3006, 2⟩,
  ⟨3006, 3010, 0⟩,
  ⟨3010, 3025, 3⟩,
  ⟨3025, 3029, 0⟩,
  ⟨3029, 3040, 1⟩,
  ⟨3040, 3052, 2⟩,
  ⟨3052, 3055, 0⟩,
  ⟨3055, 3071, 2⟩,
  ⟨3071, 3075, 0⟩,
  ⟨3075, 3086, 2⟩,
  ⟨3086, 3099, 1⟩,
  ⟨3099, 3102, 0⟩,
  ⟨3102, 3117, 1⟩,
  ⟨3117, 3123, 2⟩,
  ⟨3123, 3133, 0⟩,
  ⟨3133, 3147, 1⟩,
  ⟨3147, 3148, 0⟩,
  ⟨3148, 3164, 1⟩,
  ⟨3164, 3171, 2⟩,
  ⟨3171, 3180, 0⟩,
  ⟨3180, 3195, 3⟩,
  ⟨3195, 3196, 0⟩,
  ⟨3196, 3212, 2⟩,
  ⟨3212, 3219, 1⟩,
  ⟨3219, 3228, 1⟩,
  ⟨3228, 3244, 1⟩,
  ⟨3244, 3260, 4⟩,
  ⟨3260, 3269, 0⟩,
  ⟨3269, 3277, 1⟩,
  ⟨3277, 3293, 0⟩,
  ⟨3293, 3294, 0⟩,
  ⟨3294, 3309, 3⟩,
  ⟨3309, 3319, 2⟩,
  ⟨3319, 3326, 1⟩,
  ⟨3326, 3343, 3⟩,
  ⟨3343, 3344, 0⟩,
  ⟨3344, 3359, 2⟩,
  ⟨3359, 3370, 1⟩,
  ⟨3370, 3376, 2⟩,
  ⟨3376, 3393, 2⟩,
  ⟨3393, 3396, 0⟩,
  ⟨3396, 3410, 1⟩,
  ⟨3410, 3422, 1⟩,
  ⟨3422, 3427, 0⟩,
  ⟨3427, 3444, 1⟩,
  ⟨3444, 3448, 0⟩,
  ⟨3448, 3461, 3⟩,
  ⟨3461, 3474, 3⟩,
  ⟨3474, 3479, 0⟩,
  ⟨3479, 3496, 1⟩,
  ⟨3496, 3501, 1⟩,
  ⟨3501, 3514, 1⟩,
  ⟨3514, 3528, 2⟩,
  ⟨3528, 3531, 1⟩,
  ⟨3531, 3549, 4⟩,
  ⟨3549, 3555, 0⟩,
  ⟨3555, 3567, 2⟩,
  ⟨3567, 3582, 2⟩,
  ⟨3582, 3584, 1⟩,
  ⟨3584, 3602, 1⟩,
  ⟨3602, 3609, 1⟩,
  ⟨3609, 3620, 2⟩,
  ⟨3620, 3637, 3⟩,
  ⟨3637, 3639, 0⟩,
  ⟨3639, 3657, 1⟩,
  ⟨3657, 3665, 1⟩,
  ⟨3665, 3675, 2⟩,
  ⟨3675, 3693, 2⟩,
  ⟨3693, 3712, 3⟩,
  ⟨3712, 3721, 1⟩,
  ⟨3721, 3730, 1⟩,
  ⟨3730, 3749, 2⟩,
  ⟨3749, 3750, 0⟩,
  ⟨3750, 3768, 2⟩,
  ⟨3768, 3779, 2⟩,
  ⟨3779, 3787, 0⟩,
  ⟨3787, 3806, 3⟩,
  ⟨3806, 3808, 0⟩,
  ⟨3808, 3825, 2⟩,
  ⟨3825, 3837, 1⟩,
  ⟨3837, 3844, 0⟩,
  ⟨3844, 3863, 4⟩,
  ⟨3863, 3866, 0⟩,
  ⟨3866, 3882, 2⟩,
  ⟨3882, 3896, 1⟩,
  ⟨3896, 3902, 0⟩,
  ⟨3902, 3921, 4⟩,
  ⟨3921, 3926, 1⟩,
  ⟨3926, 3941, 2⟩,
  ⟨3941, 3956, 2⟩,
  ⟨3956, 3961, 0⟩,
  ⟨3961, 3980, 1⟩,
  ⟨3980, 3986, 0⟩,
  ⟨3986, 4000, 1⟩,
  ⟨4000, 4017, 4⟩,
  ⟨4017, 4020, 1⟩,
  ⟨4020, 4041, 2⟩,
  ⟨4041, 4048, 0⟩,
  ⟨4048, 4061, 3⟩,
  ⟨4061, 4079, 2⟩,
  ⟨4079, 4081, 0⟩,
  ⟨4081, 4095, 2⟩,
  ⟨4095, 4096, 0⟩,
  ⟨4096, 4101, 1⟩,
  ⟨4101, 4110, 0⟩,
  ⟨4110, 4122, 1⟩,
  ⟨4122, 4142, 4⟩,
  ⟨4142, 4143, 0⟩,
  ⟨4143, 4163, 3⟩,
  ⟨4163, 4174, 0⟩,
  ⟨4174, 4184, 1⟩,
  ⟨4184, 4205, 1⟩,
  ⟨4205, 4206, 0⟩,
  ⟨4206, 4226, 3⟩,
  ⟨4226, 4238, 2⟩,
  ⟨4238, 4247, 2⟩,
  ⟨4247, 4269, 3⟩,
  ⟨4269, 4271, 1⟩,
  ⟨4271, 4290, 3⟩,
  ⟨4290, 4304, 1⟩,
  ⟨4304, 4311, 0⟩,
  ⟨4311, 4333, 1⟩,
  ⟨4333, 4337, 1⟩,
  ⟨4337, 4355, 2⟩,
  ⟨4355, 4370, 2⟩,
  ⟨4370, 4376, 1⟩,
  ⟨4376, 4398, 2⟩,
  ⟨4398, 4404, 0⟩,
  ⟨4404, 4420, 1⟩,
  ⟨4420, 4438, 2⟩,
  ⟨4438, 4442, 1⟩,
  ⟨4442, 4465, 4⟩,
  ⟨4465, 4472, 0⟩,
  ⟨4472, 4487, 2⟩,
  ⟨4487, 4506, 1⟩,
  ⟨4506, 4509, 1⟩,
  ⟨4509, 4532, 4⟩,
  ⟨4532, 4541, 0⟩,
  ⟨4541, 4555, 2⟩,
  ⟨4555, 4576, 2⟩,
  ⟨4576, 4577, 0⟩,
  ⟨4577, 4600, 3⟩,
  ⟨4600, 4611, 1⟩,
  ⟨4611, 4623, 1⟩]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem countBins4_verified : checkPrimeBins 1335 977 countBins4 = true := by
  decide +kernel

private def countBins5 : List PrimeBin := [
  ⟨4623, 4646, 3⟩,
  ⟨4646, 4647, 0⟩,
  ⟨4647, 4670, 4⟩,
  ⟨4670, 4683, 2⟩,
  ⟨4683, 4693, 1⟩,
  ⟨4693, 4716, 1⟩,
  ⟨4716, 4719, 0⟩,
  ⟨4719, 4740, 4⟩,
  ⟨4740, 4755, 1⟩,
  ⟨4755, 4764, 1⟩,
  ⟨4764, 4788, 2⟩,
  ⟨4788, 4792, 1⟩,
  ⟨4792, 4812, 3⟩,
  ⟨4812, 4829, 2⟩,
  ⟨4829, 4836, 1⟩,
  ⟨4836, 4860, 0⟩,
  ⟨4860, 4866, 1⟩,
  ⟨4866, 4884, 2⟩,
  ⟨4884, 4904, 2⟩,
  ⟨4904, 4909, 1⟩,
  ⟨4909, 4933, 3⟩,
  ⟨4933, 4942, 1⟩,
  ⟨4942, 4958, 3⟩,
  ⟨4958, 4980, 3⟩,
  ⟨4980, 4983, 0⟩,
  ⟨4983, 5007, 4⟩,
  ⟨5007, 5018, 2⟩,
  ⟨5018, 5033, 2⟩,
  ⟨5033, 5057, 2⟩,
  ⟨5057, 5058, 0⟩,
  ⟨5058, 5083, 3⟩,
  ⟨5083, 5096, 1⟩,
  ⟨5096, 5108, 3⟩,
  ⟨5108, 5134, 2⟩,
  ⟨5134, 5135, 0⟩,
  ⟨5135, 5160, 2⟩,
  ⟨5160, 5175, 2⟩,
  ⟨5175, 5185, 1⟩,
  ⟨5185, 5211, 3⟩,
  ⟨5211, 5215, 0⟩,
  ⟨5215, 5237, 4⟩,
  ⟨5237, 5255, 0⟩,
  ⟨5255, 5264, 1⟩,
  ⟨5264, 5290, 3⟩,
  ⟨5290, 5296, 0⟩,
  ⟨5296, 5316, 3⟩,
  ⟨5316, 5337, 2⟩,
  ⟨5337, 5343, 0⟩,
  ⟨5343, 5370, 2⟩,
  ⟨5370, 5378, 0⟩,
  ⟨5378, 5397, 3⟩,
  ⟨5397, 5420, 5⟩,
  ⟨5420, 5424, 0⟩,
  ⟨5424, 5451, 5⟩,
  ⟨5451, 5462, 0⟩,
  ⟨5462, 5478, 2⟩,
  ⟨5478, 5504, 4⟩,
  ⟨5504, 5505, 0⟩,
  ⟨5505, 5533, 5⟩,
  ⟨5533, 5547, 0⟩,
  ⟨5547, 5561, 1⟩,
  ⟨5561, 5588, 4⟩,
  ⟨5588, 5590, 0⟩,
  ⟨5590, 5616, 1⟩,
  ⟨5616, 5633, 1⟩,
  ⟨5633, 5645, 2⟩,
  ⟨5645, 5673, 6⟩,
  ⟨5673, 5677, 0⟩,
  ⟨5677, 5701, 4⟩,
  ⟨5701, 5721, 2⟩,
  ⟨5721, 5730, 0⟩,
  ⟨5730, 5758, 4⟩,
  ⟨5758, 5765, 0⟩,
  ⟨5765, 5787, 2⟩,
  ⟨5787, 5810, 3⟩,
  ⟨5810, 5816, 1⟩,
  ⟨5816, 5845, 4⟩,
  ⟨5845, 5855, 2⟩,
  ⟨5855, 5874, 4⟩,
  ⟨5874, 5900, 3⟩,
  ⟨5900, 5904, 1⟩,
  ⟨5904, 5933, 2⟩,
  ⟨5933, 5946, 1⟩,
  ⟨5946, 5963, 1⟩,
  ⟨5963, 5992, 2⟩,
  ⟨5992, 5993, 0⟩,
  ⟨5993, 6023, 2⟩,
  ⟨6023, 6038, 2⟩,
  ⟨6038, 6053, 3⟩,
  ⟨6053, 6083, 3⟩,
  ⟨6083, 6085, 0⟩,
  ⟨6085, 6114, 4⟩,
  ⟨6114, 6132, 2⟩,
  ⟨6132, 6144, 2⟩,
  ⟨6144, 6175, 3⟩,
  ⟨6175, 6179, 0⟩,
  ⟨6179, 6206, 3⟩,
  ⟨6206, 6227, 3⟩,
  ⟨6227, 6237, 1⟩,
  ⟨6237, 6268, 3⟩,
  ⟨6268, 6275, 2⟩,
  ⟨6275, 6299, 3⟩,
  ⟨6299, 6324, 4⟩,
  ⟨6324, 6331, 1⟩,
  ⟨6331, 6363, 5⟩,
  ⟨6363, 6373, 2⟩,
  ⟨6373, 6394, 2⟩,
  ⟨6394, 6422, 2⟩,
  ⟨6422, 6426, 0⟩,
  ⟨6426, 6458, 3⟩,
  ⟨6458, 6472, 1⟩,
  ⟨6472, 6491, 3⟩,
  ⟨6491, 6522, 1⟩,
  ⟨6522, 6523, 0⟩,
  ⟨6523, 6556, 4⟩,
  ⟨6556, 6572, 3⟩,
  ⟨6572, 6589, 2⟩,
  ⟨6589, 6622, 3⟩,
  ⟨6622, 6623, 0⟩,
  ⟨6623, 6655, 2⟩,
  ⟨6655, 6674, 3⟩,
  ⟨6674, 6688, 1⟩,
  ⟨6688, 6721, 6⟩,
  ⟨6721, 6726, 0⟩,
  ⟨6726, 6755, 2⟩,
  ⟨6755, 6778, 2⟩,
  ⟨6778, 6789, 2⟩,
  ⟨6789, 6823, 4⟩,
  ⟨6823, 6830, 2⟩,
  ⟨6830, 6857, 3⟩,
  ⟨6857, 6883, 4⟩,
  ⟨6883, 6891, 0⟩,
  ⟨6891, 6926, 4⟩,
  ⟨6926, 6936, 0⟩,
  ⟨6936, 6960, 3⟩,
  ⟨6960, 6990, 5⟩,
  ⟨6990, 6995, 1⟩,
  ⟨6995, 7030, 5⟩,
  ⟨7030, 7044, 2⟩,
  ⟨7044, 7065, 1⟩,
  ⟨7065, 7099, 2⟩,
  ⟨7099, 7101, 0⟩,
  ⟨7101, 7136, 5⟩,
  ⟨7136, 7154, 1⟩,
  ⟨7154, 7172, 1⟩,
  ⟨7172, 7208, 4⟩,
  ⟨7208, 7209, 0⟩,
  ⟨7209, 7244, 6⟩,
  ⟨7244, 7265, 2⟩,
  ⟨7265, 7280, 0⟩,
  ⟨7280, 7316, 4⟩,
  ⟨7316, 7321, 1⟩,
  ⟨7321, 7353, 4⟩,
  ⟨7353, 7378, 1⟩,
  ⟨7378, 7390, 0⟩,
  ⟨7390, 7427, 3⟩,
  ⟨7427, 7435, 1⟩,
  ⟨7435, 7464, 3⟩,
  ⟨7464, 7493, 4⟩,
  ⟨7493, 7501, 1⟩,
  ⟨7501, 7539, 5⟩,
  ⟨7539, 7551, 3⟩,
  ⟨7551, 7576, 3⟩,
  ⟨7576, 7609, 6⟩,
  ⟨7609, 7614, 0⟩,
  ⟨7614, 7652, 4⟩,
  ⟨7652, 7668, 0⟩,
  ⟨7668, 7691, 5⟩,
  ⟨7691, 7727, 5⟩,
  ⟨7727, 7729, 0⟩,
  ⟨7729, 7768, 4⟩,
  ⟨7768, 7787, 0⟩,
  ⟨7787, 7807, 2⟩,
  ⟨7807, 7846, 4⟩,
  ⟨7846, 7847, 0⟩,
  ⟨7847, 7885, 6⟩,
  ⟨7885, 7908, 2⟩,
  ⟨7908, 7924, 1⟩,
  ⟨7924, 7964, 6⟩,
  ⟨7964, 7969, 0⟩]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem countBins5_verified : checkPrimeBins 2312 1673 countBins5 = true := by
  decide +kernel

private def countBins6 : List PrimeBin := [
  ⟨7969, 8004, 1⟩,
  ⟨8004, 8031, 3⟩,
  ⟨8031, 8044, 1⟩,
  ⟨8044, 8084, 4⟩,
  ⟨8084, 8093, 3⟩,
  ⟨8093, 8124, 4⟩,
  ⟨8124, 8156, 1⟩,
  ⟨8156, 8165, 1⟩,
  ⟨8165, 8191, 4⟩,
  ⟨8191, 8192, 0⟩,
  ⟨8192, 8206, 0⟩,
  ⟨8206, 8219, 2⟩,
  ⟨8219, 8247, 5⟩,
  ⟨8247, 8283, 3⟩,
  ⟨8283, 8288, 1⟩,
  ⟨8288, 8330, 6⟩,
  ⟨8330, 8347, 0⟩,
  ⟨8347, 8371, 3⟩,
  ⟨8371, 8412, 3⟩,
  ⟨8412, 8413, 0⟩,
  ⟨8413, 8455, 6⟩,
  ⟨8455, 8477, 2⟩,
  ⟨8477, 8498, 0⟩,
  ⟨8498, 8540, 6⟩,
  ⟨8540, 8543, 1⟩,
  ⟨8543, 8583, 3⟩,
  ⟨8583, 8609, 3⟩,
  ⟨8609, 8626, 1⟩,
  ⟨8626, 8669, 6⟩,
  ⟨8669, 8676, 0⟩,
  ⟨8676, 8712, 6⟩,
  ⟨8712, 8743, 5⟩,
  ⟨8743, 8756, 2⟩,
  ⟨8756, 8799, 3⟩,
  ⟨8799, 8811, 2⟩,
  ⟨8811, 8843, 5⟩,
  ⟨8843, 8879, 4⟩,
  ⟨8879, 8888, 1⟩,
  ⟨8888, 8932, 3⟩,
  ⟨8932, 8948, 2⟩,
  ⟨8948, 8977, 4⟩,
  ⟨8977, 9017, 5⟩,
  ⟨9017, 9022, 0⟩,
  ⟨9022, 9067, 6⟩,
  ⟨9067, 9087, 0⟩,
  ⟨9087, 9112, 3⟩,
  ⟨9112, 9157, 5⟩,
  ⟨9157, 9158, 0⟩,
  ⟨9158, 9204, 6⟩,
  ⟨9204, 9228, 3⟩,
  ⟨9228, 9250, 2⟩,
  ⟨9250, 9296, 5⟩,
  ⟨9296, 9300, 0⟩,
  ⟨9300, 9342, 5⟩,
  ⟨9342, 9372, 3⟩,
  ⟨9372, 9389, 1⟩,
  ⟨9389, 9436, 8⟩,
  ⟨9436, 9445, 2⟩,
  ⟨9445, 9483, 5⟩,
  ⟨9483, 9518, 3⟩,
  ⟨9518, 9531, 1⟩,
  ⟨9531, 9578, 4⟩,
  ⟨9578, 9592, 1⟩,
  ⟨9592, 9626, 4⟩,
  ⟨9626, 9666, 5⟩,
  ⟨9666, 9674, 0⟩,
  ⟨9674, 9723, 6⟩,
  ⟨9723, 9741, 2⟩,
  ⟨9741, 9771, 4⟩,
  ⟨9771, 9817, 6⟩,
  ⟨9817, 9820, 0⟩,
  ⟨9820, 9869, 6⟩,
  ⟨9869, 9893, 3⟩,
  ⟨9893, 9919, 2⟩,
  ⟨9919, 9968, 6⟩,
  ⟨9968, 9970, 0⟩,
  ⟨9970, 10018, 3⟩,
  ⟨10018, 10047, 2⟩,
  ⟨10047, 10068, 2⟩,
  ⟨10068, 10119, 7⟩,
  ⟨10119, 10125, 0⟩,
  ⟨10125, 10169, 7⟩,
  ⟨10169, 10204, 3⟩,
  ⟨10204, 10220, 1⟩,
  ⟨10220, 10271, 7⟩,
  ⟨10271, 10283, 1⟩,
  ⟨10283, 10322, 5⟩,
  ⟨10322, 10363, 5⟩,
  ⟨10363, 10374, 1⟩,
  ⟨10374, 10426, 2⟩,
  ⟨10426, 10443, 3⟩,
  ⟨10443, 10478, 5⟩,
  ⟨10478, 10524, 4⟩,
  ⟨10524, 10531, 2⟩,
  ⟨10531, 10583, 2⟩,
  ⟨10583, 10606, 3⟩,
  ⟨10606, 10636, 4⟩,
  ⟨10636, 10688, 6⟩,
  ⟨10688, 10689, 0⟩,
  ⟨10689, 10743, 7⟩,
  ⟨10743, 10771, 2⟩,
  ⟨10771, 10796, 2⟩,
  ⟨10796, 10850, 4⟩,
  ⟨10850, 10855, 1⟩,
  ⟨10855, 10905, 7⟩,
  ⟨10905, 10939, 3⟩,
  ⟨10939, 10959, 2⟩,
  ⟨10959, 11014, 5⟩,
  ⟨11014, 11024, 0⟩,
  ⟨11024, 11069, 5⟩,
  ⟨11069, 11110, 4⟩,
  ⟨11110, 11125, 3⟩,
  ⟨11125, 11180, 7⟩,
  ⟨11180, 11196, 0⟩,
  ⟨11196, 11236, 2⟩,
  ⟨11236, 11283, 7⟩,
  ⟨11283, 11292, 1⟩,
  ⟨11292, 11349, 5⟩,
  ⟨11349, 11371, 3⟩,
  ⟨11371, 11405, 3⟩,
  ⟨11405, 11459, 5⟩,
  ⟨11459, 11463, 0⟩,
  ⟨11463, 11520, 8⟩,
  ⟨11520, 11548, 1⟩,
  ⟨11548, 11577, 2⟩,
  ⟨11577, 11635, 7⟩,
  ⟨11635, 11638, 0⟩,
  ⟨11638, 11694, 4⟩,
  ⟨11694, 11728, 4⟩,
  ⟨11728, 11752, 2⟩,
  ⟨11752, 11811, 6⟩,
  ⟨11811, 11819, 1⟩,
  ⟨11819, 11870, 7⟩,
  ⟨11870, 11911, 4⟩,
  ⟨11911, 11929, 2⟩,
  ⟨11929, 11989, 9⟩,
  ⟨11989, 12004, 0⟩,
  ⟨12004, 12049, 6⟩,
  ⟨12049, 12097, 3⟩,
  ⟨12097, 12109, 3⟩,
  ⟨12109, 12170, 7⟩,
  ⟨12170, 12191, 0⟩,
  ⟨12191, 12230, 4⟩,
  ⟨12230, 12286, 8⟩,
  ⟨12286, 12292, 1⟩,
  ⟨12292, 12353, 5⟩,
  ⟨12353, 12381, 3⟩,
  ⟨12381, 12415, 4⟩,
  ⟨12415, 12477, 6⟩,
  ⟨12477, 12539, 9⟩,
  ⟨12539, 12574, 4⟩,
  ⟨12574, 12602, 4⟩,
  ⟨12602, 12665, 8⟩,
  ⟨12665, 12672, 1⟩,
  ⟨12672, 12728, 5⟩,
  ⟨12728, 12771, 4⟩,
  ⟨12771, 12792, 2⟩,
  ⟨12792, 12856, 7⟩,
  ⟨12856, 12870, 0⟩,
  ⟨12870, 12920, 7⟩,
  ⟨12920, 12970, 5⟩,
  ⟨12970, 12985, 3⟩,
  ⟨12985, 13050, 8⟩,
  ⟨13050, 13071, 1⟩,
  ⟨13071, 13115, 4⟩,
  ⟨13115, 13173, 7⟩,
  ⟨13173, 13181, 1⟩,
  ⟨13181, 13247, 6⟩,
  ⟨13247, 13275, 3⟩,
  ⟨13275, 13313, 4⟩,
  ⟨13313, 13378, 5⟩,
  ⟨13378, 13379, 0⟩,
  ⟨13379, 13446, 7⟩,
  ⟨13446, 13482, 5⟩,
  ⟨13482, 13514, 3⟩,
  ⟨13514, 13581, 5⟩,
  ⟨13581, 13587, 0⟩,
  ⟨13587, 13649, 7⟩,
  ⟨13649, 13693, 6⟩,
  ⟨13693, 13717, 3⟩]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem countBins6_verified : checkPrimeBins 3985 2874 countBins6 = true := by
  decide +kernel

private def countBins7 : List PrimeBin := [
  ⟨13717, 13786, 8⟩,
  ⟨13786, 13799, 2⟩,
  ⟨13799, 13855, 4⟩,
  ⟨13855, 13906, 7⟩,
  ⟨13906, 13924, 3⟩,
  ⟨13924, 13994, 4⟩,
  ⟨13994, 14014, 4⟩,
  ⟨14014, 14064, 4⟩,
  ⟨14064, 14123, 5⟩,
  ⟨14123, 14134, 0⟩,
  ⟨14134, 14205, 7⟩,
  ⟨14205, 14233, 2⟩,
  ⟨14233, 14276, 3⟩,
  ⟨14276, 14344, 7⟩,
  ⟨14344, 14347, 1⟩,
  ⟨14347, 14419, 7⟩,
  ⟨14419, 14456, 5⟩,
  ⟨14456, 14491, 3⟩,
  ⟨14491, 14563, 10⟩,
  ⟨14563, 14568, 0⟩,
  ⟨14568, 14636, 6⟩,
  ⟨14636, 14681, 4⟩,
  ⟨14681, 14710, 2⟩,
  ⟨14710, 14783, 13⟩,
  ⟨14783, 14795, 0⟩,
  ⟨14795, 14857, 7⟩,
  ⟨14857, 14910, 6⟩,
  ⟨14910, 14931, 2⟩,
  ⟨14931, 15006, 6⟩,
  ⟨15006, 15026, 2⟩,
  ⟨15026, 15081, 5⟩,
  ⟨15081, 15143, 8⟩,
  ⟨15143, 15156, 1⟩,
  ⟨15156, 15232, 7⟩,
  ⟨15232, 15261, 3⟩,
  ⟨15261, 15308, 8⟩,
  ⟨15308, 15380, 9⟩,
  ⟨15380, 15385, 1⟩,
  ⟨15385, 15462, 8⟩,
  ⟨15462, 15500, 4⟩,
  ⟨15500, 15539, 2⟩,
  ⟨15539, 15617, 8⟩,
  ⟨15617, 15621, 1⟩,
  ⟨15621, 15695, 10⟩,
  ⟨15695, 15743, 5⟩,
  ⟨15743, 15773, 4⟩,
  ⟨15773, 15852, 7⟩,
  ⟨15852, 15865, 1⟩,
  ⟨15865, 15932, 9⟩,
  ⟨15932, 15988, 4⟩,
  ⟨15988, 16011, 3⟩,
  ⟨16011, 16091, 9⟩,
  ⟨16091, 16112, 3⟩,
  ⟨16112, 16172, 3⟩,
  ⟨16172, 16237, 8⟩,
  ⟨16237, 16253, 2⟩,
  ⟨16253, 16334, 5⟩,
  ⟨16334, 16363, 4⟩,
  ⟨16363, 16383, 2⟩,
  ⟨16383, 16384, 0⟩,
  ⟨16384, 16416, 1⟩,
  ⟨16416, 16490, 10⟩,
  ⟨16490, 16498, 1⟩,
  ⟨16498, 16580, 7⟩,
  ⟨16580, 16618, 2⟩,
  ⟨16618, 16663, 7⟩,
  ⟨16663, 16746, 7⟩,
  ⟨16746, 16747, 1⟩,
  ⟨16747, 16830, 6⟩,
  ⟨16830, 16877, 3⟩,
  ⟨16877, 16914, 5⟩,
  ⟨16914, 16999, 10⟩,
  ⟨16999, 17008, 0⟩,
  ⟨17008, 17084, 9⟩,
  ⟨17084, 17140, 6⟩,
  ⟨17140, 17169, 2⟩,
  ⟨17169, 17255, 8⟩,
  ⟨17255, 17273, 1⟩,
  ⟨17273, 17342, 8⟩,
  ⟨17342, 17407, 8⟩,
  ⟨17407, 17428, 2⟩,
  ⟨17428, 17515, 11⟩,
  ⟨17515, 17542, 2⟩,
  ⟨17542, 17603, 7⟩,
  ⟨17603, 17679, 6⟩,
  ⟨17679, 17691, 2⟩,
  ⟨17691, 17780, 7⟩,
  ⟨17780, 17817, 4⟩,
  ⟨17817, 17868, 5⟩,
  ⟨17868, 17956, 9⟩,
  ⟨17956, 17958, 1⟩,
  ⟨17958, 18048, 10⟩,
  ⟨18048, 18096, 5⟩,
  ⟨18096, 18138, 6⟩,
  ⟨18138, 18228, 9⟩,
  ⟨18228, 18237, 2⟩,
  ⟨18237, 18320, 10⟩,
  ⟨18320, 18379, 6⟩,
  ⟨18379, 18411, 2⟩,
  ⟨18411, 18503, 11⟩,
  ⟨18503, 18522, 2⟩,
  ⟨18522, 18596, 7⟩,
  ⟨18596, 18666, 3⟩,
  ⟨18666, 18689, 2⟩,
  ⟨18689, 18782, 9⟩,
  ⟨18782, 18811, 4⟩,
  ⟨18811, 18876, 3⟩,
  ⟨18876, 18957, 6⟩,
  ⟨18957, 18971, 1⟩,
  ⟨18971, 19065, 8⟩,
  ⟨19065, 19105, 5⟩,
  ⟨19105, 19161, 4⟩,
  ⟨19161, 19254, 10⟩,
  ⟨19254, 19257, 0⟩,
  ⟨19257, 19353, 8⟩,
  ⟨19353, 19404, 6⟩,
  ⟨19404, 19450, 8⟩,
  ⟨19450, 19547, 12⟩,
  ⟨19547, 19555, 1⟩,
  ⟨19555, 19645, 7⟩,
  ⟨19645, 19707, 5⟩,
  ⟨19707, 19743, 4⟩,
  ⟨19743, 19842, 10⟩,
  ⟨19842, 19860, 2⟩,
  ⟨19860, 19941, 8⟩,
  ⟨19941, 20015, 9⟩,
  ⟨20015, 20041, 3⟩,
  ⟨20041, 20141, 11⟩,
  ⟨20141, 20171, 4⟩,
  ⟨20171, 20242, 7⟩,
  ⟨20242, 20328, 7⟩,
  ⟨20328, 20343, 2⟩,
  ⟨20343, 20444, 13⟩,
  ⟨20444, 20486, 3⟩,
  ⟨20486, 20547, 5⟩,
  ⟨20547, 20646, 9⟩,
  ⟨20646, 20649, 0⟩,
  ⟨20649, 20753, 11⟩,
  ⟨20753, 20807, 5⟩,
  ⟨20807, 20856, 2⟩,
  ⟨20856, 20961, 12⟩,
  ⟨20961, 20969, 1⟩,
  ⟨20969, 21066, 11⟩,
  ⟨21066, 21132, 5⟩,
  ⟨21132, 21171, 6⟩,
  ⟨21171, 21277, 10⟩,
  ⟨21277, 21297, 1⟩,
  ⟨21297, 21383, 9⟩,
  ⟨21383, 21463, 6⟩,
  ⟨21463, 21490, 3⟩,
  ⟨21490, 21598, 15⟩,
  ⟨21598, 21630, 5⟩,
  ⟨21630, 21706, 6⟩,
  ⟨21706, 21798, 9⟩,
  ⟨21798, 21814, 2⟩,
  ⟨21814, 21923, 11⟩,
  ⟨21923, 21968, 4⟩,
  ⟨21968, 22033, 7⟩,
  ⟨22033, 22139, 14⟩,
  ⟨22139, 22143, 0⟩,
  ⟨22143, 22254, 9⟩,
  ⟨22254, 22311, 9⟩,
  ⟨22311, 22365, 2⟩,
  ⟨22365, 22477, 11⟩,
  ⟨22477, 22485, 2⟩,
  ⟨22485, 22589, 9⟩,
  ⟨22589, 22660, 7⟩,
  ⟨22660, 22702, 5⟩,
  ⟨22702, 22816, 13⟩,
  ⟨22816, 22837, 1⟩,
  ⟨22837, 22930, 8⟩,
  ⟨22930, 23015, 8⟩,
  ⟨23015, 23044, 6⟩,
  ⟨23044, 23160, 12⟩,
  ⟨23160, 23194, 3⟩,
  ⟨23194, 23275, 7⟩,
  ⟨23275, 23375, 12⟩,
  ⟨23375, 23392, 0⟩,
  ⟨23392, 23509, 8⟩,
  ⟨23509, 23557, 5⟩]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem countBins7_verified : checkPrimeBins 6859 4920 countBins7 = true := by
  decide +kernel

private def countBins8 : List PrimeBin := [
  ⟨23557, 23626, 9⟩,
  ⟨23626, 23741, 11⟩,
  ⟨23741, 23744, 1⟩,
  ⟨23744, 23863, 13⟩,
  ⟨23863, 23926, 9⟩,
  ⟨23926, 23983, 5⟩,
  ⟨23983, 24102, 14⟩,
  ⟨24102, 24112, 3⟩,
  ⟨24112, 24223, 11⟩,
  ⟨24223, 24300, 5⟩,
  ⟨24300, 24344, 3⟩,
  ⟨24344, 24466, 11⟩,
  ⟨24466, 24489, 3⟩,
  ⟨24489, 24588, 8⟩,
  ⟨24588, 24680, 7⟩,
  ⟨24680, 24711, 4⟩,
  ⟨24711, 24835, 9⟩,
  ⟨24835, 24872, 4⟩,
  ⟨24872, 24959, 8⟩,
  ⟨24959, 25066, 10⟩,
  ⟨25066, 25084, 1⟩,
  ⟨25084, 25209, 13⟩,
  ⟨25209, 25261, 7⟩,
  ⟨25261, 25335, 5⟩,
  ⟨25335, 25458, 14⟩,
  ⟨25458, 25462, 0⟩,
  ⟨25462, 25589, 11⟩,
  ⟨25589, 25656, 7⟩,
  ⟨25656, 25717, 7⟩,
  ⟨25717, 25846, 11⟩,
  ⟨25846, 25856, 2⟩,
  ⟨25856, 25975, 12⟩,
  ⟨25975, 26058, 9⟩,
  ⟨26058, 26105, 2⟩,
  ⟨26105, 26235, 14⟩,
  ⟨26235, 26261, 4⟩,
  ⟨26261, 26367, 10⟩,
  ⟨26367, 26466, 11⟩,
  ⟨26466, 26498, 3⟩,
  ⟨26498, 26631, 9⟩,
  ⟨26631, 26672, 4⟩,
  ⟨26672, 26764, 14⟩,
  ⟨26764, 26880, 11⟩,
  ⟨26880, 26898, 3⟩,
  ⟨26898, 27032, 13⟩,
  ⟨27032, 27090, 6⟩,
  ⟨27090, 27168, 6⟩,
  ⟨27168, 27301, 13⟩,
  ⟨27301, 27303, 0⟩,
  ⟨27303, 27440, 10⟩,
  ⟨27440, 27514, 6⟩,
  ⟨27514, 27577, 5⟩,
  ⟨27577, 27715, 12⟩,
  ⟨27715, 27728, 0⟩,
  ⟨27728, 27854, 20⟩,
  ⟨27854, 27944, 7⟩,
  ⟨27944, 27993, 5⟩,
  ⟨27993, 28133, 15⟩,
  ⟨28133, 28162, 1⟩,
  ⟨28162, 28274, 7⟩,
  ⟨28274, 28382, 10⟩,
  ⟨28382, 28415, 5⟩,
  ⟨28415, 28557, 14⟩,
  ⟨28557, 28603, 7⟩,
  ⟨28603, 28700, 13⟩,
  ⟨28700, 28826, 13⟩,
  ⟨28826, 28843, 2⟩,
  ⟨28843, 28988, 12⟩,
  ⟨28988, 29051, 6⟩,
  ⟨29051, 29132, 7⟩,
  ⟨29132, 29277, 15⟩,
  ⟨29277, 29278, 0⟩,
  ⟨29278, 29425, 16⟩,
  ⟨29425, 29505, 7⟩,
  ⟨29505, 29572, 5⟩,
  ⟨29572, 29720, 13⟩,
  ⟨29720, 29735, 1⟩,
  ⟨29735, 29868, 12⟩,
  ⟨29868, 29967, 8⟩,
  ⟨29967, 30018, 4⟩,
  ⟨30018, 30168, 15⟩,
  ⟨30168, 30201, 4⟩,
  ⟨30201, 30318, 11⟩,
  ⟨30318, 30436, 10⟩,
  ⟨30436, 30470, 3⟩,
  ⟨30470, 30622, 12⟩,
  ⟨30622, 30673, 6⟩,
  ⟨30673, 30776, 10⟩,
  ⟨30776, 30912, 15⟩,
  ⟨30912, 30929, 0⟩,
  ⟨30929, 31084, 16⟩,
  ⟨31084, 31153, 7⟩,
  ⟨31153, 31240, 10⟩,
  ⟨31240, 31396, 18⟩,
  ⟨31396, 31553, 12⟩,
  ⟨31553, 31641, 6⟩,
  ⟨31641, 31710, 7⟩,
  ⟨31710, 31869, 14⟩,
  ⟨31869, 31888, 2⟩,
  ⟨31888, 32028, 10⟩,
  ⟨32028, 32137, 12⟩,
  ⟨32137, 32189, 6⟩,
  ⟨32189, 32350, 16⟩,
  ⟨32350, 32388, 7⟩,
  ⟨32388, 32511, 13⟩,
  ⟨32511, 32641, 14⟩,
  ⟨32641, 32674, 2⟩,
  ⟨32674, 32767, 7⟩,
  ⟨32767, 32768, 0⟩,
  ⟨32768, 32837, 9⟩,
  ⟨32837, 32896, 4⟩,
  ⟨32896, 33001, 13⟩,
  ⟨33001, 33153, 15⟩,
  ⟨33153, 33166, 1⟩,
  ⟨33166, 33332, 15⟩,
  ⟨33332, 33412, 9⟩,
  ⟨33412, 33499, 8⟩,
  ⟨33499, 33666, 21⟩,
  ⟨33666, 33673, 0⟩,
  ⟨33673, 33835, 17⟩,
  ⟨33835, 33936, 9⟩,
  ⟨33936, 34004, 5⟩,
  ⟨34004, 34174, 14⟩,
  ⟨34174, 34201, 1⟩,
  ⟨34201, 34345, 17⟩,
  ⟨34345, 34468, 10⟩,
  ⟨34468, 34517, 8⟩,
  ⟨34517, 34689, 17⟩,
  ⟨34689, 34737, 4⟩,
  ⟨34737, 34863, 12⟩,
  ⟨34863, 35008, 11⟩,
  ⟨35008, 35037, 2⟩,
  ⟨35037, 35212, 18⟩,
  ⟨35212, 35281, 7⟩,
  ⟨35281, 35388, 9⟩,
  ⟨35388, 35556, 18⟩,
  ⟨35556, 35565, 0⟩,
  ⟨35565, 35743, 11⟩,
  ⟨35743, 35833, 9⟩,
  ⟨35833, 35922, 9⟩,
  ⟨35922, 36101, 19⟩,
  ⟨36101, 36112, 2⟩,
  ⟨36112, 36282, 14⟩,
  ⟨36282, 36394, 11⟩,
  ⟨36394, 36463, 3⟩,
  ⟨36463, 36646, 21⟩,
  ⟨36646, 36678, 3⟩,
  ⟨36678, 36829, 17⟩,
  ⟨36829, 36964, 15⟩,
  ⟨36964, 37013, 5⟩,
  ⟨37013, 37198, 15⟩,
  ⟨37198, 37252, 5⟩,
  ⟨37252, 37384, 14⟩,
  ⟨37384, 37543, 15⟩,
  ⟨37543, 37571, 5⟩,
  ⟨37571, 37759, 16⟩,
  ⟨37759, 37836, 6⟩,
  ⟨37836, 37948, 8⟩,
  ⟨37948, 38131, 16⟩,
  ⟨38131, 38137, 0⟩,
  ⟨38137, 38328, 21⟩,
  ⟨38328, 38428, 6⟩,
  ⟨38428, 38520, 7⟩,
  ⟨38520, 38712, 20⟩,
  ⟨38712, 38728, 2⟩,
  ⟨38728, 38906, 17⟩,
  ⟨38906, 39030, 11⟩,
  ⟨39030, 39100, 6⟩,
  ⟨39100, 39296, 21⟩,
  ⟨39296, 39334, 4⟩,
  ⟨39334, 39492, 14⟩,
  ⟨39492, 39641, 14⟩,
  ⟨39641, 39690, 4⟩,
  ⟨39690, 39888, 23⟩,
  ⟨39888, 39950, 3⟩,
  ⟨39950, 40088, 12⟩,
  ⟨40088, 40262, 18⟩,
  ⟨40262, 40288, 2⟩,
  ⟨40288, 40490, 14⟩,
  ⟨40490, 40576, 8⟩]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem countBins8_verified : checkPrimeBins 11779 8509 countBins8 = true := by
  decide +kernel

private def countBins9 : List PrimeBin := [
  ⟨40576, 40692, 8⟩,
  ⟨40692, 40893, 22⟩,
  ⟨40893, 40896, 0⟩,
  ⟨40896, 41100, 18⟩,
  ⟨41100, 41212, 13⟩,
  ⟨41212, 41306, 11⟩,
  ⟨41306, 41512, 16⟩,
  ⟨41512, 41533, 3⟩,
  ⟨41533, 41720, 20⟩,
  ⟨41720, 41857, 12⟩,
  ⟨41857, 41928, 8⟩,
  ⟨41928, 42138, 21⟩,
  ⟨42138, 42184, 5⟩,
  ⟨42184, 42349, 18⟩,
  ⟨42349, 42513, 21⟩,
  ⟨42513, 42561, 2⟩,
  ⟨42561, 42773, 23⟩,
  ⟨42773, 42845, 7⟩,
  ⟨42845, 42987, 13⟩,
  ⟨42987, 43179, 16⟩,
  ⟨43179, 43202, 2⟩,
  ⟨43202, 43418, 16⟩,
  ⟨43418, 43516, 7⟩,
  ⟨43516, 43635, 13⟩,
  ⟨43635, 43853, 18⟩,
  ⟨43853, 43855, 0⟩,
  ⟨43855, 44073, 22⟩,
  ⟨44073, 44197, 12⟩,
  ⟨44197, 44293, 13⟩,
  ⟨44293, 44515, 14⟩,
  ⟨44515, 44542, 4⟩,
  ⟨44542, 44737, 19⟩,
  ⟨44737, 44889, 15⟩,
  ⟨44889, 44961, 7⟩,
  ⟨44961, 45186, 19⟩,
  ⟨45186, 45239, 3⟩,
  ⟨45239, 45412, 17⟩,
  ⟨45412, 45592, 16⟩,
  ⟨45592, 45639, 3⟩,
  ⟨45639, 45867, 22⟩,
  ⟨45867, 45948, 4⟩,
  ⟨45948, 46096, 14⟩,
  ⟨46096, 46306, 19⟩,
  ⟨46306, 46327, 3⟩,
  ⟨46327, 46558, 19⟩,
  ⟨46558, 46667, 12⟩,
  ⟨46667, 46791, 12⟩,
  ⟨46791, 47025, 18⟩,
  ⟨47025, 47031, 0⟩,
  ⟨47031, 47260, 20⟩,
  ⟨47260, 47398, 15⟩,
  ⟨47398, 47497, 8⟩,
  ⟨47497, 47734, 25⟩,
  ⟨47734, 47768, 3⟩,
  ⟨47768, 47973, 21⟩,
  ⟨47973, 48141, 13⟩,
  ⟨48141, 48213, 6⟩,
  ⟨48213, 48454, 20⟩,
  ⟨48454, 48517, 7⟩,
  ⟨48517, 48696, 18⟩,
  ⟨48696, 48896, 21⟩,
  ⟨48896, 48939, 1⟩,
  ⟨48939, 49184, 25⟩,
  ⟨49184, 49278, 9⟩,
  ⟨49278, 49430, 15⟩,
  ⟨49430, 49662, 20⟩,
  ⟨49662, 49677, 3⟩,
  ⟨49677, 49926, 23⟩,
  ⟨49926, 50049, 12⟩,
  ⟨50049, 50175, 15⟩,
  ⟨50175, 50426, 23⟩,
  ⟨50426, 50440, 0⟩,
  ⟨50440, 50678, 20⟩,
  ⟨50678, 50834, 11⟩,
  ⟨50834, 50932, 10⟩,
  ⟨50932, 51186, 20⟩,
  ⟨51186, 51231, 6⟩,
  ⟨51231, 51442, 22⟩,
  ⟨51442, 51631, 20⟩,
  ⟨51631, 51700, 7⟩,
  ⟨51700, 51958, 24⟩,
  ⟨51958, 52034, 7⟩,
  ⟨52034, 52218, 16⟩,
  ⟨52218, 52440, 18⟩,
  ⟨52440, 52479, 2⟩,
  ⟨52479, 52741, 26⟩,
  ⟨52741, 52849, 8⟩,
  ⟨52849, 53005, 17⟩,
  ⟨53005, 53261, 23⟩,
  ⟨53261, 53270, 2⟩,
  ⟨53270, 53536, 21⟩,
  ⟨53536, 53677, 15⟩,
  ⟨53677, 53804, 11⟩,
  ⟨53804, 54073, 25⟩,
  ⟨54073, 54096, 2⟩,
  ⟨54096, 54344, 19⟩,
  ⟨54344, 54518, 20⟩,
  ⟨54518, 54615, 10⟩,
  ⟨54615, 54888, 24⟩,
  ⟨54888, 54943, 4⟩,
  ⟨54943, 55163, 20⟩,
  ⟨55163, 55372, 18⟩,
  ⟨55372, 55439, 5⟩,
  ⟨55439, 55555, 9⟩,
  ⟨55555, 55804, 24⟩,
  ⟨55804, 56239, 44⟩,
  ⟨56239, 56666, 40⟩,
  ⟨56666, 56678, 1⟩,
  ⟨56678, 57120, 46⟩,
  ⟨57120, 57566, 40⟩,
  ⟨57566, 57800, 24⟩,
  ⟨57800, 58015, 18⟩,
  ⟨58015, 58468, 46⟩,
  ⟨58468, 58924, 36⟩,
  ⟨58924, 58956, 2⟩,
  ⟨58956, 59384, 44⟩,
  ⟨59384, 59847, 45⟩,
  ⟨59847, 60135, 24⟩,
  ⟨60135, 60314, 14⟩,
  ⟨60314, 60785, 43⟩,
  ⟨60785, 61259, 36⟩,
  ⟨61259, 61337, 6⟩,
  ⟨61337, 61737, 42⟩,
  ⟨61737, 62219, 43⟩,
  ⟨62219, 62564, 26⟩,
  ⟨62564, 62705, 13⟩,
  ⟨62705, 63194, 39⟩,
  ⟨63194, 63687, 51⟩,
  ⟨63687, 63815, 16⟩,
  ⟨63815, 64184, 28⟩,
  ⟨64184, 64685, 41⟩,
  ⟨64685, 65092, 33⟩,
  ⟨65092, 65190, 13⟩,
  ⟨65190, 65535, 27⟩,
  ⟨65535, 65536, 0⟩,
  ⟨65536, 65699, 20⟩,
  ⟨65699, 66212, 46⟩,
  ⟨66212, 66394, 13⟩,
  ⟨66394, 66729, 29⟩,
  ⟨66729, 67250, 51⟩,
  ⟨67250, 67722, 42⟩,
  ⟨67722, 67775, 7⟩,
  ⟨67775, 68304, 46⟩,
  ⟨68304, 68837, 45⟩,
  ⟨68837, 69076, 21⟩,
  ⟨69076, 69374, 23⟩,
  ⟨69374, 69915, 44⟩,
  ⟨69915, 70458, 52⟩,
  ⟨70458, 70461, 1⟩,
  ⟨70461, 71011, 52⟩,
  ⟨71011, 71565, 54⟩,
  ⟨71565, 71867, 25⟩,
  ⟨71867, 72124, 27⟩,
  ⟨72124, 72687, 48⟩,
  ⟨72687, 73254, 48⟩,
  ⟨73254, 73304, 4⟩,
  ⟨73304, 73826, 47⟩,
  ⟨73826, 74402, 52⟩,
  ⟨74402, 74770, 34⟩,
  ⟨74770, 74983, 20⟩,
  ⟨74983, 75568, 51⟩,
  ⟨75568, 76158, 53⟩,
  ⟨76158, 76266, 10⟩,
  ⟨76266, 76752, 38⟩,
  ⟨76752, 77351, 55⟩,
  ⟨77351, 77791, 46⟩,
  ⟨77791, 77955, 12⟩,
  ⟨77955, 78564, 50⟩,
  ⟨78564, 79177, 51⟩,
  ⟨79177, 79347, 16⟩,
  ⟨79347, 79795, 38⟩,
  ⟨79795, 80418, 59⟩,
  ⟨80418, 80934, 50⟩,
  ⟨80934, 81046, 11⟩,
  ⟨81046, 81679, 56⟩,
  ⟨81679, 82317, 60⟩,
  ⟨82317, 82552, 20⟩,
  ⟨82552, 82960, 34⟩,
  ⟨82960, 83608, 56⟩,
  ⟨83608, 84203, 49⟩]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem countBins9_verified : checkPrimeBins 20288 21814 countBins9 = true := by
  decide +kernel

private def countBins10 : List PrimeBin := [
  ⟨84203, 84261, 6⟩,
  ⟨84261, 84919, 57⟩,
  ⟨84919, 85582, 57⟩,
  ⟨85582, 85887, 27⟩,
  ⟨85887, 86250, 30⟩,
  ⟨86250, 86923, 57⟩,
  ⟨86923, 87602, 63⟩,
  ⟨87602, 87605, 0⟩,
  ⟨87605, 88286, 56⟩,
  ⟨88286, 88975, 56⟩,
  ⟨88975, 89357, 34⟩,
  ⟨89357, 89670, 34⟩,
  ⟨89670, 90370, 63⟩,
  ⟨90370, 91076, 57⟩,
  ⟨91076, 91145, 9⟩,
  ⟨91145, 91787, 54⟩,
  ⟨91787, 92504, 68⟩,
  ⟨92504, 92967, 46⟩,
  ⟨92967, 93226, 20⟩,
  ⟨93226, 93751, 45⟩,
  ⟨93751, 93954, 18⟩,
  ⟨93954, 94221, 23⟩,
  ⟨94221, 94688, 42⟩,
  ⟨94688, 94693, 1⟩,
  ⟨94693, 94827, 12⟩,
  ⟨94827, 95167, 30⟩,
  ⟨95167, 95427, 25⟩,
  ⟨95427, 95643, 22⟩,
  ⟨95643, 96122, 40⟩,
  ⟨96122, 96172, 4⟩,
  ⟨96172, 96603, 39⟩,
  ⟨96603, 96723, 6⟩,
  ⟨96723, 96923, 20⟩,
  ⟨96923, 97087, 14⟩,
  ⟨97087, 97573, 40⟩,
  ⟨97573, 97680, 9⟩,
  ⟨97680, 98061, 32⟩,
  ⟨98061, 98443, 29⟩,
  ⟨98443, 98551, 10⟩,
  ⟨98551, 98658, 8⟩,
  ⟨98658, 99045, 38⟩,
  ⟨99045, 99212, 15⟩,
  ⟨99212, 99540, 26⟩,
  ⟨99540, 99987, 40⟩,
  ⟨99987, 100001, 2⟩,
  ⟨100001, 100038, 2⟩,
  ⟨100038, 100501, 39⟩,
  ⟨100501, 100502, 0⟩,
  ⟨100502, 100539, 5⟩,
  ⟨100539, 100631, 7⟩,
  ⟨100631, 100768, 9⟩,
  ⟨100768, 101004, 19⟩,
  ⟨101004, 101005, 0⟩,
  ⟨101005, 101042, 3⟩,
  ⟨101042, 101510, 45⟩,
  ⟨101510, 101511, 0⟩,
  ⟨101511, 101548, 5⟩,
  ⟨101548, 101555, 0⟩,
  ⟨101555, 102018, 42⟩,
  ⟨102018, 102019, 1⟩,
  ⟨102019, 102056, 3⟩,
  ⟨102056, 102348, 30⟩,
  ⟨102348, 102529, 14⟩,
  ⟨102529, 102530, 0⟩,
  ⟨102530, 102567, 6⟩,
  ⟨102567, 102644, 5⟩,
  ⟨102644, 103042, 28⟩,
  ⟨103042, 103043, 1⟩,
  ⟨103043, 103080, 4⟩,
  ⟨103080, 103147, 6⟩,
  ⟨103147, 103558, 28⟩,
  ⟨103558, 103559, 0⟩,
  ⟨103559, 103596, 6⟩,
  ⟨103596, 103952, 25⟩,
  ⟨103952, 104076, 15⟩,
  ⟨104076, 104077, 0⟩,
  ⟨104077, 104115, 4⟩,
  ⟨104115, 104597, 42⟩,
  ⟨104597, 104598, 0⟩,
  ⟨104598, 104636, 1⟩,
  ⟨104636, 104697, 7⟩,
  ⟨104697, 104764, 9⟩,
  ⟨104764, 105120, 28⟩,
  ⟨105120, 105121, 0⟩,
  ⟨105121, 105160, 2⟩,
  ⟨105160, 105582, 40⟩,
  ⟨105582, 105646, 4⟩,
  ⟨105646, 105647, 0⟩,
  ⟨105647, 105686, 5⟩,
  ⟨105686, 106175, 35⟩,
  ⟨106175, 106176, 0⟩,
  ⟨106176, 106215, 5⟩,
  ⟨106215, 106406, 21⟩,
  ⟨106406, 106706, 27⟩,
  ⟨106706, 106707, 0⟩,
  ⟨106707, 106746, 3⟩,
  ⟨106746, 106791, 7⟩,
  ⟨106791, 107237, 37⟩,
  ⟨107237, 107240, 0⟩,
  ⟨107240, 107241, 0⟩,
  ⟨107241, 107280, 5⟩,
  ⟨107280, 107777, 34⟩,
  ⟨107777, 107778, 0⟩,
  ⟨107778, 107818, 1⟩,
  ⟨107818, 108074, 24⟩,
  ⟨108074, 108316, 24⟩,
  ⟨108316, 108317, 0⟩,
  ⟨108317, 108358, 2⟩,
  ⟨108358, 108858, 39⟩,
  ⟨108858, 108859, 0⟩,
  ⟨108859, 108900, 7⟩,
  ⟨108900, 108918, 2⟩,
  ⟨108918, 108926, 1⟩,
  ⟨108926, 109403, 45⟩,
  ⟨109403, 109404, 0⟩,
  ⟨109404, 109444, 3⟩,
  ⟨109444, 109768, 27⟩,
  ⟨109768, 109951, 20⟩,
  ⟨109951, 109952, 0⟩,
  ⟨109952, 109992, 2⟩,
  ⟨109992, 110501, 35⟩,
  ⟨110501, 110502, 0⟩,
  ⟨110502, 110542, 3⟩,
  ⟨110542, 110625, 12⟩,
  ⟨110625, 111054, 38⟩,
  ⟨111054, 111055, 0⟩,
  ⟨111055, 111095, 1⟩,
  ⟨111095, 111105, 1⟩,
  ⟨111105, 111489, 30⟩,
  ⟨111489, 111610, 11⟩,
  ⟨111610, 111611, 1⟩,
  ⟨111611, 111651, 3⟩,
  ⟨111651, 112169, 46⟩,
  ⟨112169, 112170, 0⟩,
  ⟨112170, 112210, 3⟩,
  ⟨112210, 112360, 18⟩,
  ⟨112360, 112730, 24⟩,
  ⟨112730, 112731, 0⟩,
  ⟨112731, 112771, 4⟩,
  ⟨112771, 113237, 50⟩,
  ⟨113237, 113294, 2⟩,
  ⟨113294, 113295, 0⟩,
  ⟨113295, 113327, 1⟩,
  ⟨113327, 113336, 1⟩,
  ⟨113336, 113861, 40⟩,
  ⟨113861, 113862, 0⟩,
  ⟨113862, 113903, 3⟩,
  ⟨113903, 114121, 20⟩,
  ⟨114121, 114431, 24⟩,
  ⟨114431, 114432, 0⟩,
  ⟨114432, 114473, 3⟩,
  ⟨114473, 115004, 45⟩,
  ⟨115004, 115005, 0⟩,
  ⟨115005, 115012, 0⟩,
  ⟨115012, 115046, 3⟩,
  ⟨115046, 115580, 44⟩,
  ⟨115580, 115581, 0⟩,
  ⟨115581, 115594, 1⟩,
  ⟨115594, 115621, 4⟩,
  ⟨115621, 115910, 34⟩,
  ⟨115910, 116158, 17⟩,
  ⟨116158, 116159, 1⟩,
  ⟨116159, 116200, 4⟩,
  ⟨116200, 116739, 41⟩,
  ⟨116739, 116740, 0⟩,
  ⟨116740, 116781, 2⟩,
  ⟨116781, 116815, 4⟩,
  ⟨116815, 117323, 45⟩,
  ⟨117323, 117324, 0⟩,
  ⟨117324, 117365, 4⟩,
  ⟨117365, 117727, 31⟩,
  ⟨117727, 117905, 19⟩,
  ⟨117905, 117910, 0⟩,
  ⟨117910, 117911, 1⟩,
  ⟨117911, 117952, 2⟩,
  ⟨117952, 118500, 45⟩,
  ⟨118500, 118501, 0⟩,
  ⟨118501, 118543, 2⟩,
  ⟨118543, 118646, 8⟩,
  ⟨118646, 119093, 39⟩]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem countBins10_verified : checkPrimeBins 42102 17445 countBins10 = true := by
  decide +kernel

private def countBins11 : List PrimeBin := [
  ⟨119093, 119094, 0⟩,
  ⟨119094, 119136, 5⟩,
  ⟨119136, 119572, 32⟩,
  ⟨119572, 119689, 12⟩,
  ⟨119689, 119690, 0⟩,
  ⟨119690, 119732, 3⟩,
  ⟨119732, 120264, 48⟩,
  ⟨120264, 120288, 2⟩,
  ⟨120288, 120289, 0⟩,
  ⟨120289, 120331, 4⟩,
  ⟨120331, 120506, 11⟩,
  ⟨120506, 120890, 38⟩,
  ⟨120890, 120891, 0⟩,
  ⟨120891, 120933, 5⟩,
  ⟨120933, 121447, 47⟩,
  ⟨121447, 121495, 4⟩,
  ⟨121495, 121496, 0⟩,
  ⟨121496, 121538, 4⟩,
  ⟨121538, 122103, 49⟩,
  ⟨122103, 122104, 0⟩,
  ⟨122104, 122146, 2⟩,
  ⟨122146, 122395, 24⟩,
  ⟨122395, 122669, 24⟩,
  ⟨122669, 122714, 2⟩,
  ⟨122714, 122715, 0⟩,
  ⟨122715, 122758, 4⟩,
  ⟨122758, 123328, 46⟩,
  ⟨123328, 123329, 0⟩,
  ⟨123329, 123351, 1⟩,
  ⟨123351, 123372, 0⟩,
  ⟨123372, 123945, 55⟩,
  ⟨123945, 123946, 0⟩,
  ⟨123946, 123989, 5⟩,
  ⟨123989, 124314, 27⟩,
  ⟨124314, 124565, 21⟩,
  ⟨124565, 124566, 0⟩,
  ⟨124566, 124609, 3⟩,
  ⟨124609, 125122, 44⟩,
  ⟨125122, 125188, 4⟩,
  ⟨125188, 125189, 0⟩,
  ⟨125189, 125233, 6⟩,
  ⟨125233, 125285, 3⟩,
  ⟨125285, 125814, 48⟩,
  ⟨125814, 125815, 0⟩,
  ⟨125815, 125859, 1⟩,
  ⟨125859, 126263, 37⟩,
  ⟨126263, 126444, 13⟩,
  ⟨126444, 126445, 0⟩,
  ⟨126445, 126489, 5⟩,
  ⟨126489, 127077, 43⟩,
  ⟨127077, 127078, 0⟩,
  ⟨127078, 127122, 3⟩,
  ⟨127122, 127249, 12⟩,
  ⟨127249, 127625, 31⟩,
  ⟨127625, 127713, 12⟩,
  ⟨127713, 127714, 0⟩,
  ⟨127714, 127757, 5⟩,
  ⟨127757, 128243, 38⟩,
  ⟨128243, 128352, 11⟩,
  ⟨128352, 128353, 0⟩,
  ⟨128353, 128397, 3⟩,
  ⟨128397, 128994, 56⟩,
  ⟨128994, 128995, 0⟩,
  ⟨128995, 129039, 4⟩,
  ⟨129039, 129244, 17⟩,
  ⟨129244, 129639, 37⟩,
  ⟨129639, 129640, 0⟩,
  ⟨129640, 129685, 3⟩,
  ⟨129685, 130177, 37⟩,
  ⟨130177, 130253, 7⟩,
  ⟨130253, 130288, 4⟩,
  ⟨130288, 130289, 0⟩,
  ⟨130289, 130334, 2⟩,
  ⟨130334, 130940, 52⟩,
  ⟨130940, 130941, 0⟩,
  ⟨130941, 130986, 4⟩,
  ⟨130986, 131071, 8⟩,
  ⟨131071, 131072, 0⟩,
  ⟨131072, 131270, 14⟩,
  ⟨131270, 131595, 27⟩,
  ⟨131595, 131596, 0⟩,
  ⟨131596, 131641, 5⟩,
  ⟨131641, 132253, 49⟩,
  ⟨132253, 132254, 0⟩,
  ⟨132254, 132295, 4⟩,
  ⟨132295, 132300, 1⟩,
  ⟨132300, 132781, 46⟩,
  ⟨132781, 132915, 9⟩,
  ⟨132915, 132916, 0⟩,
  ⟨132916, 132962, 5⟩,
  ⟨132962, 133328, 33⟩,
  ⟨133328, 133580, 19⟩,
  ⟨133580, 133581, 0⟩,
  ⟨133581, 133628, 2⟩,
  ⟨133628, 134248, 52⟩,
  ⟨134248, 134249, 0⟩,
  ⟨134249, 134296, 6⟩,
  ⟨134296, 134369, 8⟩,
  ⟨134369, 134920, 39⟩,
  ⟨134920, 134921, 1⟩,
  ⟨134921, 134969, 3⟩,
  ⟨134969, 135418, 39⟩,
  ⟨135418, 135436, 3⟩,
  ⟨135436, 135595, 14⟩,
  ⟨135595, 135596, 0⟩,
  ⟨135596, 135644, 7⟩,
  ⟨135644, 136273, 51⟩,
  ⟨136273, 136274, 0⟩,
  ⟨136274, 136322, 4⟩,
  ⟨136322, 136475, 19⟩,
  ⟨136475, 136955, 43⟩,
  ⟨136955, 136956, 0⟩,
  ⟨136956, 137005, 7⟩,
  ⟨137005, 137541, 44⟩,
  ⟨137541, 137640, 8⟩,
  ⟨137640, 137641, 0⟩,
  ⟨137641, 137690, 2⟩,
  ⟨137690, 138145, 38⟩,
  ⟨138145, 138329, 16⟩,
  ⟨138329, 138330, 0⟩,
  ⟨138330, 138379, 4⟩,
  ⟨138379, 138615, 23⟩,
  ⟨138615, 139021, 31⟩,
  ⟨139021, 139022, 0⟩,
  ⟨139022, 139072, 2⟩,
  ⟨139072, 139697, 53⟩,
  ⟨139697, 139717, 2⟩,
  ⟨139717, 139718, 0⟩,
  ⟨139718, 139768, 6⟩,
  ⟨139768, 140416, 53⟩,
  ⟨140416, 140417, 1⟩,
  ⟨140417, 140467, 5⟩,
  ⟨140467, 140788, 30⟩,
  ⟨140788, 140908, 12⟩,
  ⟨140908, 141119, 14⟩,
  ⟨141119, 141120, 0⟩,
  ⟨141120, 141170, 4⟩,
  ⟨141170, 141825, 60⟩,
  ⟨141825, 141826, 0⟩,
  ⟨141826, 141876, 6⟩,
  ⟨141876, 141887, 0⟩,
  ⟨141887, 142535, 49⟩,
  ⟨142535, 142536, 0⟩,
  ⟨142536, 142586, 7⟩,
  ⟨142586, 142995, 35⟩,
  ⟨142995, 143248, 13⟩,
  ⟨143248, 143249, 1⟩,
  ⟨143249, 143299, 6⟩,
  ⟨143299, 143726, 36⟩,
  ⟨143726, 143965, 17⟩,
  ⟨143965, 143966, 0⟩,
  ⟨143966, 144016, 5⟩,
  ⟨144016, 144112, 6⟩,
  ⟨144112, 144685, 46⟩,
  ⟨144685, 144686, 0⟩,
  ⟨144686, 144737, 5⟩,
  ⟨144737, 145237, 39⟩,
  ⟨145237, 145409, 12⟩,
  ⟨145409, 145410, 0⟩,
  ⟨145410, 145461, 6⟩,
  ⟨145461, 146137, 62⟩,
  ⟨146137, 146138, 0⟩,
  ⟨146138, 146189, 3⟩,
  ⟨146189, 146371, 17⟩,
  ⟨146371, 146601, 17⟩,
  ⟨146601, 146868, 23⟩,
  ⟨146868, 146869, 0⟩,
  ⟨146869, 146920, 3⟩,
  ⟨146920, 147514, 52⟩,
  ⟨147514, 147603, 7⟩,
  ⟨147603, 147604, 0⟩,
  ⟨147604, 147655, 5⟩,
  ⟨147655, 148342, 53⟩,
  ⟨148342, 148343, 0⟩,
  ⟨148343, 148394, 4⟩,
  ⟨148394, 148666, 22⟩,
  ⟨148666, 149084, 40⟩,
  ⟨149084, 149085, 0⟩,
  ⟨149085, 149136, 6⟩,
  ⟨149136, 149533, 39⟩]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem countBins11_verified : checkPrimeBins 59547 15220 countBins11 = true := by
  decide +kernel

private def countBins12 : List PrimeBin := [
  ⟨149533, 149827, 22⟩,
  ⟨149827, 149830, 0⟩,
  ⟨149830, 149831, 0⟩,
  ⟨149831, 149882, 5⟩,
  ⟨149882, 150580, 60⟩,
  ⟨150580, 150581, 0⟩,
  ⟨150581, 150632, 6⟩,
  ⟨150632, 150997, 29⟩,
  ⟨150997, 151333, 27⟩,
  ⟨151333, 151334, 0⟩,
  ⟨151334, 151386, 6⟩,
  ⟨151386, 152090, 67⟩,
  ⟨152090, 152091, 0⟩,
  ⟨152091, 152144, 3⟩,
  ⟨152144, 152176, 1⟩,
  ⟨152176, 152523, 30⟩,
  ⟨152523, 152851, 31⟩,
  ⟨152851, 152852, 0⟩,
  ⟨152852, 152905, 4⟩,
  ⟨152905, 153364, 35⟩,
  ⟨153364, 153616, 24⟩,
  ⟨153616, 153617, 0⟩,
  ⟨153617, 153670, 3⟩,
  ⟨153670, 154385, 59⟩,
  ⟨154385, 154386, 0⟩,
  ⟨154386, 154439, 5⟩,
  ⟨154439, 154562, 6⟩,
  ⟨154562, 155157, 50⟩,
  ⟨155157, 155158, 0⟩,
  ⟨155158, 155211, 7⟩,
  ⟨155211, 155574, 29⟩,
  ⟨155574, 155769, 21⟩,
  ⟨155769, 155933, 16⟩,
  ⟨155933, 155934, 0⟩,
  ⟨155934, 155987, 0⟩,
  ⟨155987, 156713, 56⟩,
  ⟨156713, 156714, 0⟩,
  ⟨156714, 156767, 4⟩,
  ⟨156767, 156985, 16⟩,
  ⟨156985, 157497, 49⟩,
  ⟨157497, 157498, 0⟩,
  ⟨157498, 157552, 4⟩,
  ⟨157552, 158211, 50⟩,
  ⟨158211, 158285, 6⟩,
  ⟨158285, 158286, 0⟩,
  ⟨158286, 158340, 3⟩,
  ⟨158340, 158685, 31⟩,
  ⟨158685, 159077, 27⟩,
  ⟨159077, 159078, 0⟩,
  ⟨159078, 159133, 4⟩,
  ⟨159133, 159447, 26⟩,
  ⟨159447, 159873, 44⟩,
  ⟨159873, 159874, 0⟩,
  ⟨159874, 159929, 2⟩,
  ⟨159929, 160673, 61⟩,
  ⟨160673, 160674, 0⟩,
  ⟨160674, 160692, 2⟩,
  ⟨160692, 160728, 4⟩,
  ⟨160728, 161477, 60⟩,
  ⟨161477, 161478, 0⟩,
  ⟨161478, 161533, 5⟩,
  ⟨161533, 161859, 27⟩,
  ⟨161859, 161947, 8⟩,
  ⟨161947, 162285, 24⟩,
  ⟨162285, 162286, 0⟩,
  ⟨162286, 162341, 3⟩,
  ⟨162341, 163097, 66⟩,
  ⟨163097, 163098, 0⟩,
  ⟨163098, 163153, 6⟩,
  ⟨163153, 163212, 6⟩,
  ⟨163212, 163913, 57⟩,
  ⟨163913, 163914, 0⟩,
  ⟨163914, 163969, 1⟩,
  ⟨163969, 164487, 50⟩,
  ⟨164487, 164733, 18⟩,
  ⟨164733, 164734, 0⟩,
  ⟨164734, 164790, 4⟩,
  ⟨164790, 165096, 21⟩,
  ⟨165096, 165557, 37⟩,
  ⟨165557, 165558, 0⟩,
  ⟨165558, 165614, 6⟩,
  ⟨165614, 165772, 12⟩,
  ⟨165772, 166385, 45⟩,
  ⟨166385, 166386, 0⟩,
  ⟨166386, 166442, 6⟩,
  ⟨166442, 167067, 54⟩,
  ⟨167067, 167217, 16⟩,
  ⟨167217, 167218, 0⟩,
  ⟨167218, 167275, 5⟩,
  ⟨167275, 168054, 59⟩,
  ⟨168054, 168055, 0⟩,
  ⟨168055, 168112, 5⟩,
  ⟨168112, 168372, 18⟩,
  ⟨168372, 168398, 1⟩,
  ⟨168398, 168895, 37⟩,
  ⟨168895, 168896, 0⟩,
  ⟨168896, 168953, 5⟩,
  ⟨168953, 169687, 61⟩,
  ⟨169687, 169740, 4⟩,
  ⟨169740, 169741, 0⟩,
  ⟨169741, 169799, 6⟩,
  ⟨169799, 170589, 70⟩,
  ⟨170589, 170590, 0⟩,
  ⟨170590, 170648, 6⟩,
  ⟨170648, 171012, 30⟩,
  ⟨171012, 171442, 32⟩,
  ⟨171442, 171443, 0⟩,
  ⟨171443, 171502, 6⟩,
  ⟨171502, 171766, 25⟩,
  ⟨171766, 172300, 44⟩,
  ⟨172300, 172301, 0⟩,
  ⟨172301, 172348, 5⟩,
  ⟨172348, 172360, 2⟩,
  ⟨172360, 173162, 66⟩,
  ⟨173162, 173163, 0⟩,
  ⟨173163, 173222, 7⟩,
  ⟨173222, 173694, 34⟩,
  ⟨173694, 174028, 30⟩,
  ⟨174028, 174029, 0⟩,
  ⟨174029, 174089, 7⟩,
  ⟨174089, 174899, 64⟩,
  ⟨174899, 174900, 0⟩,
  ⟨174900, 174960, 7⟩,
  ⟨174960, 175050, 5⟩,
  ⟨175050, 175202, 8⟩,
  ⟨175202, 175774, 43⟩,
  ⟨175774, 175775, 0⟩,
  ⟨175775, 175835, 4⟩,
  ⟨175835, 176417, 59⟩,
  ⟨176417, 176653, 25⟩,
  ⟨176653, 176654, 0⟩,
  ⟨176654, 176715, 4⟩,
  ⟨176715, 177537, 64⟩,
  ⟨177537, 177538, 0⟩,
  ⟨177538, 177599, 3⟩,
  ⟨177599, 177795, 12⟩,
  ⟨177795, 178425, 53⟩,
  ⟨178425, 178426, 0⟩,
  ⟨178426, 178487, 6⟩,
  ⟨178487, 178706, 22⟩,
  ⟨178706, 179184, 42⟩,
  ⟨179184, 179318, 10⟩,
  ⟨179318, 179319, 0⟩,
  ⟨179319, 179380, 5⟩,
  ⟨179380, 180215, 77⟩,
  ⟨180215, 180216, 0⟩,
  ⟨180216, 180277, 7⟩,
  ⟨180277, 180583, 28⟩,
  ⟨180583, 181117, 31⟩,
  ⟨181117, 181118, 0⟩,
  ⟨181118, 181179, 3⟩,
  ⟨181179, 181993, 66⟩,
  ⟨181993, 182023, 3⟩,
  ⟨182023, 182024, 0⟩,
  ⟨182024, 182085, 6⟩,
  ⟨182085, 182280, 20⟩,
  ⟨182280, 182934, 58⟩,
  ⟨182934, 182935, 0⟩,
  ⟨182935, 182997, 4⟩,
  ⟨182997, 183414, 33⟩,
  ⟨183414, 183849, 35⟩,
  ⟨183849, 183850, 0⟩,
  ⟨183850, 183912, 4⟩,
  ⟨183912, 184769, 73⟩,
  ⟨184769, 184770, 0⟩,
  ⟨184770, 184831, 4⟩,
  ⟨184831, 184846, 2⟩,
  ⟨184846, 185693, 72⟩,
  ⟨185693, 185694, 0⟩,
  ⟨185694, 185756, 8⟩,
  ⟨185756, 185925, 16⟩,
  ⟨185925, 186290, 35⟩,
  ⟨186290, 186622, 22⟩,
  ⟨186622, 186623, 0⟩,
  ⟨186623, 186685, 6⟩,
  ⟨186685, 187556, 76⟩,
  ⟨187556, 187557, 0⟩,
  ⟨187557, 187619, 3⟩,
  ⟨187619, 187745, 11⟩,
  ⟨187745, 188494, 58⟩]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem countBins12_verified : checkPrimeBins 74767 19480 countBins12 = true := by
  decide +kernel

private def countBins13 : List PrimeBin := [
  ⟨188494, 188495, 0⟩,
  ⟨188495, 188557, 3⟩,
  ⟨188557, 189211, 53⟩,
  ⟨189211, 189437, 22⟩,
  ⟨189437, 189438, 0⟩,
  ⟨189438, 189500, 7⟩,
  ⟨189500, 189644, 13⟩,
  ⟨189644, 190385, 58⟩,
  ⟨190385, 190386, 0⟩,
  ⟨190386, 190448, 4⟩,
  ⟨190448, 190689, 19⟩,
  ⟨190689, 191337, 51⟩,
  ⟨191337, 191338, 0⟩,
  ⟨191338, 191400, 3⟩,
  ⟨191400, 192178, 69⟩,
  ⟨192178, 192294, 10⟩,
  ⟨192294, 192295, 0⟩,
  ⟨192295, 192358, 7⟩,
  ⟨192358, 193256, 76⟩,
  ⟨193256, 193257, 0⟩,
  ⟨193257, 193320, 3⟩,
  ⟨193320, 193437, 11⟩,
  ⟨193437, 193679, 21⟩,
  ⟨193679, 194223, 47⟩,
  ⟨194223, 194224, 0⟩,
  ⟨194224, 194287, 4⟩,
  ⟨194287, 195192, 69⟩,
  ⟨195192, 195195, 1⟩,
  ⟨195195, 195196, 0⟩,
  ⟨195196, 195259, 6⟩,
  ⟨195259, 196171, 75⟩,
  ⟨196171, 196172, 0⟩,
  ⟨196172, 196236, 5⟩,
  ⟨196236, 196716, 36⟩,
  ⟨196716, 197152, 35⟩,
  ⟨197152, 197153, 0⟩,
  ⟨197153, 197218, 4⟩,
  ⟨197218, 197306, 11⟩,
  ⟨197306, 198138, 69⟩,
  ⟨198138, 198139, 1⟩,
  ⟨198139, 198204, 4⟩,
  ⟨198204, 198252, 4⟩,
  ⟨198252, 199129, 74⟩,
  ⟨199129, 199130, 0⟩,
  ⟨199130, 199196, 4⟩,
  ⟨199196, 199800, 49⟩,
  ⟨199800, 200125, 26⟩,
  ⟨200125, 200126, 0⟩,
  ⟨200126, 200192, 7⟩,
  ⟨200192, 201126, 70⟩,
  ⟨201126, 201127, 0⟩,
  ⟨201127, 201194, 5⟩,
  ⟨201194, 201252, 6⟩,
  ⟨201252, 201360, 6⟩,
  ⟨201360, 202132, 73⟩,
  ⟨202132, 202133, 0⟩,
  ⟨202133, 202200, 2⟩,
  ⟨202200, 202933, 57⟩,
  ⟨202933, 203143, 14⟩,
  ⟨203143, 203144, 0⟩,
  ⟨203144, 203212, 4⟩,
  ⟨203212, 204159, 79⟩,
  ⟨204159, 204160, 0⟩,
  ⟨204160, 204228, 3⟩,
  ⟨204228, 204518, 26⟩,
  ⟨204518, 205180, 51⟩,
  ⟨205180, 205181, 0⟩,
  ⟨205181, 205250, 6⟩,
  ⟨205250, 205277, 2⟩,
  ⟨205277, 206115, 70⟩,
  ⟨206115, 206206, 8⟩,
  ⟨206206, 206207, 0⟩,
  ⟨206207, 206277, 8⟩,
  ⟨206277, 207238, 74⟩,
  ⟨207238, 207239, 1⟩,
  ⟨207239, 207309, 7⟩,
  ⟨207309, 207725, 41⟩,
  ⟨207725, 208275, 43⟩,
  ⟨208275, 208276, 0⟩,
  ⟨208276, 208346, 8⟩,
  ⟨208346, 209317, 80⟩,
  ⟨209317, 209318, 0⟩,
  ⟨209318, 209347, 3⟩,
  ⟨209347, 209382, 5⟩,
  ⟨209382, 209388, 0⟩,
  ⟨209388, 210364, 90⟩,
  ⟨210364, 210365, 0⟩,
  ⟨210365, 210435, 5⟩,
  ⟨210435, 210982, 43⟩,
  ⟨210982, 211416, 36⟩,
  ⟨211416, 211417, 0⟩,
  ⟨211417, 211488, 5⟩,
  ⟨211488, 212474, 77⟩,
  ⟨212474, 212475, 0⟩,
  ⟨212475, 212546, 3⟩,
  ⟨212546, 212630, 7⟩,
  ⟨212630, 213537, 72⟩,
  ⟨213537, 213538, 0⟩,
  ⟨213538, 213570, 3⟩,
  ⟨213570, 213609, 2⟩,
  ⟨213609, 214291, 57⟩,
  ⟨214291, 214605, 26⟩,
  ⟨214605, 214606, 0⟩,
  ⟨214606, 214678, 8⟩,
  ⟨214678, 215679, 73⟩,
  ⟨215679, 215680, 0⟩,
  ⟨215680, 215751, 6⟩,
  ⟨215751, 215965, 19⟩,
  ⟨215965, 216758, 58⟩,
  ⟨216758, 216759, 0⟩,
  ⟨216759, 216830, 7⟩,
  ⟨216830, 217652, 67⟩,
  ⟨217652, 217841, 16⟩,
  ⟨217841, 217842, 0⟩,
  ⟨217842, 217843, 0⟩,
  ⟨217843, 217915, 5⟩,
  ⟨217915, 218932, 81⟩,
  ⟨218932, 218933, 0⟩,
  ⟨218933, 219005, 9⟩,
  ⟨219005, 219352, 25⟩,
  ⟨219352, 220027, 69⟩,
  ⟨220027, 220028, 0⟩,
  ⟨220028, 220101, 2⟩,
  ⟨220101, 221065, 75⟩,
  ⟨221065, 221128, 7⟩,
  ⟨221128, 221129, 0⟩,
  ⟨221129, 221202, 5⟩,
  ⟨221202, 222198, 85⟩,
  ⟨222198, 222234, 1⟩,
  ⟨222234, 222235, 0⟩,
  ⟨222235, 222308, 4⟩,
  ⟨222308, 222792, 37⟩,
  ⟨222792, 223346, 53⟩,
  ⟨223346, 223347, 0⟩,
  ⟨223347, 223420, 4⟩,
  ⟨223420, 224463, 82⟩,
  ⟨224463, 224464, 0⟩,
  ⟨224464, 224532, 6⟩,
  ⟨224532, 224537, 0⟩,
  ⟨224537, 225586, 87⟩,
  ⟨225586, 225587, 0⟩,
  ⟨225587, 225660, 6⟩,
  ⟨225660, 226286, 50⟩,
  ⟨226286, 226642, 27⟩,
  ⟨226642, 226714, 7⟩,
  ⟨226714, 226715, 0⟩,
  ⟨226715, 226789, 6⟩,
  ⟨226789, 227848, 85⟩,
  ⟨227848, 227849, 1⟩,
  ⟨227849, 227924, 3⟩,
  ⟨227924, 228053, 8⟩,
  ⟨228053, 228988, 85⟩,
  ⟨228988, 228989, 1⟩,
  ⟨228989, 229064, 3⟩,
  ⟨229064, 229834, 72⟩,
  ⟨229834, 230133, 25⟩,
  ⟨230133, 230134, 0⟩,
  ⟨230134, 230209, 5⟩,
  ⟨230209, 231175, 79⟩,
  ⟨231175, 231284, 6⟩,
  ⟨231284, 231285, 0⟩,
  ⟨231285, 231360, 9⟩,
  ⟨231360, 231629, 25⟩,
  ⟨231629, 232441, 59⟩,
  ⟨232441, 232442, 0⟩,
  ⟨232442, 232517, 6⟩,
  ⟨232517, 233438, 71⟩,
  ⟨233438, 233604, 8⟩,
  ⟨233604, 233605, 0⟩,
  ⟨233605, 233681, 6⟩,
  ⟨233681, 234773, 88⟩,
  ⟨234773, 234774, 0⟩,
  ⟨234774, 234850, 8⟩,
  ⟨234850, 235261, 35⟩,
  ⟨235261, 235799, 38⟩,
  ⟨235799, 235947, 10⟩,
  ⟨235947, 235948, 0⟩,
  ⟨235948, 236025, 6⟩,
  ⟨236025, 237098, 83⟩,
  ⟨237098, 237127, 0⟩]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem countBins13_verified : checkPrimeBins 94247 24317 countBins13 = true := by
  decide +kernel

private def countBins14 : List PrimeBin := [
  ⟨237127, 237128, 0⟩,
  ⟨237128, 237205, 9⟩,
  ⟨237205, 238313, 86⟩,
  ⟨238313, 238314, 0⟩,
  ⟨238314, 238392, 7⟩,
  ⟨238392, 238950, 47⟩,
  ⟨238950, 239505, 39⟩,
  ⟨239505, 239506, 0⟩,
  ⟨239506, 239584, 9⟩,
  ⟨239584, 240515, 75⟩,
  ⟨240515, 240703, 13⟩,
  ⟨240703, 240704, 0⟩,
  ⟨240704, 240782, 8⟩,
  ⟨240782, 240816, 2⟩,
  ⟨240816, 241907, 96⟩,
  ⟨241907, 241908, 0⟩,
  ⟨241908, 241987, 9⟩,
  ⟨241987, 242697, 56⟩,
  ⟨242697, 243117, 28⟩,
  ⟨243117, 243118, 0⟩,
  ⟨243118, 243197, 8⟩,
  ⟨243197, 244333, 90⟩,
  ⟨244333, 244334, 0⟩,
  ⟨244334, 244414, 10⟩,
  ⟨244414, 244593, 16⟩,
  ⟨244593, 245325, 59⟩,
  ⟨245325, 245555, 17⟩,
  ⟨245555, 245556, 0⟩,
  ⟨245556, 245637, 8⟩,
  ⟨245637, 246503, 67⟩,
  ⟨246503, 246783, 26⟩,
  ⟨246783, 246784, 0⟩,
  ⟨246784, 246866, 8⟩,
  ⟨246866, 248017, 92⟩,
  ⟨248017, 248018, 0⟩,
  ⟨248018, 248100, 10⟩,
  ⟨248100, 248428, 27⟩,
  ⟨248428, 249258, 72⟩,
  ⟨249258, 249259, 0⟩,
  ⟨249259, 249342, 5⟩,
  ⟨249342, 250231, 71⟩,
  ⟨250231, 250368, 8⟩,
  ⟨250368, 250505, 9⟩,
  ⟨250505, 250506, 0⟩,
  ⟨250506, 250589, 2⟩,
  ⟨250589, 251758, 102⟩,
  ⟨251758, 251759, 0⟩,
  ⟨251759, 251842, 6⟩,
  ⟨251842, 252324, 42⟩,
  ⟨252324, 253017, 53⟩,
  ⟨253017, 253018, 0⟩,
  ⟨253018, 253102, 3⟩,
  ⟨253102, 254283, 98⟩,
  ⟨254283, 254284, 0⟩,
  ⟨254284, 254295, 1⟩,
  ⟨254295, 254368, 2⟩,
  ⟨254368, 255236, 75⟩,
  ⟨255236, 255555, 25⟩,
  ⟨255555, 255556, 0⟩,
  ⟨255556, 255640, 6⟩,
  ⟨255640, 256281, 54⟩,
  ⟨256281, 256833, 40⟩,
  ⟨256833, 256834, 0⟩,
  ⟨256834, 256919, 5⟩,
  ⟨256919, 258118, 92⟩,
  ⟨258118, 258119, 1⟩,
  ⟨258119, 258204, 7⟩,
  ⟨258204, 258283, 6⟩,
  ⟨258283, 259409, 91⟩,
  ⟨259409, 259410, 0⟩,
  ⟨259410, 259496, 6⟩,
  ⟨259496, 260300, 63⟩,
  ⟨260300, 260341, 3⟩,
  ⟨260341, 260707, 28⟩,
  ⟨260707, 260708, 0⟩,
  ⟨260708, 260793, 8⟩,
  ⟨260793, 262011, 91⟩,
  ⟨262011, 262012, 0⟩,
  ⟨262012, 262097, 5⟩,
  ⟨262097, 262143, 7⟩,
  ⟨262143, 262144, 0⟩,
  ⟨262144, 262333, 15⟩,
  ⟨262333, 263322, 79⟩,
  ⟨263322, 263323, 1⟩,
  ⟨263323, 263408, 5⟩,
  ⟨263408, 264382, 82⟩,
  ⟨264382, 264639, 17⟩,
  ⟨264639, 264640, 0⟩,
  ⟨264640, 264725, 3⟩,
  ⟨264725, 265548, 73⟩,
  ⟨265548, 265963, 32⟩,
  ⟨265963, 265964, 0⟩,
  ⟨265964, 266049, 7⟩,
  ⟨266049, 266447, 34⟩,
  ⟨266447, 267293, 67⟩,
  ⟨267293, 267294, 0⟩,
  ⟨267294, 267379, 7⟩,
  ⟨267379, 268528, 99⟩,
  ⟨268528, 268630, 7⟩,
  ⟨268630, 268631, 0⟩,
  ⟨268631, 268717, 4⟩,
  ⟨268717, 269974, 108⟩,
  ⟨269974, 269975, 0⟩,
  ⟨269975, 270061, 7⟩,
  ⟨270061, 270625, 50⟩,
  ⟨270625, 270859, 20⟩,
  ⟨270859, 271324, 35⟩,
  ⟨271324, 271325, 0⟩,
  ⟨271325, 271412, 7⟩,
  ⟨271412, 272681, 102⟩,
  ⟨272681, 272682, 0⟩,
  ⟨272682, 272739, 5⟩,
  ⟨272739, 272770, 2⟩,
  ⟨272770, 274045, 93⟩,
  ⟨274045, 274046, 0⟩,
  ⟨274046, 274134, 8⟩,
  ⟨274134, 274869, 59⟩,
  ⟨274869, 275416, 42⟩,
  ⟨275416, 275417, 0⟩,
  ⟨275417, 275505, 10⟩,
  ⟨275505, 276276, 65⟩,
  ⟨276276, 276794, 41⟩,
  ⟨276794, 276795, 0⟩,
  ⟨276795, 276884, 9⟩,
  ⟨276884, 277016, 11⟩,
  ⟨277016, 278178, 86⟩,
  ⟨278178, 278179, 0⟩,
  ⟨278179, 278268, 8⟩,
  ⟨278268, 279180, 74⟩,
  ⟨279180, 279569, 25⟩,
  ⟨279569, 279570, 0⟩,
  ⟨279570, 279660, 11⟩,
  ⟨279660, 280967, 107⟩,
  ⟨280967, 280968, 0⟩,
  ⟨280968, 281059, 5⟩,
  ⟨281059, 281361, 26⟩,
  ⟨281361, 281801, 37⟩,
  ⟨281801, 282372, 46⟩,
  ⟨282372, 282373, 0⟩,
  ⟨282373, 282465, 10⟩,
  ⟨282465, 283559, 78⟩,
  ⟨283559, 283784, 18⟩,
  ⟨283784, 283785, 0⟩,
  ⟨283785, 283877, 10⟩,
  ⟨283877, 285203, 113⟩,
  ⟨285203, 285204, 0⟩,
  ⟨285204, 285298, 7⟩,
  ⟨285298, 285774, 40⟩,
  ⟨285774, 286630, 59⟩,
  ⟨286630, 286631, 0⟩,
  ⟨286631, 286725, 8⟩,
  ⟨286725, 287437, 54⟩,
  ⟨287437, 288006, 34⟩,
  ⟨288006, 288064, 5⟩,
  ⟨288064, 288065, 0⟩,
  ⟨288065, 288159, 4⟩,
  ⟨288159, 289505, 116⟩,
  ⟨289505, 289506, 0⟩,
  ⟨289506, 289600, 6⟩,
  ⟨289600, 290256, 55⟩,
  ⟨290256, 290953, 54⟩,
  ⟨290953, 290954, 0⟩,
  ⟨290954, 291048, 11⟩,
  ⟨291048, 292408, 102⟩,
  ⟨292408, 292409, 0⟩,
  ⟨292409, 292504, 9⟩,
  ⟨292504, 292523, 1⟩,
  ⟨292523, 293186, 52⟩,
  ⟨293186, 293871, 47⟩,
  ⟨293871, 293872, 0⟩,
  ⟨293872, 293968, 4⟩,
  ⟨293968, 294808, 71⟩,
  ⟨294808, 295341, 43⟩,
  ⟨295341, 295342, 0⟩,
  ⟨295342, 295438, 7⟩,
  ⟨295438, 296818, 109⟩,
  ⟨296818, 296819, 1⟩,
  ⟨296819, 296915, 6⟩,
  ⟨296915, 297111, 16⟩,
  ⟨297111, 298303, 89⟩]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem countBins14_verified : checkPrimeBins 118564 30588 countBins14 = true := by
  decide +kernel

private def countBins15 : List PrimeBin := [
  ⟨298303, 298304, 0⟩,
  ⟨298304, 298400, 8⟩,
  ⟨298400, 299050, 45⟩,
  ⟨299050, 299432, 31⟩,
  ⟨299432, 299795, 28⟩,
  ⟨299795, 299796, 0⟩,
  ⟨299796, 299893, 6⟩,
  ⟨299893, 301294, 116⟩,
  ⟨301294, 301295, 0⟩,
  ⟨301295, 301393, 8⟩,
  ⟨301393, 301771, 32⟩,
  ⟨301771, 302801, 73⟩,
  ⟨302801, 302802, 0⟩,
  ⟨302802, 302900, 8⟩,
  ⟨302900, 304128, 109⟩,
  ⟨304128, 304316, 13⟩,
  ⟨304316, 304317, 0⟩,
  ⟨304317, 304415, 8⟩,
  ⟨304415, 305031, 58⟩,
  ⟨305031, 305838, 64⟩,
  ⟨305838, 305839, 1⟩,
  ⟨305839, 305938, 8⟩,
  ⟨305938, 306504, 45⟩,
  ⟨306504, 307368, 72⟩,
  ⟨307368, 307369, 0⟩,
  ⟨307369, 307468, 6⟩,
  ⟨307468, 308898, 102⟩,
  ⟨308898, 308905, 1⟩,
  ⟨308905, 308906, 0⟩,
  ⟨308906, 309005, 8⟩,
  ⟨309005, 310450, 114⟩,
  ⟨310450, 310451, 0⟩,
  ⟨310451, 310551, 8⟩,
  ⟨310551, 311132, 45⟩,
  ⟨311132, 311311, 14⟩,
  ⟨311311, 312003, 47⟩,
  ⟨312003, 312004, 0⟩,
  ⟨312004, 312105, 11⟩,
  ⟨312105, 313564, 118⟩,
  ⟨313564, 313565, 0⟩,
  ⟨313565, 313665, 11⟩,
  ⟨313665, 313743, 9⟩,
  ⟨313743, 315132, 110⟩,
  ⟨315132, 315133, 0⟩,
  ⟨315133, 315234, 5⟩,
  ⟨315234, 316194, 77⟩,
  ⟨316194, 316708, 44⟩,
  ⟨316708, 316709, 0⟩,
  ⟨316709, 316811, 8⟩,
  ⟨316811, 317354, 45⟩,
  ⟨317354, 318292, 79⟩,
  ⟨318292, 318293, 0⟩,
  ⟨318293, 318395, 9⟩,
  ⟨318395, 318664, 19⟩,
  ⟨318664, 319884, 105⟩,
  ⟨319884, 319885, 0⟩,
  ⟨319885, 319988, 9⟩,
  ⟨319988, 321153, 91⟩,
  ⟨321153, 321484, 31⟩,
  ⟨321484, 321485, 0⟩,
  ⟨321485, 321588, 6⟩,
  ⟨321588, 323092, 120⟩,
  ⟨323092, 323093, 1⟩,
  ⟨323093, 323197, 5⟩,
  ⟨323197, 323662, 37⟩,
  ⟨323662, 323701, 1⟩,
  ⟨323701, 324708, 81⟩,
  ⟨324708, 324709, 0⟩,
  ⟨324709, 324813, 10⟩,
  ⟨324813, 326190, 118⟩,
  ⟨326190, 326332, 6⟩,
  ⟨326332, 326333, 0⟩,
  ⟨326333, 326438, 4⟩,
  ⟨326438, 327964, 129⟩,
  ⟨327964, 327965, 0⟩,
  ⟨327965, 328071, 10⟩,
  ⟨328071, 328738, 47⟩,
  ⟨328738, 329604, 67⟩,
  ⟨329604, 329605, 0⟩,
  ⟨329605, 329712, 11⟩,
  ⟨329712, 330175, 37⟩,
  ⟨330175, 331253, 85⟩,
  ⟨331253, 331254, 0⟩,
  ⟨331254, 331306, 4⟩,
  ⟨331306, 331361, 6⟩,
  ⟨331361, 332910, 117⟩,
  ⟨332910, 332911, 0⟩,
  ⟨332911, 333018, 7⟩,
  ⟨333018, 333894, 73⟩,
  ⟨333894, 334575, 52⟩,
  ⟨334575, 334576, 0⟩,
  ⟨334576, 334684, 8⟩,
  ⟨334684, 336248, 124⟩,
  ⟨336248, 336249, 0⟩,
  ⟨336249, 336358, 6⟩,
  ⟨336358, 336502, 9⟩,
  ⟨336502, 336779, 28⟩,
  ⟨336779, 337930, 94⟩,
  ⟨337930, 337931, 0⟩,
  ⟨337931, 338040, 8⟩,
  ⟨338040, 339130, 83⟩,
  ⟨339130, 339620, 32⟩,
  ⟨339620, 339621, 0⟩,
  ⟨339621, 339730, 10⟩,
  ⟨339730, 341319, 125⟩,
  ⟨341319, 341320, 0⟩,
  ⟨341320, 341429, 7⟩,
  ⟨341429, 341779, 30⟩,
  ⟨341779, 343026, 94⟩,
  ⟨343026, 343027, 0⟩,
  ⟨343027, 343136, 7⟩,
  ⟨343136, 343515, 31⟩,
  ⟨343515, 344449, 79⟩,
  ⟨344449, 344742, 18⟩,
  ⟨344742, 344743, 0⟩,
  ⟨344743, 344852, 10⟩,
  ⟨344852, 346466, 133⟩,
  ⟨346466, 346467, 0⟩,
  ⟨346467, 346577, 8⟩,
  ⟨346577, 347140, 41⟩,
  ⟨347140, 348199, 83⟩,
  ⟨348199, 348200, 0⟩,
  ⟨348200, 348311, 11⟩,
  ⟨348311, 349852, 122⟩,
  ⟨349852, 349941, 9⟩,
  ⟨349941, 349942, 0⟩,
  ⟨349942, 350053, 8⟩,
  ⟨350053, 350385, 20⟩,
  ⟨350385, 351691, 106⟩,
  ⟨351691, 351692, 0⟩,
  ⟨351692, 351803, 11⟩,
  ⟨351803, 352585, 65⟩,
  ⟨352585, 353450, 63⟩,
  ⟨353450, 353451, 0⟩,
  ⟨353451, 353563, 9⟩,
  ⟨353563, 355218, 142⟩,
  ⟨355218, 355219, 0⟩,
  ⟨355219, 355331, 5⟩,
  ⟨355331, 355339, 1⟩,
  ⟨355339, 356995, 119⟩,
  ⟨356995, 356996, 0⟩,
  ⟨356996, 357108, 8⟩,
  ⟨357108, 357393, 23⟩,
  ⟨357393, 358115, 57⟩,
  ⟨358115, 358780, 55⟩,
  ⟨358780, 358781, 0⟩,
  ⟨358781, 358894, 10⟩,
  ⟨358894, 360574, 121⟩,
  ⟨360574, 360575, 0⟩,
  ⟨360575, 360690, 6⟩,
  ⟨360690, 360912, 15⟩,
  ⟨360912, 362377, 121⟩,
  ⟨362377, 362378, 0⟩,
  ⟨362378, 362493, 10⟩,
  ⟨362493, 363731, 93⟩,
  ⟨363731, 364189, 35⟩,
  ⟨364189, 364190, 0⟩,
  ⟨364190, 364306, 9⟩,
  ⟨364306, 364540, 20⟩,
  ⟨364540, 366010, 114⟩,
  ⟨366010, 366011, 0⟩,
  ⟨366011, 366128, 9⟩,
  ⟨366128, 366572, 41⟩,
  ⟨366572, 367841, 104⟩,
  ⟨367841, 367842, 0⟩,
  ⟨367842, 367959, 9⟩,
  ⟨367959, 369435, 104⟩,
  ⟨369435, 369681, 12⟩,
  ⟨369681, 369682, 0⟩,
  ⟨369682, 369799, 7⟩,
  ⟨369799, 371530, 131⟩,
  ⟨371530, 371531, 0⟩,
  ⟨371531, 371649, 8⟩,
  ⟨371649, 371831, 8⟩,
  ⟨371831, 372321, 42⟩,
  ⟨372321, 373388, 88⟩,
  ⟨373388, 373389, 0⟩,
  ⟨373389, 373508, 8⟩,
  ⟨373508, 375229, 137⟩,
  ⟨375229, 375255, 4⟩]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem countBins15_verified : checkPrimeBins 149152 38476 countBins15 = true := by
  decide +kernel

private def countBins16 : List PrimeBin := [
  ⟨375255, 375256, 0⟩,
  ⟨375256, 375376, 10⟩,
  ⟨375376, 377132, 136⟩,
  ⟨377132, 377133, 0⟩,
  ⟨377133, 377254, 8⟩,
  ⟨377254, 378160, 67⟩,
  ⟨378160, 379018, 68⟩,
  ⟨379018, 379019, 0⟩,
  ⟨379019, 379141, 9⟩,
  ⟨379141, 379268, 8⟩,
  ⟨379268, 380914, 128⟩,
  ⟨380914, 380915, 0⟩,
  ⟨380915, 381038, 11⟩,
  ⟨381038, 381114, 6⟩,
  ⟨381114, 382819, 127⟩,
  ⟨382819, 382820, 0⟩,
  ⟨382820, 382944, 10⟩,
  ⟨382944, 384091, 92⟩,
  ⟨384091, 384734, 52⟩,
  ⟨384734, 384735, 0⟩,
  ⟨384735, 384859, 11⟩,
  ⟨384859, 386658, 144⟩,
  ⟨386658, 386659, 0⟩,
  ⟨386659, 386784, 9⟩,
  ⟨386784, 386853, 3⟩,
  ⟨386853, 387091, 17⟩,
  ⟨387091, 388592, 106⟩,
  ⟨388592, 388593, 0⟩,
  ⟨388593, 388718, 9⟩,
  ⟨388718, 390115, 115⟩,
  ⟨390115, 390535, 38⟩,
  ⟨390535, 390536, 0⟩,
  ⟨390536, 390662, 5⟩,
  ⟨390662, 392488, 152⟩,
  ⟨392488, 392489, 1⟩,
  ⟨392489, 392616, 9⟩,
  ⟨392616, 393162, 48⟩,
  ⟨393162, 394451, 100⟩,
  ⟨394451, 394452, 0⟩,
  ⟨394452, 394579, 11⟩,
  ⟨394579, 394590, 0⟩,
  ⟨394590, 396233, 124⟩,
  ⟨396233, 396424, 15⟩,
  ⟨396424, 396425, 0⟩,
  ⟨396425, 396553, 11⟩,
  ⟨396553, 398407, 143⟩,
  ⟨398407, 398408, 0⟩,
  ⟨398408, 398535, 10⟩,
  ⟨398535, 399328, 62⟩,
  ⟨399328, 400400, 85⟩,
  ⟨400400, 400401, 0⟩,
  ⟨400401, 400529, 8⟩,
  ⟨400529, 402403, 136⟩,
  ⟨402403, 402404, 0⟩,
  ⟨402404, 402447, 2⟩,
  ⟨402447, 402482, 0⟩,
  ⟨402482, 402532, 6⟩,
  ⟨402532, 404416, 142⟩,
  ⟨404416, 404417, 0⟩,
  ⟨404417, 404545, 15⟩,
  ⟨404545, 405591, 68⟩,
  ⟨405591, 406439, 65⟩,
  ⟨406439, 406440, 0⟩,
  ⟨406440, 406568, 11⟩,
  ⟨406568, 408472, 148⟩,
  ⟨408472, 408473, 0⟩,
  ⟨408473, 408601, 7⟩,
  ⟨408601, 408759, 14⟩,
  ⟨408759, 410515, 142⟩,
  ⟨410515, 410516, 0⟩,
  ⟨410516, 410532, 1⟩,
  ⟨410532, 410645, 7⟩,
  ⟨410645, 411952, 103⟩,
  ⟨411952, 412568, 48⟩,
  ⟨412568, 412569, 0⟩,
  ⟨412569, 412699, 12⟩,
  ⟨412699, 414631, 139⟩,
  ⟨414631, 414632, 0⟩,
  ⟨414632, 414764, 15⟩,
  ⟨414764, 415170, 36⟩,
  ⟨415170, 416705, 117⟩,
  ⟨416705, 416706, 0⟩,
  ⟨416706, 416838, 5⟩,
  ⟨416838, 418413, 128⟩,
  ⟨418413, 418742, 21⟩,
  ⟨418742, 418789, 5⟩,
  ⟨418789, 418790, 0⟩,
  ⟨418790, 418923, 15⟩,
  ⟨418923, 420883, 151⟩,
  ⟨420883, 420884, 0⟩,
  ⟨420884, 421019, 9⟩,
  ⟨421019, 421681, 49⟩,
  ⟨421681, 422988, 99⟩,
  ⟨422988, 422989, 0⟩,
  ⟨422989, 423124, 13⟩,
  ⟨423124, 424975, 150⟩,
  ⟨424975, 425103, 9⟩,
  ⟨425103, 425104, 0⟩,
  ⟨425104, 425240, 9⟩,
  ⟨425240, 427117, 139⟩,
  ⟨427117, 427229, 4⟩,
  ⟨427229, 427230, 0⟩,
  ⟨427230, 427366, 12⟩,
  ⟨427366, 428295, 74⟩,
  ⟨428295, 429366, 75⟩,
  ⟨429366, 429367, 1⟩,
  ⟨429367, 429504, 13⟩,
  ⟨429504, 431513, 164⟩,
  ⟨431513, 431514, 0⟩,
  ⟨431514, 431641, 9⟩,
  ⟨431641, 431652, 0⟩,
  ⟨431652, 433671, 170⟩,
  ⟨433671, 433672, 0⟩,
  ⟨433672, 433811, 11⟩,
  ⟨433811, 435013, 98⟩,
  ⟨435013, 435660, 56⟩,
  ⟨435660, 435840, 12⟩,
  ⟨435840, 435841, 0⟩,
  ⟨435841, 435980, 12⟩,
  ⟨435980, 438020, 147⟩,
  ⟨438020, 438021, 0⟩,
  ⟨438021, 438161, 7⟩,
  ⟨438161, 438411, 19⟩,
  ⟨438411, 440211, 137⟩,
  ⟨440211, 440212, 0⟩,
  ⟨440212, 440352, 12⟩,
  ⟨440352, 441836, 114⟩,
  ⟨441836, 442413, 46⟩,
  ⟨442413, 442414, 0⟩,
  ⟨442414, 442554, 11⟩,
  ⟨442554, 444373, 156⟩,
  ⟨444373, 444626, 22⟩,
  ⟨444626, 444627, 0⟩,
  ⟨444627, 444767, 9⟩,
  ⟨444767, 445287, 42⟩,
  ⟨445287, 446850, 104⟩,
  ⟨446850, 446851, 0⟩,
  ⟨446851, 446992, 11⟩,
  ⟨446992, 448765, 123⟩,
  ⟨448765, 449085, 25⟩,
  ⟨449085, 449086, 0⟩,
  ⟨449086, 449227, 14⟩,
  ⟨449227, 451331, 176⟩,
  ⟨451331, 451332, 0⟩,
  ⟨451332, 451473, 8⟩,
  ⟨451473, 452270, 64⟩,
  ⟨452270, 453260, 63⟩,
  ⟨453260, 453588, 20⟩,
  ⟨453588, 453589, 0⟩,
  ⟨453589, 453731, 14⟩,
  ⟨453731, 455803, 159⟩,
  ⟨455803, 455856, 4⟩,
  ⟨455856, 455857, 0⟩,
  ⟨455857, 456000, 12⟩,
  ⟨456000, 458136, 160⟩,
  ⟨458136, 458137, 0⟩,
  ⟨458137, 458280, 8⟩,
  ⟨458280, 459363, 85⟩,
  ⟨459363, 460427, 74⟩,
  ⟨460427, 460428, 0⟩,
  ⟨460428, 460572, 7⟩,
  ⟨460572, 462326, 125⟩,
  ⟨462326, 462730, 37⟩,
  ⟨462730, 462731, 0⟩,
  ⟨462731, 462875, 8⟩,
  ⟨462875, 462951, 7⟩,
  ⟨462951, 465044, 169⟩,
  ⟨465044, 465045, 0⟩,
  ⟨465045, 465190, 16⟩,
  ⟨465190, 466567, 95⟩,
  ⟨466567, 467370, 53⟩,
  ⟨467370, 467371, 1⟩,
  ⟨467371, 467517, 13⟩,
  ⟨467517, 469707, 177⟩,
  ⟨469707, 469708, 0⟩,
  ⟨469708, 469855, 13⟩,
  ⟨469855, 470212, 27⟩,
  ⟨470212, 471572, 112⟩,
  ⟨471572, 472056, 39⟩,
  ⟨472056, 472057, 1⟩]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem countBins16_verified : checkPrimeBins 187628 48401 countBins16 = true := by
  decide +kernel

private def countBins17 : List PrimeBin := [
  ⟨472057, 472204, 13⟩,
  ⟨472204, 473885, 121⟩,
  ⟨473885, 474417, 46⟩,
  ⟨474417, 474418, 0⟩,
  ⟨474418, 474566, 12⟩,
  ⟨474566, 476790, 182⟩,
  ⟨476790, 476791, 0⟩,
  ⟨476791, 476940, 11⟩,
  ⟨476940, 477587, 42⟩,
  ⟨477587, 479174, 124⟩,
  ⟨479174, 479175, 0⟩,
  ⟨479175, 479325, 14⟩,
  ⟨479325, 481004, 127⟩,
  ⟨481004, 481318, 28⟩,
  ⟨481318, 481570, 15⟩,
  ⟨481570, 481571, 1⟩,
  ⟨481571, 481722, 13⟩,
  ⟨481722, 483978, 175⟩,
  ⟨483978, 483979, 0⟩,
  ⟨483979, 484131, 12⟩,
  ⟨484131, 485078, 60⟩,
  ⟨485078, 486398, 91⟩,
  ⟨486398, 486399, 0⟩,
  ⟨486399, 486553, 11⟩,
  ⟨486553, 488830, 187⟩,
  ⟨488830, 488831, 0⟩,
  ⟨488831, 488867, 2⟩,
  ⟨488867, 488985, 8⟩,
  ⟨488985, 490624, 129⟩,
  ⟨490624, 491275, 46⟩,
  ⟨491275, 491276, 0⟩,
  ⟨491276, 491430, 15⟩,
  ⟨491430, 492686, 91⟩,
  ⟨492686, 493732, 80⟩,
  ⟨493732, 493733, 1⟩,
  ⟨493733, 493888, 11⟩,
  ⟨493888, 496201, 188⟩,
  ⟨496201, 496202, 0⟩,
  ⟨496202, 496358, 13⟩,
  ⟨496358, 496535, 13⟩,
  ⟨496535, 498683, 158⟩,
  ⟨498683, 498684, 0⟩,
  ⟨498684, 498840, 13⟩,
  ⟨498840, 500414, 127⟩,
  ⟨500414, 500436, 2⟩,
  ⟨500436, 501177, 59⟩,
  ⟨501177, 501178, 0⟩,
  ⟨501178, 501335, 14⟩,
  ⟨501335, 503683, 161⟩,
  ⟨503683, 503684, 0⟩,
  ⟨503684, 503842, 12⟩,
  ⟨503842, 504323, 39⟩,
  ⟨504323, 506202, 146⟩,
  ⟨506202, 506203, 0⟩,
  ⟨506203, 506362, 13⟩,
  ⟨506362, 508263, 142⟩,
  ⟨508263, 508734, 35⟩,
  ⟨508734, 508735, 0⟩,
  ⟨508735, 508894, 8⟩,
  ⟨508894, 510445, 123⟩,
  ⟨510445, 511278, 62⟩,
  ⟨511278, 511279, 1⟩,
  ⟨511279, 511440, 12⟩,
  ⟨511440, 512233, 55⟩,
  ⟨512233, 513835, 125⟩,
  ⟨513835, 513836, 0⟩,
  ⟨513836, 513997, 11⟩,
  ⟨513997, 516234, 166⟩,
  ⟨516234, 516405, 14⟩,
  ⟨516405, 516406, 0⟩,
  ⟨516406, 516568, 15⟩,
  ⟨516568, 518988, 195⟩,
  ⟨518988, 518989, 1⟩,
  ⟨518989, 519151, 13⟩,
  ⟨519151, 520267, 80⟩,
  ⟨520267, 520654, 34⟩,
  ⟨520654, 521583, 75⟩,
  ⟨521583, 521584, 0⟩,
  ⟨521584, 521747, 10⟩,
  ⟨521747, 524191, 184⟩,
  ⟨524191, 524192, 0⟩,
  ⟨524192, 524287, 11⟩,
  ⟨524287, 524288, 0⟩,
  ⟨524288, 524331, 1⟩,
  ⟨524331, 524356, 4⟩,
  ⟨524356, 526812, 194⟩,
  ⟨526812, 526813, 0⟩,
  ⟨526813, 526979, 14⟩,
  ⟨526979, 528427, 105⟩,
  ⟨528427, 529447, 76⟩,
  ⟨529447, 529448, 0⟩,
  ⟨529448, 529614, 10⟩,
  ⟨529614, 531067, 114⟩,
  ⟨531067, 532095, 72⟩,
  ⟨532095, 532096, 0⟩,
  ⟨532096, 532262, 12⟩,
  ⟨532262, 532555, 26⟩,
  ⟨532555, 534756, 165⟩,
  ⟨534756, 534757, 0⟩,
  ⟨534757, 534924, 11⟩,
  ⟨534924, 536715, 134⟩,
  ⟨536715, 537430, 62⟩,
  ⟨537430, 537431, 0⟩,
  ⟨537431, 537599, 7⟩,
  ⟨537599, 540118, 179⟩,
  ⟨540118, 540119, 1⟩,
  ⟨540119, 540287, 16⟩,
  ⟨540287, 540908, 50⟩,
  ⟨540908, 541688, 55⟩,
  ⟨541688, 542819, 87⟩,
  ⟨542819, 542820, 0⟩,
  ⟨542820, 542989, 14⟩,
  ⟨542989, 545133, 160⟩,
  ⟨545133, 545534, 25⟩,
  ⟨545534, 545535, 0⟩,
  ⟨545535, 545704, 12⟩,
  ⟨545704, 548262, 189⟩,
  ⟨548262, 548263, 1⟩,
  ⟨548263, 548433, 12⟩,
  ⟨548433, 549391, 77⟩,
  ⟨549391, 551004, 127⟩,
  ⟨551004, 551005, 0⟩,
  ⟨551005, 551175, 12⟩,
  ⟨551175, 552522, 99⟩,
  ⟨552522, 553683, 90⟩,
  ⟨553683, 553760, 8⟩,
  ⟨553760, 553761, 0⟩,
  ⟨553761, 553932, 11⟩,
  ⟨553932, 556529, 184⟩,
  ⟨556529, 556530, 0⟩,
  ⟨556530, 556702, 17⟩,
  ⟨556702, 558008, 99⟩,
  ⟨558008, 559312, 95⟩,
  ⟨559312, 559313, 1⟩,
  ⟨559313, 559486, 11⟩,
  ⟨559486, 562109, 196⟩,
  ⟨562109, 562110, 0⟩,
  ⟨562110, 562284, 11⟩,
  ⟨562284, 562367, 11⟩,
  ⟨562367, 563572, 96⟩,
  ⟨563572, 564920, 95⟩,
  ⟨564920, 564921, 0⟩,
  ⟨564921, 565095, 13⟩,
  ⟨565095, 566760, 130⟩,
  ⟨566760, 567745, 64⟩,
  ⟨567745, 567746, 0⟩,
  ⟨567746, 567921, 15⟩,
  ⟨567921, 570584, 210⟩,
  ⟨570584, 570585, 0⟩,
  ⟨570585, 570761, 16⟩,
  ⟨570761, 571187, 31⟩,
  ⟨571187, 573437, 171⟩,
  ⟨573437, 573438, 0⟩,
  ⟨573438, 573615, 15⟩,
  ⟨573615, 574844, 91⟩,
  ⟨574844, 575649, 58⟩,
  ⟨575649, 576305, 53⟩,
  ⟨576305, 576306, 0⟩,
  ⟨576306, 576484, 13⟩,
  ⟨576484, 579187, 204⟩,
  ⟨579187, 579188, 0⟩,
  ⟨579188, 579367, 13⟩,
  ⟨579367, 580146, 60⟩,
  ⟨580146, 582083, 152⟩,
  ⟨582083, 582084, 0⟩,
  ⟨582084, 582264, 15⟩,
  ⟨582264, 584678, 174⟩,
  ⟨584678, 584994, 26⟩,
  ⟨584994, 584995, 0⟩,
  ⟨584995, 585176, 18⟩,
  ⟨585176, 586341, 87⟩,
  ⟨586341, 587919, 134⟩,
  ⟨587919, 587920, 0⟩,
  ⟨587920, 588102, 18⟩,
  ⟨588102, 589245, 83⟩,
  ⟨589245, 590859, 111⟩,
  ⟨590859, 590860, 0⟩,
  ⟨590860, 591043, 10⟩,
  ⟨591043, 593814, 211⟩,
  ⟨593814, 593815, 0⟩]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem countBins17_verified : checkPrimeBins 236029 60879 countBins17 = true := by
  decide +kernel

private def countBins18 : List PrimeBin := [
  ⟨593815, 593848, 1⟩,
  ⟨593848, 593999, 11⟩,
  ⟨593999, 596784, 214⟩,
  ⟨596784, 596785, 0⟩,
  ⟨596785, 596969, 17⟩,
  ⟨596969, 598068, 80⟩,
  ⟨598068, 598487, 30⟩,
  ⟨598487, 599768, 94⟩,
  ⟨599768, 599769, 0⟩,
  ⟨599769, 599954, 13⟩,
  ⟨599954, 602767, 218⟩,
  ⟨602767, 602768, 0⟩,
  ⟨602768, 602954, 14⟩,
  ⟨602954, 603162, 15⟩,
  ⟨603162, 605781, 194⟩,
  ⟨605781, 605782, 0⟩,
  ⟨605782, 605969, 15⟩,
  ⟨605969, 607874, 141⟩,
  ⟨607874, 608810, 72⟩,
  ⟨608810, 608811, 0⟩,
  ⟨608811, 608999, 18⟩,
  ⟨608999, 610029, 80⟩,
  ⟨610029, 611855, 130⟩,
  ⟨611855, 611856, 0⟩,
  ⟨611856, 612044, 19⟩,
  ⟨612044, 612623, 42⟩,
  ⟨612623, 614915, 174⟩,
  ⟨614915, 614916, 0⟩,
  ⟨614916, 615105, 12⟩,
  ⟨615105, 617409, 188⟩,
  ⟨617409, 617990, 46⟩,
  ⟨617990, 617991, 0⟩,
  ⟨617991, 618180, 10⟩,
  ⟨618180, 621080, 214⟩,
  ⟨621080, 621081, 0⟩,
  ⟨621081, 621271, 12⟩,
  ⟨621271, 622230, 70⟩,
  ⟨622230, 622232, 0⟩,
  ⟨622232, 624186, 143⟩,
  ⟨624186, 624187, 0⟩,
  ⟨624187, 624378, 17⟩,
  ⟨624378, 627093, 195⟩,
  ⟨627093, 627307, 16⟩,
  ⟨627307, 627308, 0⟩,
  ⟨627308, 627501, 12⟩,
  ⟨627501, 630444, 206⟩,
  ⟨630444, 630445, 0⟩,
  ⟨630445, 630639, 16⟩,
  ⟨630639, 631992, 105⟩,
  ⟨631992, 633597, 119⟩,
  ⟨633597, 633598, 0⟩,
  ⟨633598, 633793, 14⟩,
  ⟨633793, 634674, 69⟩,
  ⟨634674, 636765, 162⟩,
  ⟨636765, 636766, 0⟩,
  ⟨636766, 636929, 11⟩,
  ⟨636929, 636962, 3⟩,
  ⟨636962, 639949, 205⟩,
  ⟨639949, 639950, 0⟩,
  ⟨639950, 640148, 17⟩,
  ⟨640148, 641905, 128⟩,
  ⟨641905, 643149, 87⟩,
  ⟨643149, 643150, 0⟩,
  ⟨643150, 643350, 10⟩,
  ⟨643350, 646365, 236⟩,
  ⟨646365, 646366, 0⟩,
  ⟨646366, 646567, 13⟩,
  ⟨646567, 646919, 26⟩,
  ⟨646919, 647368, 36⟩,
  ⟨647368, 649597, 170⟩,
  ⟨649597, 649598, 0⟩,
  ⟨649598, 649800, 21⟩,
  ⟨649800, 651973, 150⟩,
  ⟨651973, 652845, 70⟩,
  ⟨652845, 652846, 0⟩,
  ⟨652846, 653050, 17⟩,
  ⟨653050, 656110, 223⟩,
  ⟨656110, 656111, 0⟩,
  ⟨656111, 656315, 16⟩,
  ⟨656315, 657066, 56⟩,
  ⟨657066, 659391, 169⟩,
  ⟨659391, 659392, 0⟩,
  ⟨659392, 659597, 16⟩,
  ⟨659597, 660315, 59⟩,
  ⟨660315, 662199, 139⟩,
  ⟨662199, 662688, 37⟩,
  ⟨662688, 662689, 1⟩,
  ⟨662689, 662895, 13⟩,
  ⟨662895, 666002, 241⟩,
  ⟨666002, 666003, 0⟩,
  ⟨666003, 666210, 19⟩,
  ⟨666210, 667372, 79⟩,
  ⟨667372, 669333, 138⟩,
  ⟨669333, 669334, 0⟩,
  ⟨669334, 669542, 15⟩,
  ⟨669542, 672585, 230⟩,
  ⟨672585, 672680, 7⟩,
  ⟨672680, 672681, 0⟩,
  ⟨672681, 672890, 17⟩,
  ⟨672890, 673521, 54⟩,
  ⟨673521, 676044, 185⟩,
  ⟨676044, 676045, 0⟩,
  ⟨676045, 676255, 15⟩,
  ⟨676255, 677839, 110⟩,
  ⟨677839, 679425, 123⟩,
  ⟨679425, 679426, 0⟩,
  ⟨679426, 679636, 14⟩,
  ⟨679636, 682823, 249⟩,
  ⟨682823, 682824, 0⟩,
  ⟨682824, 683035, 7⟩,
  ⟨683035, 683134, 7⟩,
  ⟨683134, 686238, 237⟩,
  ⟨686238, 686239, 0⟩,
  ⟨686239, 686450, 14⟩,
  ⟨686450, 686992, 37⟩,
  ⟨686992, 688470, 119⟩,
  ⟨688470, 689670, 87⟩,
  ⟨689670, 689671, 0⟩,
  ⟨689671, 689883, 18⟩,
  ⟨689883, 693119, 236⟩,
  ⟨693119, 693120, 0⟩,
  ⟨693120, 693333, 12⟩,
  ⟨693333, 693848, 44⟩,
  ⟨693848, 696585, 203⟩,
  ⟨696585, 696586, 0⟩,
  ⟨696586, 696800, 16⟩,
  ⟨696800, 699268, 179⟩,
  ⟨699268, 700068, 54⟩,
  ⟨700068, 700069, 0⟩,
  ⟨700069, 700285, 18⟩,
  ⟨700285, 700732, 33⟩,
  ⟨700732, 703569, 214⟩,
  ⟨703569, 703570, 0⟩,
  ⟨703570, 703786, 14⟩,
  ⟨703786, 704731, 77⟩,
  ⟨704731, 707087, 180⟩,
  ⟨707087, 707088, 0⟩,
  ⟨707088, 707306, 16⟩,
  ⟨707306, 710236, 219⟩,
  ⟨710236, 710623, 36⟩,
  ⟨710623, 710624, 0⟩,
  ⟨710624, 710843, 12⟩,
  ⟨710843, 714177, 250⟩,
  ⟨714177, 714178, 0⟩,
  ⟨714178, 714398, 10⟩,
  ⟨714398, 714746, 22⟩,
  ⟨714746, 715784, 82⟩,
  ⟨715784, 717748, 143⟩,
  ⟨717748, 717749, 0⟩,
  ⟨717749, 717971, 13⟩,
  ⟨717971, 721337, 256⟩,
  ⟨721337, 721338, 0⟩,
  ⟨721338, 721376, 2⟩,
  ⟨721376, 721561, 11⟩,
  ⟨721561, 724944, 258⟩,
  ⟨724944, 724945, 0⟩,
  ⟨724945, 725170, 18⟩,
  ⟨725170, 727011, 134⟩,
  ⟨727011, 728569, 109⟩,
  ⟨728569, 728570, 0⟩,
  ⟨728570, 728796, 17⟩,
  ⟨728796, 729041, 27⟩,
  ⟨729041, 732212, 233⟩,
  ⟨732212, 732213, 0⟩,
  ⟨732213, 732440, 15⟩,
  ⟨732440, 732690, 16⟩,
  ⟨732690, 735874, 241⟩,
  ⟨735874, 735875, 0⟩,
  ⟨735875, 736103, 21⟩,
  ⟨736103, 738414, 166⟩,
  ⟨738414, 739554, 91⟩,
  ⟨739554, 739555, 0⟩,
  ⟨739555, 739784, 15⟩,
  ⟨739784, 743252, 250⟩,
  ⟨743252, 743253, 0⟩,
  ⟨743253, 743483, 13⟩,
  ⟨743483, 743622, 7⟩,
  ⟨743622, 744182, 35⟩,
  ⟨744182, 746969, 196⟩,
  ⟨746969, 746970, 0⟩]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem countBins18_verified : checkPrimeBins 296908 76577 countBins18 = true := by
  decide +kernel

private def countBins19 : List PrimeBin := [
  ⟨746970, 747201, 12⟩,
  ⟨747201, 749995, 209⟩,
  ⟨749995, 750704, 46⟩,
  ⟨750704, 750705, 0⟩,
  ⟨750705, 750938, 18⟩,
  ⟨750938, 754458, 276⟩,
  ⟨754458, 754459, 0⟩,
  ⟨754459, 754694, 13⟩,
  ⟨754694, 755854, 88⟩,
  ⟨755854, 758231, 161⟩,
  ⟨758231, 758232, 0⟩,
  ⟨758232, 758468, 19⟩,
  ⟨758468, 758495, 1⟩,
  ⟨758495, 761759, 258⟩,
  ⟨761759, 762023, 20⟩,
  ⟨762023, 762024, 0⟩,
  ⟨762024, 762261, 15⟩,
  ⟨762261, 765834, 267⟩,
  ⟨765834, 765835, 0⟩,
  ⟨765835, 766073, 20⟩,
  ⟨766073, 767710, 123⟩,
  ⟨767710, 769664, 147⟩,
  ⟨769664, 769665, 0⟩,
  ⟨769665, 769904, 14⟩,
  ⟨769904, 773513, 268⟩,
  ⟨773513, 773514, 0⟩,
  ⟨773514, 773665, 12⟩,
  ⟨773665, 773707, 3⟩,
  ⟨773707, 773754, 3⟩,
  ⟨773754, 777381, 261⟩,
  ⟨777381, 777382, 0⟩,
  ⟨777382, 777623, 19⟩,
  ⟨777623, 779751, 160⟩,
  ⟨779751, 781268, 109⟩,
  ⟨781268, 781269, 0⟩,
  ⟨781269, 781512, 23⟩,
  ⟨781512, 785175, 270⟩,
  ⟨785175, 785176, 0⟩,
  ⟨785176, 785420, 22⟩,
  ⟨785420, 785842, 32⟩,
  ⟨785842, 789101, 241⟩,
  ⟨789101, 789102, 0⟩,
  ⟨789102, 789138, 4⟩,
  ⟨789138, 789347, 10⟩,
  ⟨789347, 791981, 193⟩,
  ⟨791981, 793047, 84⟩,
  ⟨793047, 793048, 0⟩,
  ⟨793048, 793294, 14⟩,
  ⟨793294, 797013, 287⟩,
  ⟨797013, 797014, 0⟩,
  ⟨797014, 797261, 16⟩,
  ⟨797261, 798168, 68⟩,
  ⟨798168, 800999, 213⟩,
  ⟨800999, 801000, 0⟩,
  ⟨801000, 801248, 17⟩,
  ⟨801248, 804403, 219⟩,
  ⟨804403, 804921, 41⟩,
  ⟨804921, 805005, 6⟩,
  ⟨805005, 805006, 0⟩,
  ⟨805006, 805255, 23⟩,
  ⟨805255, 809031, 264⟩,
  ⟨809031, 809032, 0⟩,
  ⟨809032, 809281, 21⟩,
  ⟨809281, 810687, 113⟩,
  ⟨810687, 813077, 168⟩,
  ⟨813077, 813078, 0⟩,
  ⟨813078, 813329, 23⟩,
  ⟨813329, 817020, 266⟩,
  ⟨817020, 817143, 11⟩,
  ⟨817143, 817144, 0⟩,
  ⟨817144, 817395, 19⟩,
  ⟨817395, 821019, 265⟩,
  ⟨821019, 821229, 19⟩,
  ⟨821229, 821230, 0⟩,
  ⟨821230, 821483, 17⟩,
  ⟨821483, 823402, 147⟩,
  ⟨823402, 825336, 149⟩,
  ⟨825336, 825337, 1⟩,
  ⟨825337, 825591, 21⟩,
  ⟨825591, 829463, 276⟩,
  ⟨829463, 829464, 0⟩,
  ⟨829464, 829720, 17⟩,
  ⟨829720, 829834, 11⟩,
  ⟨829834, 833611, 288⟩,
  ⟨833611, 833612, 0⟩,
  ⟨833612, 833869, 18⟩,
  ⟨833869, 836317, 173⟩,
  ⟨836317, 837439, 77⟩,
  ⟨837439, 837780, 23⟩,
  ⟨837780, 837781, 0⟩,
  ⟨837781, 838039, 16⟩,
  ⟨838039, 841969, 282⟩,
  ⟨841969, 841970, 0⟩,
  ⟨841970, 842230, 23⟩,
  ⟨842230, 842850, 49⟩,
  ⟨842850, 846179, 238⟩,
  ⟨846179, 846180, 0⟩,
  ⟨846180, 846441, 22⟩,
  ⟨846441, 849434, 220⟩,
  ⟨849434, 850410, 75⟩,
  ⟨850410, 850411, 0⟩,
  ⟨850411, 850674, 15⟩,
  ⟨850674, 854188, 252⟩,
  ⟨854188, 854663, 33⟩,
  ⟨854663, 854664, 0⟩,
  ⟨854664, 854927, 15⟩,
  ⟨854927, 856070, 83⟩,
  ⟨856070, 858937, 214⟩,
  ⟨858937, 858938, 0⟩,
  ⟨858938, 859202, 18⟩,
  ⟨859202, 862758, 273⟩,
  ⟨862758, 863232, 32⟩,
  ⟨863232, 863233, 0⟩,
  ⟨863233, 863499, 12⟩,
  ⟨863499, 867549, 308⟩,
  ⟨867549, 867550, 0⟩,
  ⟨867550, 867817, 23⟩,
  ⟨867817, 869498, 128⟩,
  ⟨869498, 871272, 130⟩,
  ⟨871272, 871887, 34⟩,
  ⟨871887, 871888, 0⟩,
  ⟨871888, 872157, 22⟩,
  ⟨872157, 876247, 305⟩,
  ⟨876247, 876248, 0⟩,
  ⟨876248, 876290, 3⟩,
  ⟨876290, 876518, 15⟩,
  ⟨876518, 880629, 303⟩,
  ⟨880629, 880630, 0⟩,
  ⟨880630, 880901, 22⟩,
  ⟨880901, 883136, 160⟩,
  ⟨883136, 885033, 133⟩,
  ⟨885033, 885034, 0⟩,
  ⟨885034, 885306, 22⟩,
  ⟨885306, 888697, 254⟩,
  ⟨888697, 889459, 58⟩,
  ⟨889459, 889460, 0⟩,
  ⟨889460, 889733, 16⟩,
  ⟨889733, 890035, 21⟩,
  ⟨890035, 893907, 280⟩,
  ⟨893907, 893908, 0⟩,
  ⟨893908, 894182, 20⟩,
  ⟨894182, 896988, 204⟩,
  ⟨896988, 898377, 108⟩,
  ⟨898377, 898378, 0⟩,
  ⟨898378, 898653, 19⟩,
  ⟨898653, 902869, 293⟩,
  ⟨902869, 902870, 0⟩,
  ⟨902870, 903147, 17⟩,
  ⟨903147, 903995, 55⟩,
  ⟨903995, 906471, 188⟩,
  ⟨906471, 907384, 73⟩,
  ⟨907384, 907385, 0⟩,
  ⟨907385, 907663, 23⟩,
  ⟨907663, 911057, 255⟩,
  ⟨911057, 911921, 71⟩,
  ⟨911921, 911922, 0⟩,
  ⟨911922, 912201, 18⟩,
  ⟨912201, 916481, 295⟩,
  ⟨916481, 916482, 0⟩,
  ⟨916482, 916763, 15⟩,
  ⟨916763, 918174, 111⟩,
  ⟨918174, 921064, 208⟩,
  ⟨921064, 921065, 0⟩,
  ⟨921065, 921347, 21⟩,
  ⟨921347, 924601, 243⟩,
  ⟨924601, 925347, 63⟩,
  ⟨925347, 925670, 27⟩,
  ⟨925670, 925671, 0⟩,
  ⟨925671, 925954, 18⟩,
  ⟨925954, 930299, 315⟩,
  ⟨930299, 930300, 0⟩,
  ⟨930300, 930585, 18⟩,
  ⟨930585, 932576, 140⟩,
  ⟨932576, 934951, 178⟩,
  ⟨934951, 934952, 0⟩,
  ⟨934952, 935238, 20⟩,
  ⟨935238, 939626, 307⟩,
  ⟨939626, 939627, 0⟩,
  ⟨939627, 939861, 17⟩,
  ⟨939861, 939915, 3⟩]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem countBins19_verified : checkPrimeBins 373485 96473 countBins19 = true := by
  decide +kernel

private def countBins20 : List PrimeBin := [
  ⟨939915, 943093, 241⟩,
  ⟨943093, 944325, 87⟩,
  ⟨944325, 944326, 0⟩,
  ⟨944326, 944614, 25⟩,
  ⟨944614, 947203, 175⟩,
  ⟨947203, 949047, 129⟩,
  ⟨949047, 949048, 0⟩,
  ⟨949048, 949337, 16⟩,
  ⟨949337, 953793, 329⟩,
  ⟨953793, 953794, 0⟩,
  ⟨953794, 954085, 18⟩,
  ⟨954085, 954603, 38⟩,
  ⟨954603, 958562, 279⟩,
  ⟨958562, 958563, 0⟩,
  ⟨958563, 958856, 19⟩,
  ⟨958856, 961955, 232⟩,
  ⟨961955, 962060, 10⟩,
  ⟨962060, 963355, 94⟩,
  ⟨963355, 963356, 0⟩,
  ⟨963356, 963650, 16⟩,
  ⟨963650, 968172, 328⟩,
  ⟨968172, 968173, 1⟩,
  ⟨968173, 968469, 24⟩,
  ⟨968469, 969576, 77⟩,
  ⟨969576, 973013, 261⟩,
  ⟨973013, 973014, 0⟩,
  ⟨973014, 973312, 20⟩,
  ⟨973312, 977150, 271⟩,
  ⟨977150, 977879, 46⟩,
  ⟨977879, 977880, 0⟩,
  ⟨977880, 978179, 25⟩,
  ⟨978179, 981194, 208⟩,
  ⟨981194, 982769, 111⟩,
  ⟨982769, 982770, 0⟩,
  ⟨982770, 983070, 20⟩,
  ⟨983070, 984783, 125⟩,
  ⟨984783, 987683, 209⟩,
  ⟨987683, 987684, 0⟩,
  ⟨987684, 987986, 17⟩,
  ⟨987986, 992476, 327⟩,
  ⟨992476, 992622, 8⟩,
  ⟨992622, 992623, 1⟩,
  ⟨992623, 992926, 20⟩,
  ⟨992926, 997586, 339⟩,
  ⟨997586, 997587, 0⟩,
  ⟨997587, 997891, 25⟩,
  ⟨997891, 1000229, 164⟩,
  ⟨1000229, 1000818, 43⟩,
  ⟨1000818, 1002574, 137⟩,
  ⟨1002574, 1002575, 0⟩,
  ⟨1002575, 1002882, 26⟩,
  ⟨1002882, 1007587, 338⟩,
  ⟨1007587, 1007588, 0⟩,
  ⟨1007588, 1007896, 30⟩,
  ⟨1007896, 1008043, 14⟩,
  ⟨1008043, 1012625, 338⟩,
  ⟨1012625, 1012626, 0⟩,
  ⟨1012626, 1012936, 24⟩,
  ⟨1012936, 1015918, 212⟩,
  ⟨1015918, 1017689, 128⟩,
  ⟨1017689, 1017690, 0⟩,
  ⟨1017690, 1018002, 20⟩,
  ⟨1018002, 1020834, 205⟩,
  ⟨1020834, 1022778, 149⟩,
  ⟨1022778, 1022779, 0⟩,
  ⟨1022779, 1023092, 22⟩,
  ⟨1023092, 1023854, 54⟩,
  ⟨1023854, 1027892, 294⟩,
  ⟨1027892, 1027893, 0⟩,
  ⟨1027893, 1028208, 25⟩,
  ⟨1028208, 1031852, 255⟩,
  ⟨1031852, 1033032, 80⟩,
  ⟨1033032, 1033033, 1⟩,
  ⟨1033033, 1033350, 24⟩,
  ⟨1033350, 1038198, 348⟩,
  ⟨1038198, 1038199, 1⟩,
  ⟨1038199, 1038517, 23⟩,
  ⟨1038517, 1039913, 90⟩,
  ⟨1039913, 1041251, 102⟩,
  ⟨1041251, 1043389, 152⟩,
  ⟨1043389, 1043390, 0⟩,
  ⟨1043390, 1043710, 22⟩,
  ⟨1043710, 1048037, 320⟩,
  ⟨1048037, 1048575, 32⟩,
  ⟨1048575, 1048576, 0⟩,
  ⟨1048576, 1048606, 3⟩,
  ⟨1048606, 1048607, 0⟩,
  ⟨1048607, 1048929, 25⟩,
  ⟨1048929, 1053850, 343⟩,
  ⟨1053850, 1053851, 0⟩,
  ⟨1053851, 1054174, 19⟩,
  ⟨1054174, 1056224, 149⟩,
  ⟨1056224, 1059120, 208⟩,
  ⟨1059120, 1059121, 0⟩,
  ⟨1059121, 1059446, 25⟩,
  ⟨1059446, 1062076, 181⟩,
  ⟨1062076, 1064416, 169⟩,
  ⟨1064416, 1064417, 0⟩,
  ⟨1064417, 1064475, 4⟩,
  ⟨1064475, 1064744, 18⟩,
  ⟨1064744, 1069739, 360⟩,
  ⟨1069739, 1069740, 0⟩,
  ⟨1069740, 1070068, 25⟩,
  ⟨1070068, 1072791, 184⟩,
  ⟨1072791, 1075088, 174⟩,
  ⟨1075088, 1075089, 0⟩,
  ⟨1075089, 1075419, 27⟩,
  ⟨1075419, 1080464, 371⟩,
  ⟨1080464, 1080465, 0⟩,
  ⟨1080465, 1080796, 23⟩,
  ⟨1080796, 1081172, 33⟩,
  ⟨1081172, 1083317, 150⟩,
  ⟨1083317, 1085867, 177⟩,
  ⟨1085867, 1085868, 0⟩,
  ⟨1085868, 1086201, 24⟩,
  ⟨1086201, 1089618, 239⟩,
  ⟨1089618, 1091297, 124⟩,
  ⟨1091297, 1091298, 0⟩,
  ⟨1091298, 1091633, 27⟩,
  ⟨1091633, 1096754, 379⟩,
  ⟨1096754, 1096755, 0⟩,
  ⟨1096755, 1097092, 26⟩,
  ⟨1097092, 1098130, 73⟩,
  ⟨1098130, 1102238, 290⟩,
  ⟨1102238, 1102239, 0⟩,
  ⟨1102239, 1102578, 28⟩,
  ⟨1102578, 1104984, 178⟩,
  ⟨1104984, 1106709, 127⟩,
  ⟨1106709, 1107750, 70⟩,
  ⟨1107750, 1107751, 1⟩,
  ⟨1107751, 1108092, 28⟩,
  ⟨1108092, 1113289, 395⟩,
  ⟨1113289, 1113290, 0⟩,
  ⟨1113290, 1113632, 21⟩,
  ⟨1113632, 1115355, 122⟩,
  ⟨1115355, 1118856, 249⟩,
  ⟨1118856, 1118857, 1⟩,
  ⟨1118857, 1119201, 23⟩,
  ⟨1119201, 1124068, 337⟩,
  ⟨1124068, 1124451, 30⟩,
  ⟨1124451, 1124452, 0⟩,
  ⟨1124452, 1124798, 21⟩,
  ⟨1124798, 1127083, 159⟩,
  ⟨1127083, 1130074, 225⟩,
  ⟨1130074, 1130075, 0⟩,
  ⟨1130075, 1130422, 23⟩,
  ⟨1130422, 1132849, 177⟩,
  ⟨1132849, 1135725, 212⟩,
  ⟨1135725, 1135726, 0⟩,
  ⟨1135726, 1136074, 25⟩,
  ⟨1136074, 1141404, 379⟩,
  ⟨1141404, 1141405, 0⟩,
  ⟨1141405, 1141699, 18⟩,
  ⟨1141699, 1141755, 2⟩,
  ⟨1141755, 1147112, 373⟩,
  ⟨1147112, 1147113, 0⟩,
  ⟨1147113, 1147465, 33⟩,
  ⟨1147465, 1149625, 144⟩,
  ⟨1149625, 1150618, 69⟩,
  ⟨1150618, 1152848, 164⟩,
  ⟨1152848, 1152849, 0⟩,
  ⟨1152849, 1153202, 28⟩,
  ⟨1153202, 1158613, 398⟩,
  ⟨1158613, 1158614, 0⟩,
  ⟨1158614, 1158969, 25⟩,
  ⟨1158969, 1159607, 46⟩,
  ⟨1159607, 1164407, 358⟩,
  ⟨1164407, 1164408, 0⟩,
  ⟨1164408, 1164765, 29⟩,
  ⟨1164765, 1168666, 277⟩,
  ⟨1168666, 1170230, 115⟩,
  ⟨1170230, 1170231, 0⟩,
  ⟨1170231, 1170589, 25⟩,
  ⟨1170589, 1172618, 143⟩,
  ⟨1172618, 1176082, 245⟩,
  ⟨1176082, 1176083, 1⟩,
  ⟨1176083, 1176443, 25⟩,
  ⟨1176443, 1177796, 99⟩,
  ⟨1177796, 1181963, 316⟩,
  ⟨1181963, 1181964, 0⟩]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem countBins20_verified : checkPrimeBins 469958 121024 countBins20 = true := by
  decide +kernel

private def countBins21 : List PrimeBin := [
  ⟨1181964, 1182326, 20⟩,
  ⟨1182326, 1186997, 340⟩,
  ⟨1186997, 1187873, 70⟩,
  ⟨1187873, 1187874, 0⟩,
  ⟨1187874, 1188238, 29⟩,
  ⟨1188238, 1193813, 402⟩,
  ⟨1193813, 1193814, 0⟩,
  ⟨1193814, 1194180, 26⟩,
  ⟨1194180, 1196070, 130⟩,
  ⟨1196070, 1196270, 14⟩,
  ⟨1196270, 1199783, 250⟩,
  ⟨1199783, 1199784, 0⟩,
  ⟨1199784, 1200150, 24⟩,
  ⟨1200150, 1205615, 370⟩,
  ⟨1205615, 1205782, 18⟩,
  ⟨1205782, 1205783, 0⟩,
  ⟨1205783, 1206151, 21⟩,
  ⟨1206151, 1211811, 400⟩,
  ⟨1211811, 1211812, 0⟩,
  ⟨1211812, 1212182, 23⟩,
  ⟨1212182, 1215033, 218⟩,
  ⟨1215033, 1217871, 205⟩,
  ⟨1217871, 1217872, 0⟩,
  ⟨1217872, 1218243, 25⟩,
  ⟨1218243, 1219991, 134⟩,
  ⟨1219991, 1223961, 263⟩,
  ⟨1223961, 1223962, 0⟩,
  ⟨1223962, 1224335, 31⟩,
  ⟨1224335, 1224525, 10⟩,
  ⟨1224525, 1230081, 394⟩,
  ⟨1230081, 1230082, 0⟩,
  ⟨1230082, 1230457, 27⟩,
  ⟨1230457, 1234091, 248⟩,
  ⟨1234091, 1236232, 139⟩,
  ⟨1236232, 1236233, 1⟩,
  ⟨1236233, 1236610, 21⟩,
  ⟨1236610, 1242414, 424⟩,
  ⟨1242414, 1242415, 0⟩,
  ⟨1242415, 1242794, 19⟩,
  ⟨1242794, 1243732, 66⟩,
  ⟨1243732, 1244391, 53⟩,
  ⟨1244391, 1248627, 312⟩,
  ⟨1248627, 1248628, 0⟩,
  ⟨1248628, 1249008, 26⟩,
  ⟨1249008, 1253448, 305⟩,
  ⟨1253448, 1254871, 109⟩,
  ⟨1254871, 1254872, 0⟩,
  ⟨1254872, 1255254, 32⟩,
  ⟨1255254, 1261146, 425⟩,
  ⟨1261146, 1261147, 0⟩,
  ⟨1261147, 1261530, 25⟩,
  ⟨1261530, 1263240, 124⟩,
  ⟨1263240, 1267452, 309⟩,
  ⟨1267452, 1267453, 0⟩,
  ⟨1267453, 1267839, 27⟩,
  ⟨1267839, 1269279, 107⟩,
  ⟨1269279, 1273109, 277⟩,
  ⟨1273109, 1273790, 53⟩,
  ⟨1273790, 1273791, 0⟩,
  ⟨1273791, 1274178, 24⟩,
  ⟨1274178, 1280159, 410⟩,
  ⟨1280159, 1280160, 0⟩,
  ⟨1280160, 1280550, 24⟩,
  ⟨1280550, 1283055, 187⟩,
  ⟨1283055, 1286560, 244⟩,
  ⟨1286560, 1286561, 1⟩,
  ⟨1286561, 1286953, 30⟩,
  ⟨1286953, 1292993, 429⟩,
  ⟨1292993, 1292994, 0⟩,
  ⟨1292994, 1293078, 5⟩,
  ⟨1293078, 1293388, 23⟩,
  ⟨1293388, 1294665, 88⟩,
  ⟨1294665, 1299458, 336⟩,
  ⟨1299458, 1299459, 0⟩,
  ⟨1299459, 1299855, 25⟩,
  ⟨1299855, 1303180, 239⟩,
  ⟨1303180, 1305956, 191⟩,
  ⟨1305956, 1305957, 0⟩,
  ⟨1305957, 1306355, 32⟩,
  ⟨1306355, 1312486, 436⟩,
  ⟨1312486, 1312487, 0⟩,
  ⟨1312487, 1312888, 31⟩,
  ⟨1312888, 1313361, 29⟩,
  ⟨1313361, 1319049, 404⟩,
  ⟨1319049, 1319050, 0⟩,
  ⟨1319050, 1319453, 28⟩,
  ⟨1319453, 1320558, 70⟩,
  ⟨1320558, 1323621, 239⟩,
  ⟨1323621, 1325645, 135⟩,
  ⟨1325645, 1325646, 0⟩,
  ⟨1325646, 1326051, 27⟩,
  ⟨1326051, 1332274, 429⟩,
  ⟨1332274, 1332275, 0⟩,
  ⟨1332275, 1332682, 33⟩,
  ⟨1332682, 1333961, 92⟩,
  ⟨1333961, 1338936, 350⟩,
  ⟨1338936, 1338937, 0⟩,
  ⟨1338937, 1339346, 29⟩,
  ⟨1339346, 1344382, 364⟩,
  ⟨1344382, 1345631, 86⟩,
  ⟨1345631, 1345632, 0⟩,
  ⟨1345632, 1346043, 30⟩,
  ⟨1346043, 1346969, 59⟩,
  ⟨1346969, 1352360, 376⟩,
  ⟨1352360, 1352361, 0⟩,
  ⟨1352361, 1352774, 23⟩,
  ⟨1352774, 1354884, 149⟩,
  ⟨1354884, 1359122, 306⟩,
  ⟨1359122, 1359123, 0⟩,
  ⟨1359123, 1359538, 28⟩,
  ⟨1359538, 1365469, 426⟩,
  ⟨1365469, 1365918, 25⟩,
  ⟨1365918, 1365919, 1⟩,
  ⟨1365919, 1366335, 24⟩,
  ⟨1366335, 1372748, 455⟩,
  ⟨1372748, 1372749, 0⟩,
  ⟨1372749, 1373168, 32⟩,
  ⟨1373168, 1373909, 51⟩,
  ⟨1373909, 1376136, 156⟩,
  ⟨1376136, 1379612, 263⟩,
  ⟨1379612, 1379613, 0⟩,
  ⟨1379613, 1380034, 34⟩,
  ⟨1380034, 1386511, 452⟩,
  ⟨1386511, 1386512, 0⟩,
  ⟨1386512, 1386887, 28⟩,
  ⟨1386887, 1386935, 2⟩,
  ⟨1386935, 1393444, 446⟩,
  ⟨1393444, 1393445, 0⟩,
  ⟨1393445, 1393870, 30⟩,
  ⟨1393870, 1397722, 294⟩,
  ⟨1397722, 1400412, 208⟩,
  ⟨1400412, 1400413, 0⟩,
  ⟨1400413, 1400839, 26⟩,
  ⟨1400839, 1401387, 36⟩,
  ⟨1401387, 1407415, 411⟩,
  ⟨1407415, 1407416, 0⟩,
  ⟨1407416, 1407844, 33⟩,
  ⟨1407844, 1408641, 50⟩,
  ⟨1408641, 1414453, 415⟩,
  ⟨1414453, 1414454, 0⟩,
  ⟨1414454, 1414884, 22⟩,
  ⟨1414884, 1419646, 316⟩,
  ⟨1419646, 1421526, 132⟩,
  ⟨1421526, 1421527, 1⟩,
  ⟨1421527, 1421959, 28⟩,
  ⟨1421959, 1428634, 479⟩,
  ⟨1428634, 1428635, 0⟩,
  ⟨1428635, 1429069, 32⟩,
  ⟨1429069, 1429415, 24⟩,
  ⟨1429415, 1430736, 92⟩,
  ⟨1430736, 1435778, 379⟩,
  ⟨1435778, 1435779, 0⟩,
  ⟨1435779, 1436215, 30⟩,
  ⟨1436215, 1441913, 404⟩,
  ⟨1441913, 1442957, 70⟩,
  ⟨1442957, 1442958, 0⟩,
  ⟨1442958, 1443396, 29⟩,
  ⟨1443396, 1450172, 479⟩,
  ⟨1450172, 1450173, 0⟩,
  ⟨1450173, 1450614, 34⟩,
  ⟨1450614, 1453177, 178⟩,
  ⟨1453177, 1457423, 309⟩,
  ⟨1457423, 1457424, 0⟩,
  ⟨1457424, 1457867, 26⟩,
  ⟨1457867, 1464529, 476⟩,
  ⟨1464529, 1464711, 8⟩,
  ⟨1464711, 1464712, 0⟩,
  ⟨1464712, 1465157, 36⟩,
  ⟨1465157, 1472035, 474⟩,
  ⟨1472035, 1472036, 0⟩,
  ⟨1472036, 1472484, 31⟩,
  ⟨1472484, 1475970, 235⟩,
  ⟨1475970, 1479396, 258⟩,
  ⟨1479396, 1479397, 0⟩,
  ⟨1479397, 1479847, 34⟩,
  ⟨1479847, 1486793, 485⟩,
  ⟨1486793, 1486794, 0⟩,
  ⟨1486794, 1487247, 35⟩,
  ⟨1487247, 1487501, 16⟩,
  ⟨1487501, 1494227, 490⟩]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem countBins21_verified : checkPrimeBins 590982 156132 countBins21 = true := by
  decide +kernel

private def countBins22 : List PrimeBin := [
  ⟨1494227, 1494228, 0⟩,
  ⟨1494228, 1494683, 37⟩,
  ⟨1494683, 1499122, 296⟩,
  ⟨1499122, 1501699, 186⟩,
  ⟨1501699, 1501700, 0⟩,
  ⟨1501700, 1502157, 33⟩,
  ⟨1502157, 1509208, 517⟩,
  ⟨1509208, 1509209, 0⟩,
  ⟨1509209, 1509668, 29⟩,
  ⟨1509668, 1510833, 88⟩,
  ⟨1510833, 1516755, 412⟩,
  ⟨1516755, 1516756, 0⟩,
  ⟨1516756, 1517217, 31⟩,
  ⟨1517217, 1522636, 368⟩,
  ⟨1522636, 1524339, 124⟩,
  ⟨1524339, 1524340, 0⟩,
  ⟨1524340, 1524803, 36⟩,
  ⟨1524803, 1531961, 478⟩,
  ⟨1531961, 1531962, 0⟩,
  ⟨1531962, 1532428, 33⟩,
  ⟨1532428, 1534531, 143⟩,
  ⟨1534531, 1539621, 359⟩,
  ⟨1539621, 1539622, 0⟩,
  ⟨1539622, 1540090, 37⟩,
  ⟨1540090, 1546519, 443⟩,
  ⟨1546519, 1547320, 51⟩,
  ⟨1547320, 1547321, 0⟩,
  ⟨1547321, 1547790, 37⟩,
  ⟨1547790, 1555057, 505⟩,
  ⟨1555057, 1555058, 0⟩,
  ⟨1555058, 1555530, 38⟩,
  ⟨1555530, 1558601, 221⟩,
  ⟨1558601, 1562833, 286⟩,
  ⟨1562833, 1562834, 0⟩,
  ⟨1562834, 1563308, 39⟩,
  ⟨1563308, 1570648, 510⟩,
  ⟨1570648, 1570649, 1⟩,
  ⟨1570649, 1570777, 8⟩,
  ⟨1570777, 1571125, 28⟩,
  ⟨1571125, 1578502, 514⟩,
  ⟨1578502, 1578503, 0⟩,
  ⟨1578503, 1578981, 31⟩,
  ⟨1578981, 1583048, 280⟩,
  ⟨1583048, 1586395, 230⟩,
  ⟨1586395, 1586396, 0⟩,
  ⟨1586396, 1586877, 33⟩,
  ⟨1586877, 1594327, 511⟩,
  ⟨1594327, 1594328, 0⟩,
  ⟨1594328, 1594812, 32⟩,
  ⟨1594812, 1595415, 50⟩,
  ⟨1595415, 1602299, 476⟩,
  ⟨1602299, 1602300, 0⟩,
  ⟨1602300, 1602786, 38⟩,
  ⟨1602786, 1607879, 375⟩,
  ⟨1607879, 1610311, 158⟩,
  ⟨1610311, 1610312, 0⟩,
  ⟨1610312, 1610801, 39⟩,
  ⟨1610801, 1618363, 516⟩,
  ⟨1618363, 1618364, 0⟩,
  ⟨1618364, 1618855, 39⟩,
  ⟨1618855, 1620440, 108⟩,
  ⟨1620440, 1626455, 427⟩,
  ⟨1626455, 1626456, 0⟩,
  ⟨1626456, 1626949, 32⟩,
  ⟨1626949, 1633099, 440⟩,
  ⟨1633099, 1634588, 114⟩,
  ⟨1634588, 1634589, 0⟩,
  ⟨1634589, 1635085, 38⟩,
  ⟨1635085, 1642761, 505⟩,
  ⟨1642761, 1642762, 0⟩,
  ⟨1642762, 1643261, 38⟩,
  ⟨1643261, 1645857, 183⟩,
  ⟨1645857, 1650975, 360⟩,
  ⟨1650975, 1650976, 0⟩,
  ⟨1650976, 1651478, 33⟩,
  ⟨1651478, 1658715, 510⟩,
  ⟨1658715, 1659230, 35⟩,
  ⟨1659230, 1659231, 0⟩,
  ⟨1659231, 1659735, 35⟩,
  ⟨1659735, 1667527, 540⟩,
  ⟨1667527, 1667528, 0⟩,
  ⟨1667528, 1668034, 47⟩,
  ⟨1668034, 1671673, 256⟩,
  ⟨1671673, 1675865, 295⟩,
  ⟨1675865, 1675866, 0⟩,
  ⟨1675866, 1676375, 30⟩,
  ⟨1676375, 1684245, 541⟩,
  ⟨1684245, 1684246, 0⟩,
  ⟨1684246, 1684732, 33⟩,
  ⟨1684732, 1684757, 2⟩,
  ⟨1684757, 1692667, 552⟩,
  ⟨1692667, 1692668, 0⟩,
  ⟨1692668, 1693182, 36⟩,
  ⟨1693182, 1697893, 333⟩,
  ⟨1697893, 1701131, 235⟩,
  ⟨1701131, 1701132, 0⟩,
  ⟨1701132, 1701648, 42⟩,
  ⟨1701648, 1709637, 549⟩,
  ⟨1709637, 1709638, 0⟩,
  ⟨1709638, 1710157, 35⟩,
  ⟨1710157, 1711157, 75⟩,
  ⟨1711157, 1718186, 473⟩,
  ⟨1718186, 1718187, 0⟩,
  ⟨1718187, 1718708, 42⟩,
  ⟨1718708, 1724525, 390⟩,
  ⟨1724525, 1726777, 160⟩,
  ⟨1726777, 1726778, 0⟩,
  ⟨1726778, 1727302, 41⟩,
  ⟨1727302, 1735411, 549⟩,
  ⟨1735411, 1735412, 0⟩,
  ⟨1735412, 1735939, 39⟩,
  ⟨1735939, 1737997, 134⟩,
  ⟨1737997, 1744089, 429⟩,
  ⟨1744089, 1744090, 0⟩,
  ⟨1744090, 1744620, 38⟩,
  ⟨1744620, 1751575, 502⟩,
  ⟨1751575, 1752810, 92⟩,
  ⟨1752810, 1752811, 1⟩,
  ⟨1752811, 1753343, 38⟩,
  ⟨1753343, 1761575, 538⟩,
  ⟨1761575, 1761576, 0⟩,
  ⟨1761576, 1762110, 36⟩,
  ⟨1762110, 1765259, 217⟩,
  ⟨1765259, 1770383, 357⟩,
  ⟨1770383, 1770384, 0⟩,
  ⟨1770384, 1770921, 39⟩,
  ⟨1770921, 1779050, 572⟩,
  ⟨1779050, 1779235, 12⟩,
  ⟨1779235, 1779236, 0⟩,
  ⟨1779236, 1779776, 36⟩,
  ⟨1779776, 1788132, 583⟩,
  ⟨1788132, 1788133, 0⟩,
  ⟨1788133, 1788675, 42⟩,
  ⟨1788675, 1792948, 291⟩,
  ⟨1792948, 1797073, 288⟩,
  ⟨1797073, 1797074, 0⟩,
  ⟨1797074, 1797619, 34⟩,
  ⟨1797619, 1806059, 595⟩,
  ⟨1806059, 1806060, 0⟩,
  ⟨1806060, 1806608, 43⟩,
  ⟨1806608, 1806955, 25⟩,
  ⟨1806955, 1815090, 566⟩,
  ⟨1815090, 1815091, 0⟩,
  ⟨1815091, 1815642, 43⟩,
  ⟨1815642, 1821071, 364⟩,
  ⟨1821071, 1824166, 213⟩,
  ⟨1824166, 1824167, 1⟩,
  ⟨1824167, 1824720, 43⟩,
  ⟨1824720, 1833287, 611⟩,
  ⟨1833287, 1833288, 0⟩,
  ⟨1833288, 1833844, 44⟩,
  ⟨1833844, 1835298, 99⟩,
  ⟨1835298, 1842454, 464⟩,
  ⟨1842454, 1842455, 0⟩,
  ⟨1842455, 1843014, 47⟩,
  ⟨1843014, 1849636, 466⟩,
  ⟨1849636, 1851667, 135⟩,
  ⟨1851667, 1851668, 0⟩,
  ⟨1851668, 1852230, 47⟩,
  ⟨1852230, 1860926, 617⟩,
  ⟨1860926, 1860927, 0⟩,
  ⟨1860927, 1861491, 34⟩,
  ⟨1861491, 1864086, 184⟩,
  ⟨1864086, 1870231, 435⟩,
  ⟨1870231, 1870232, 0⟩,
  ⟨1870232, 1870799, 40⟩,
  ⟨1870799, 1878649, 545⟩,
  ⟨1878649, 1879583, 59⟩,
  ⟨1879583, 1879584, 0⟩,
  ⟨1879584, 1880153, 34⟩,
  ⟨1880153, 1888981, 615⟩,
  ⟨1888981, 1888982, 0⟩,
  ⟨1888982, 1889554, 51⟩,
  ⟨1889554, 1893325, 262⟩,
  ⟨1893325, 1898426, 351⟩,
  ⟨1898426, 1898427, 0⟩,
  ⟨1898427, 1899002, 40⟩,
  ⟨1899002, 1907919, 600⟩,
  ⟨1907919, 1907920, 0⟩,
  ⟨1907920, 1908116, 16⟩]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem countBins22_verified : checkPrimeBins 747114 206944 countBins22 = true := by
  decide +kernel

private def countBins23 : List PrimeBin := [
  ⟨1908116, 1908498, 27⟩,
  ⟨1908498, 1917459, 639⟩,
  ⟨1917459, 1917460, 0⟩,
  ⟨1917460, 1918041, 45⟩,
  ⟨1918041, 1923023, 324⟩,
  ⟨1923023, 1927047, 291⟩,
  ⟨1927047, 1927048, 0⟩,
  ⟨1927048, 1927632, 48⟩,
  ⟨1927632, 1936683, 617⟩,
  ⟨1936683, 1936684, 0⟩,
  ⟨1936684, 1937270, 40⟩,
  ⟨1937270, 1938046, 50⟩,
  ⟨1938046, 1946367, 589⟩,
  ⟨1946367, 1946368, 0⟩,
  ⟨1946368, 1946957, 51⟩,
  ⟨1946957, 1953186, 413⟩,
  ⟨1953186, 1956099, 212⟩,
  ⟨1956099, 1956100, 0⟩,
  ⟨1956100, 1956692, 38⟩,
  ⟨1956692, 1965880, 620⟩,
  ⟨1965880, 1965881, 0⟩,
  ⟨1965881, 1966476, 41⟩,
  ⟨1966476, 1968445, 135⟩,
  ⟨1968445, 1975710, 471⟩,
  ⟨1975710, 1975711, 0⟩,
  ⟨1975711, 1976309, 33⟩,
  ⟨1976309, 1983823, 536⟩,
  ⟨1983823, 1985589, 122⟩,
  ⟨1985589, 1985590, 0⟩,
  ⟨1985590, 1986191, 38⟩,
  ⟨1986191, 1995517, 643⟩,
  ⟨1995517, 1995518, 0⟩,
  ⟨1995518, 1996123, 44⟩,
  ⟨1996123, 1999321, 240⟩,
  ⟨1999321, 2005495, 425⟩,
  ⟨2005495, 2005496, 0⟩,
  ⟨2005496, 2006103, 40⟩,
  ⟨2006103, 2014940, 627⟩,
  ⟨2014940, 2015523, 42⟩,
  ⟨2015523, 2015524, 0⟩,
  ⟨2015524, 2016135, 41⟩,
  ⟨2016135, 2025601, 645⟩,
  ⟨2025601, 2025602, 0⟩,
  ⟨2025602, 2026215, 42⟩,
  ⟨2026215, 2030681, 316⟩,
  ⟨2030681, 2035730, 357⟩,
  ⟨2035730, 2035731, 0⟩,
  ⟨2035731, 2036347, 40⟩,
  ⟨2036347, 2045909, 649⟩,
  ⟨2045909, 2045910, 0⟩,
  ⟨2045910, 2046529, 43⟩,
  ⟨2046529, 2046545, 0⟩,
  ⟨2046545, 2056139, 637⟩,
  ⟨2056139, 2056140, 0⟩,
  ⟨2056140, 2056762, 48⟩,
  ⟨2056762, 2062533, 403⟩,
  ⟨2062533, 2066420, 275⟩,
  ⟨2066420, 2066421, 0⟩,
  ⟨2066421, 2067046, 50⟩,
  ⟨2067046, 2076753, 649⟩,
  ⟨2076753, 2076754, 0⟩,
  ⟨2076754, 2077382, 40⟩,
  ⟨2077382, 2078646, 84⟩,
  ⟨2078646, 2087137, 585⟩,
  ⟨2087137, 2087138, 0⟩,
  ⟨2087138, 2087770, 47⟩,
  ⟨2087770, 2094885, 486⟩,
  ⟨2094885, 2097151, 150⟩,
  ⟨2097151, 2097152, 0⟩,
  ⟨2097152, 2097573, 29⟩,
  ⟨2097573, 2097574, 0⟩,
  ⟨2097574, 2098209, 43⟩,
  ⟨2098209, 2108061, 688⟩,
  ⟨2108061, 2108062, 0⟩,
  ⟨2108062, 2108700, 49⟩,
  ⟨2108700, 2111251, 171⟩,
  ⟨2111251, 2118602, 512⟩,
  ⟨2118602, 2118603, 0⟩,
  ⟨2118603, 2119245, 33⟩,
  ⟨2119245, 2127745, 581⟩,
  ⟨2127745, 2129196, 101⟩,
  ⟨2129196, 2129197, 0⟩,
  ⟨2129197, 2129841, 55⟩,
  ⟨2129841, 2139842, 671⟩,
  ⟨2139842, 2139843, 0⟩,
  ⟨2139843, 2140491, 50⟩,
  ⟨2140491, 2144368, 271⟩,
  ⟨2144368, 2150542, 417⟩,
  ⟨2150542, 2150543, 1⟩,
  ⟨2150543, 2151194, 44⟩,
  ⟨2151194, 2161120, 703⟩,
  ⟨2161120, 2161295, 13⟩,
  ⟨2161295, 2161296, 0⟩,
  ⟨2161296, 2161950, 47⟩,
  ⟨2161950, 2172102, 682⟩,
  ⟨2172102, 2172103, 0⟩,
  ⟨2172103, 2172761, 48⟩,
  ⟨2172761, 2178003, 368⟩,
  ⟨2178003, 2182963, 325⟩,
  ⟨2182963, 2182964, 0⟩,
  ⟨2182964, 2183625, 43⟩,
  ⟨2183625, 2193878, 715⟩,
  ⟨2193878, 2193879, 0⟩,
  ⟨2193879, 2194545, 46⟩,
  ⟨2194545, 2195018, 29⟩,
  ⟨2195018, 2204848, 657⟩,
  ⟨2204848, 2204849, 0⟩,
  ⟨2204849, 2205518, 39⟩,
  ⟨2205518, 2212166, 472⟩,
  ⟨2212166, 2215873, 237⟩,
  ⟨2215873, 2215874, 0⟩,
  ⟨2215874, 2216546, 45⟩,
  ⟨2216546, 2226953, 705⟩,
  ⟨2226953, 2226954, 0⟩,
  ⟨2226954, 2227629, 51⟩,
  ⟨2227629, 2229448, 126⟩,
  ⟨2229448, 2238088, 592⟩,
  ⟨2238088, 2238089, 0⟩,
  ⟨2238089, 2238767, 49⟩,
  ⟨2238767, 2246865, 546⟩,
  ⟨2246865, 2249279, 172⟩,
  ⟨2249279, 2249280, 0⟩,
  ⟨2249280, 2249962, 39⟩,
  ⟨2249962, 2260526, 737⟩,
  ⟨2260526, 2260527, 0⟩,
  ⟨2260527, 2261212, 50⟩,
  ⟨2261212, 2264418, 214⟩,
  ⟨2264418, 2271829, 531⟩,
  ⟨2271829, 2271830, 0⟩,
  ⟨2271830, 2272518, 52⟩,
  ⟨2272518, 2282108, 644⟩,
  ⟨2282108, 2283189, 62⟩,
  ⟨2283189, 2283190, 0⟩,
  ⟨2283190, 2283882, 42⟩,
  ⟨2283882, 2294605, 731⟩,
  ⟨2294605, 2294606, 0⟩,
  ⟨2294606, 2295301, 48⟩,
  ⟨2295301, 2299936, 319⟩,
  ⟨2299936, 2306079, 416⟩,
  ⟨2306079, 2306080, 0⟩,
  ⟨2306080, 2306778, 47⟩,
  ⟨2306778, 2317610, 726⟩,
  ⟨2317610, 2317611, 0⟩,
  ⟨2317611, 2317904, 20⟩,
  ⟨2317904, 2318312, 28⟩,
  ⟨2318312, 2329199, 737⟩,
  ⟨2329199, 2329200, 0⟩,
  ⟨2329200, 2329905, 49⟩,
  ⟨2329905, 2336012, 413⟩,
  ⟨2336012, 2340846, 326⟩,
  ⟨2340846, 2340847, 1⟩,
  ⟨2340847, 2341555, 46⟩,
  ⟨2341555, 2352551, 731⟩,
  ⟨2352551, 2352552, 0⟩,
  ⟨2352552, 2353263, 49⟩,
  ⟨2353263, 2354262, 74⟩,
  ⟨2354262, 2364314, 695⟩,
  ⟨2364314, 2364315, 0⟩,
  ⟨2364315, 2365030, 51⟩,
  ⟨2365030, 2372654, 512⟩,
  ⟨2372654, 2376136, 228⟩,
  ⟨2376136, 2376137, 0⟩,
  ⟨2376137, 2376855, 54⟩,
  ⟨2376855, 2388017, 769⟩,
  ⟨2388017, 2388018, 0⟩,
  ⟨2388018, 2388740, 52⟩,
  ⟨2388740, 2391190, 177⟩,
  ⟨2391190, 2399958, 592⟩,
  ⟨2399958, 2399959, 0⟩,
  ⟨2399959, 2400684, 47⟩,
  ⟨2400684, 2409871, 611⟩,
  ⟨2409871, 2411958, 131⟩,
  ⟨2411958, 2411959, 0⟩,
  ⟨2411959, 2412688, 52⟩,
  ⟨2412688, 2424018, 788⟩,
  ⟨2424018, 2424019, 0⟩,
  ⟨2424019, 2424751, 41⟩,
  ⟨2424751, 2428698, 273⟩,
  ⟨2428698, 2436139, 502⟩,
  ⟨2436139, 2436140, 0⟩]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem countBins23_verified : checkPrimeBins 954058 264012 countBins23 = true := by
  decide +kernel

private def countBins24 : List PrimeBin := [
  ⟨2436140, 2436876, 43⟩,
  ⟨2436876, 2447672, 729⟩,
  ⟨2447672, 2448320, 44⟩,
  ⟨2448320, 2448321, 0⟩,
  ⟨2448321, 2449061, 53⟩,
  ⟨2449061, 2460562, 795⟩,
  ⟨2460562, 2460563, 0⟩,
  ⟨2460563, 2461306, 57⟩,
  ⟨2461306, 2466794, 366⟩,
  ⟨2466794, 2472865, 407⟩,
  ⟨2472865, 2472866, 0⟩,
  ⟨2472866, 2473613, 54⟩,
  ⟨2473613, 2485230, 770⟩,
  ⟨2485230, 2485231, 0⟩,
  ⟨2485231, 2485981, 49⟩,
  ⟨2485981, 2486065, 8⟩,
  ⟨2486065, 2497657, 790⟩,
  ⟨2497657, 2497658, 0⟩,
  ⟨2497658, 2498412, 57⟩,
  ⟨2498412, 2505487, 486⟩,
  ⟨2505487, 2510146, 308⟩,
  ⟨2510146, 2510147, 0⟩,
  ⟨2510147, 2510904, 50⟩,
  ⟨2510904, 2522697, 789⟩,
  ⟨2522697, 2522698, 0⟩,
  ⟨2522698, 2523459, 58⟩,
  ⟨2523459, 2525061, 128⟩,
  ⟨2525061, 2535311, 701⟩,
  ⟨2535311, 2535312, 0⟩,
  ⟨2535312, 2536077, 44⟩,
  ⟨2536077, 2544788, 580⟩,
  ⟨2544788, 2547988, 205⟩,
  ⟨2547988, 2547989, 1⟩,
  ⟨2547989, 2548757, 57⟩,
  ⟨2548757, 2560728, 814⟩,
  ⟨2560728, 2560729, 0⟩,
  ⟨2560729, 2561502, 53⟩,
  ⟨2561502, 2564669, 222⟩,
  ⟨2564669, 2573532, 596⟩,
  ⟨2573532, 2573533, 1⟩,
  ⟨2573533, 2574310, 48⟩,
  ⟨2574310, 2584705, 738⟩,
  ⟨2584705, 2586400, 112⟩,
  ⟨2586400, 2586401, 0⟩,
  ⟨2586401, 2587182, 59⟩,
  ⟨2587182, 2599333, 818⟩,
  ⟨2599333, 2599334, 0⟩,
  ⟨2599334, 2600118, 52⟩,
  ⟨2600118, 2604898, 314⟩,
  ⟨2604898, 2612330, 491⟩,
  ⟨2612330, 2612331, 0⟩,
  ⟨2612331, 2613120, 57⟩,
  ⟨2613120, 2625248, 825⟩,
  ⟨2625248, 2625392, 8⟩,
  ⟨2625392, 2625393, 0⟩,
  ⟨2625393, 2626185, 52⟩,
  ⟨2626185, 2638519, 831⟩,
  ⟨2638519, 2638520, 0⟩,
  ⟨2638520, 2639317, 52⟩,
  ⟨2639317, 2645757, 453⟩,
  ⟨2645757, 2651712, 408⟩,
  ⟨2651712, 2651713, 1⟩,
  ⟨2651713, 2652514, 57⟩,
  ⟨2652514, 2664971, 849⟩,
  ⟨2664971, 2664972, 0⟩,
  ⟨2664972, 2665777, 58⟩,
  ⟨2665777, 2666426, 42⟩,
  ⟨2666426, 2678296, 773⟩,
  ⟨2678296, 2678297, 0⟩,
  ⟨2678297, 2679106, 51⟩,
  ⟨2679106, 2687257, 563⟩,
  ⟨2687257, 2691688, 306⟩,
  ⟨2691688, 2691689, 0⟩,
  ⟨2691689, 2692502, 48⟩,
  ⟨2692502, 2705147, 872⟩,
  ⟨2705147, 2705148, 0⟩,
  ⟨2705148, 2705966, 50⟩,
  ⟨2705966, 2708251, 153⟩,
  ⟨2708251, 2718673, 724⟩,
  ⟨2718673, 2718674, 0⟩,
  ⟨2718674, 2719496, 64⟩,
  ⟨2719496, 2729409, 635⟩,
  ⟨2729409, 2732267, 196⟩,
  ⟨2732267, 2732268, 0⟩,
  ⟨2732268, 2733093, 57⟩,
  ⟨2733093, 2745929, 851⟩,
  ⟨2745929, 2745930, 0⟩,
  ⟨2745930, 2746759, 53⟩,
  ⟨2746759, 2750732, 260⟩,
  ⟨2750732, 2759659, 599⟩,
  ⟨2759659, 2759660, 0⟩,
  ⟨2759660, 2760494, 59⟩,
  ⟨2760494, 2772222, 803⟩,
  ⟨2772222, 2773458, 82⟩,
  ⟨2773458, 2773459, 0⟩,
  ⟨2773459, 2774296, 55⟩,
  ⟨2774296, 2787326, 877⟩,
  ⟨2787326, 2787327, 0⟩,
  ⟨2787327, 2788169, 52⟩,
  ⟨2788169, 2793879, 373⟩,
  ⟨2793879, 2801263, 503⟩,
  ⟨2801263, 2801264, 0⟩,
  ⟨2801264, 2802110, 60⟩,
  ⟨2802110, 2815270, 921⟩,
  ⟨2815270, 2815271, 1⟩,
  ⟨2815271, 2815706, 26⟩,
  ⟨2815706, 2816121, 28⟩,
  ⟨2816121, 2829347, 886⟩,
  ⟨2829347, 2829348, 0⟩,
  ⟨2829348, 2830202, 65⟩,
  ⟨2830202, 2837703, 532⟩,
  ⟨2837703, 2843494, 392⟩,
  ⟨2843494, 2843495, 0⟩,
  ⟨2843495, 2844354, 60⟩,
  ⟨2844354, 2857712, 887⟩,
  ⟨2857712, 2857713, 0⟩,
  ⟨2857713, 2858576, 53⟩,
  ⟨2858576, 2859872, 80⟩,
  ⟨2859872, 2872001, 810⟩,
  ⟨2872001, 2872002, 0⟩,
  ⟨2872002, 2872869, 62⟩,
  ⟨2872869, 2882214, 616⟩,
  ⟨2882214, 2886362, 280⟩,
  ⟨2886362, 2886363, 0⟩,
  ⟨2886363, 2887233, 60⟩,
  ⟨2887233, 2900794, 900⟩,
  ⟨2900794, 2900795, 0⟩,
  ⟨2900795, 2901670, 65⟩,
  ⟨2901670, 2904731, 201⟩,
  ⟨2904731, 2915298, 702⟩,
  ⟨2915298, 2915299, 1⟩,
  ⟨2915299, 2916179, 60⟩,
  ⟨2916179, 2927424, 763⟩,
  ⟨2927424, 2929875, 160⟩,
  ⟨2929875, 2929876, 0⟩,
  ⟨2929876, 2930760, 63⟩,
  ⟨2930760, 2944525, 911⟩,
  ⟨2944525, 2944526, 0⟩,
  ⟨2944526, 2945414, 60⟩,
  ⟨2945414, 2950294, 325⟩,
  ⟨2950294, 2959248, 579⟩,
  ⟨2959248, 2959249, 0⟩,
  ⟨2959249, 2960141, 63⟩,
  ⟨2960141, 2973343, 903⟩,
  ⟨2973343, 2974045, 44⟩,
  ⟨2974045, 2974046, 0⟩,
  ⟨2974046, 2974942, 58⟩,
  ⟨2974942, 2988916, 951⟩,
  ⟨2988916, 2988917, 0⟩,
  ⟨2988917, 2989817, 51⟩,
  ⟨2989817, 2996572, 457⟩,
  ⟨2996572, 3003861, 503⟩,
  ⟨3003861, 3003862, 0⟩,
  ⟨3003862, 3004767, 59⟩,
  ⟨3004767, 3018881, 933⟩,
  ⟨3018881, 3018882, 0⟩,
  ⟨3018882, 3019791, 59⟩,
  ⟨3019791, 3019982, 12⟩,
  ⟨3019982, 3033976, 933⟩,
  ⟨3033976, 3033977, 0⟩,
  ⟨3033977, 3034890, 61⟩,
  ⟨3034890, 3043575, 579⟩,
  ⟨3043575, 3049146, 361⟩,
  ⟨3049146, 3049147, 0⟩,
  ⟨3049147, 3050066, 61⟩,
  ⟨3050066, 3064392, 942⟩,
  ⟨3064392, 3064393, 0⟩,
  ⟨3064393, 3065317, 49⟩,
  ⟨3065317, 3067352, 137⟩,
  ⟨3067352, 3079714, 864⟩,
  ⟨3079714, 3079715, 0⟩,
  ⟨3079715, 3080644, 61⟩,
  ⟨3080644, 3091315, 732⟩,
  ⟨3091315, 3095113, 251⟩,
  ⟨3095113, 3095114, 0⟩,
  ⟨3095114, 3096048, 64⟩,
  ⟨3096048, 3110589, 966⟩,
  ⟨3110589, 3110590, 0⟩,
  ⟨3110590, 3111529, 66⟩,
  ⟨3111529, 3115465, 258⟩]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem countBins24_verified : checkPrimeBins 1218070 339663 countBins24 = true := by
  decide +kernel

private def countBins25 : List PrimeBin := [
  ⟨3115465, 3126142, 719⟩,
  ⟨3126142, 3126143, 0⟩,
  ⟨3126143, 3127087, 59⟩,
  ⟨3127087, 3139804, 852⟩,
  ⟨3139804, 3141773, 128⟩,
  ⟨3141773, 3141774, 0⟩,
  ⟨3141774, 3142723, 61⟩,
  ⟨3142723, 3157482, 1007⟩,
  ⟨3157482, 3157483, 0⟩,
  ⟨3157483, 3158437, 57⟩,
  ⟨3158437, 3164333, 380⟩,
  ⟨3164333, 3173270, 620⟩,
  ⟨3173270, 3173271, 0⟩,
  ⟨3173271, 3174229, 62⟩,
  ⟨3174229, 3189054, 988⟩,
  ⟨3189054, 3189137, 5⟩,
  ⟨3189137, 3189138, 0⟩,
  ⟨3189138, 3190101, 73⟩,
  ⟨3190101, 3205083, 1024⟩,
  ⟨3205083, 3205084, 0⟩,
  ⟨3205084, 3206052, 55⟩,
  ⟨3206052, 3213968, 535⟩,
  ⟨3213968, 3221109, 490⟩,
  ⟨3221109, 3221110, 0⟩,
  ⟨3221110, 3222082, 65⟩,
  ⟨3222082, 3237215, 1028⟩,
  ⟨3237215, 3237216, 0⟩,
  ⟨3237216, 3238193, 68⟩,
  ⟨3238193, 3239077, 65⟩,
  ⟨3239077, 3253402, 932⟩,
  ⟨3253402, 3253403, 0⟩,
  ⟨3253403, 3254385, 63⟩,
  ⟨3254385, 3264382, 669⟩,
  ⟨3264382, 3269670, 355⟩,
  ⟨3269670, 3269671, 0⟩,
  ⟨3269671, 3270657, 69⟩,
  ⟨3270657, 3286019, 1019⟩,
  ⟨3286019, 3286020, 0⟩,
  ⟨3286020, 3287010, 70⟩,
  ⟨3287010, 3289884, 195⟩,
  ⟨3289884, 3302450, 816⟩,
  ⟨3302450, 3302451, 0⟩,
  ⟨3302451, 3303446, 63⟩,
  ⟨3303446, 3315586, 827⟩,
  ⟨3315586, 3318963, 215⟩,
  ⟨3318963, 3318964, 0⟩,
  ⟨3318964, 3319964, 67⟩,
  ⟨3319964, 3335558, 1023⟩,
  ⟨3335558, 3335559, 0⟩,
  ⟨3335559, 3336564, 67⟩,
  ⟨3336564, 3341489, 345⟩,
  ⟨3341489, 3352236, 706⟩,
  ⟨3352236, 3352237, 0⟩,
  ⟨3352237, 3353248, 66⟩,
  ⟨3353248, 3367594, 934⟩,
  ⟨3367594, 3368998, 96⟩,
  ⟨3368998, 3368999, 0⟩,
  ⟨3368999, 3370014, 76⟩,
  ⟨3370014, 3385843, 1050⟩,
  ⟨3385843, 3385844, 0⟩,
  ⟨3385844, 3386865, 70⟩,
  ⟨3386865, 3393903, 467⟩,
  ⟨3393903, 3402773, 598⟩,
  ⟨3402773, 3402774, 0⟩,
  ⟨3402774, 3403800, 74⟩,
  ⟨3403800, 3419787, 1064⟩,
  ⟨3419787, 3419788, 0⟩,
  ⟨3419788, 3420417, 46⟩,
  ⟨3420417, 3420819, 33⟩,
  ⟨3420819, 3436886, 1076⟩,
  ⟨3436886, 3436887, 0⟩,
  ⟨3436887, 3437924, 77⟩,
  ⟨3437924, 3447139, 616⟩,
  ⟨3447139, 3454071, 451⟩,
  ⟨3454071, 3454072, 0⟩,
  ⟨3454072, 3455114, 77⟩,
  ⟨3455114, 3471342, 1043⟩,
  ⟨3471342, 3471343, 1⟩,
  ⟨3471343, 3472390, 70⟩,
  ⟨3472390, 3474069, 118⟩,
  ⟨3474069, 3488699, 923⟩,
  ⟨3488699, 3488700, 0⟩,
  ⟨3488700, 3489752, 67⟩,
  ⟨3489752, 3501210, 751⟩,
  ⟨3501210, 3506143, 342⟩,
  ⟨3506143, 3506144, 0⟩,
  ⟨3506144, 3507202, 56⟩,
  ⟨3507202, 3523674, 1083⟩,
  ⟨3523674, 3523675, 0⟩,
  ⟨3523675, 3524739, 69⟩,
  ⟨3524739, 3528563, 242⟩,
  ⟨3528563, 3541293, 828⟩,
  ⟨3541293, 3541294, 0⟩,
  ⟨3541294, 3542363, 71⟩,
  ⟨3542363, 3556129, 908⟩,
  ⟨3556129, 3559000, 193⟩,
  ⟨3559000, 3559001, 0⟩,
  ⟨3559001, 3560075, 78⟩,
  ⟨3560075, 3576796, 1104⟩,
  ⟨3576796, 3576797, 0⟩,
  ⟨3576797, 3577876, 64⟩,
  ⟨3577876, 3583911, 397⟩,
  ⟨3583911, 3594680, 709⟩,
  ⟨3594680, 3594681, 0⟩,
  ⟨3594681, 3595767, 78⟩,
  ⟨3595767, 3611910, 1103⟩,
  ⟨3611910, 3612654, 53⟩,
  ⟨3612654, 3612655, 0⟩,
  ⟨3612655, 3613746, 81⟩,
  ⟨3613746, 3630718, 1142⟩,
  ⟨3630718, 3630719, 0⟩,
  ⟨3630719, 3631815, 78⟩,
  ⟨3631815, 3640128, 539⟩,
  ⟨3640128, 3648872, 562⟩,
  ⟨3648872, 3648873, 0⟩,
  ⟨3648873, 3649975, 65⟩,
  ⟨3649975, 3667117, 1126⟩,
  ⟨3667117, 3667118, 0⟩,
  ⟨3667118, 3668225, 65⟩,
  ⟨3668225, 3668566, 21⟩,
  ⟨3668566, 3685453, 1144⟩,
  ⟨3685453, 3685454, 0⟩,
  ⟨3685454, 3686566, 73⟩,
  ⟨3686566, 3697226, 726⟩,
  ⟨3697226, 3703881, 437⟩,
  ⟨3703881, 3703882, 0⟩,
  ⟨3703882, 3705000, 77⟩,
  ⟨3705000, 3722401, 1152⟩,
  ⟨3722401, 3722402, 0⟩,
  ⟨3722402, 3723525, 68⟩,
  ⟨3723525, 3726110, 179⟩,
  ⟨3726110, 3741014, 998⟩,
  ⟨3741014, 3741015, 0⟩,
  ⟨3741015, 3742142, 78⟩,
  ⟨3742142, 3750001, 513⟩,
  ⟨3750001, 3755220, 356⟩,
  ⟨3755220, 3759720, 289⟩,
  ⟨3759720, 3759721, 0⟩,
  ⟨3759721, 3778519, 1212⟩,
  ⟨3778519, 3778520, 0⟩,
  ⟨3778520, 3784557, 400⟩,
  ⟨3784557, 3797412, 828⟩,
  ⟨3797412, 3797413, 0⟩,
  ⟨3797413, 3814123, 1117⟩,
  ⟨3814123, 3816400, 164⟩,
  ⟨3816400, 3816401, 0⟩,
  ⟨3816401, 3825002, 580⟩,
  ⟨3825002, 3835483, 683⟩,
  ⟨3835483, 3835484, 0⟩,
  ⟨3835484, 3843920, 566⟩,
  ⟨3843920, 3854661, 704⟩,
  ⟨3854661, 3854662, 0⟩,
  ⟨3854662, 3873935, 1258⟩,
  ⟨3873935, 3873936, 0⟩,
  ⟨3873936, 3873950, 1⟩,
  ⟨3873950, 3893305, 1290⟩,
  ⟨3893305, 3893306, 0⟩,
  ⟨3893306, 3901503, 535⟩,
  ⟨3901503, 3904215, 170⟩,
  ⟨3904215, 3912772, 573⟩,
  ⟨3912772, 3912773, 0⟩,
  ⟨3912773, 3932336, 1302⟩,
  ⟨3932336, 3932337, 0⟩,
  ⟨3932337, 3934716, 149⟩,
  ⟨3934716, 3951998, 1161⟩,
  ⟨3951998, 3951999, 0⟩,
  ⟨3951999, 3965455, 855⟩,
  ⟨3965455, 3971758, 407⟩,
  ⟨3971758, 3971759, 0⟩,
  ⟨3971759, 3979534, 525⟩,
  ⟨3979534, 3991617, 758⟩,
  ⟨3991617, 3991618, 0⟩,
  ⟨3991618, 3996435, 325⟩,
  ⟨3996435, 4000000, 220⟩,
  ⟨4000000, 4000001, 0⟩,
  ⟨4000001, 4027657, 1831⟩,
  ⟨4027657, 4059123, 2105⟩,
  ⟨4059123, 4059125, 0⟩,
  ⟨4059125, 4080001, 1375⟩,
  ⟨4080001, 4080002, 0⟩]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem countBins25_verified : checkPrimeBins 1557733 482268 countBins25 = true := by
  decide +kernel

private def countBins26 : List PrimeBin := [
  ⟨4080002, 4090834, 709⟩,
  ⟨4090834, 4122793, 2078⟩,
  ⟨4122793, 4140308, 1122⟩,
  ⟨4140308, 4155002, 971⟩,
  ⟨4155002, 4161602, 445⟩,
  ⟨4161602, 4161603, 0⟩,
  ⟨4161603, 4187462, 1710⟩,
  ⟨4187462, 4194303, 455⟩,
  ⟨4194303, 4194304, 0⟩,
  ⟨4194304, 4220176, 1690⟩,
  ⟨4220176, 4223115, 205⟩,
  ⟨4223115, 4244835, 1411⟩,
  ⟨4244835, 4244836, 0⟩,
  ⟨4244836, 4253146, 546⟩,
  ⟨4253146, 4286373, 2149⟩,
  ⟨4286373, 4307578, 1383⟩,
  ⟨4307578, 4319860, 809⟩,
  ⟨4319860, 4329732, 637⟩,
  ⟨4329732, 4329733, 1⟩,
  ⟨4329733, 4353608, 1543⟩,
  ⟨4353608, 4387620, 2226⟩,
  ⟨4387620, 4393729, 391⟩,
  ⟨4393729, 4416327, 1467⟩,
  ⟨4416327, 4416328, 0⟩,
  ⟨4416328, 4421898, 378⟩,
  ⟨4421898, 4456444, 2302⟩,
  ⟨4456444, 4481604, 1655⟩,
  ⟨4481604, 4491259, 647⟩,
  ⟨4491259, 4504654, 873⟩,
  ⟨4504654, 4504655, 0⟩,
  ⟨4504655, 4526346, 1378⟩,
  ⟨4526346, 4561708, 2295⟩,
  ⟨4561708, 4571236, 639⟩,
  ⟨4571236, 4594748, 1539⟩,
  ⟨4594748, 4594749, 0⟩,
  ⟨4594749, 4597346, 168⟩,
  ⟨4597346, 4633262, 2330⟩,
  ⟨4633262, 4662661, 1898⟩,
  ⟨4662661, 4669459, 446⟩,
  ⟨4669459, 4686643, 1151⟩,
  ⟨4686643, 4686644, 0⟩,
  ⟨4686644, 4705939, 1255⟩,
  ⟨4705939, 4742704, 2398⟩,
  ⟨4742704, 4755915, 840⟩,
  ⟨4755915, 4779756, 1529⟩,
  ⟨4779756, 4780376, 39⟩,
  ⟨4780376, 4780377, 0⟩,
  ⟨4780377, 4817097, 2390⟩,
  ⟨4817097, 4851034, 2209⟩,
  ⟨4851034, 4854730, 242⟩,
  ⟨4854730, 4875984, 1383⟩,
  ⟨4875984, 4875985, 0⟩,
  ⟨4875985, 4892657, 1104⟩,
  ⟨4892657, 4930880, 2502⟩,
  ⟨4930880, 4948055, 1114⟩,
  ⟨4948055, 4969402, 1413⟩,
  ⟨4969402, 4973504, 254⟩,
  ⟨4973504, 4973505, 0⟩,
  ⟨4973505, 5008225, 2268⟩,
  ⟨5008225, 5047017, 2485⟩,
  ⟨5047017, 5047351, 25⟩,
  ⟨5047351, 5072975, 1661⟩,
  ⟨5072975, 5072976, 0⟩,
  ⟨5072976, 5086783, 902⟩,
  ⟨5086783, 5126523, 2568⟩,
  ⟨5126523, 5147957, 1384⟩,
  ⟨5147957, 5166573, 1196⟩,
  ⟨5166573, 5174435, 509⟩,
  ⟨5174435, 5174436, 0⟩,
  ⟨5174436, 5206936, 2107⟩,
  ⟨5206936, 5247615, 2634⟩,
  ⟨5247615, 5250917, 234⟩,
  ⟨5250917, 5277924, 1731⟩,
  ⟨5277924, 5277925, 0⟩,
  ⟨5277925, 5288611, 675⟩,
  ⟨5288611, 5329928, 2675⟩,
  ⟨5329928, 5355936, 1686⟩,
  ⟨5355936, 5371568, 986⟩,
  ⟨5371568, 5383483, 808⟩,
  ⟨5383483, 5383484, 0⟩,
  ⟨5383484, 5413533, 1913⟩,
  ⟨5413533, 5455826, 2729⟩,
  ⟨5455826, 5463055, 489⟩,
  ⟨5463055, 5491153, 1772⟩,
  ⟨5491153, 5491154, 0⟩,
  ⟨5491154, 5498449, 480⟩,
  ⟨5498449, 5541405, 2756⟩,
  ⟨5541405, 5572317, 1985⟩,
  ⟨5572317, 5584697, 781⟩,
  ⟨5584697, 5600977, 1046⟩,
  ⟨5600977, 5600978, 0⟩,
  ⟨5600978, 5628327, 1744⟩,
  ⟨5628327, 5672298, 2793⟩,
  ⟨5672298, 5683764, 729⟩,
  ⟨5683764, 5712997, 1908⟩,
  ⟨5712997, 5712998, 0⟩,
  ⟨5712998, 5716612, 242⟩,
  ⟨5716612, 5761273, 2863⟩,
  ⟨5761273, 5797440, 2290⟩,
  ⟨5797440, 5806282, 574⟩,
  ⟨5806282, 5827257, 1324⟩,
  ⟨5827257, 5827258, 0⟩,
  ⟨5827258, 5851643, 1584⟩,
  ⟨5851643, 5897358, 2950⟩,
  ⟨5897358, 5913389, 1047⟩,
  ⟨5913389, 5943431, 1953⟩,
  ⟨5943431, 5943803, 27⟩,
  ⟨5943803, 5943804, 0⟩,
  ⟨5943804, 5989864, 2925⟩,
  ⟨5989864, 6031657, 2704⟩,
  ⟨6031657, 6036659, 279⟩,
  ⟨6036659, 6062680, 1662⟩,
  ⟨6062680, 6062681, 1⟩,
  ⟨6062681, 6083820, 1352⟩,
  ⟨6083820, 6131349, 3038⟩,
  ⟨6131349, 6152291, 1352⟩,
  ⟨6152291, 6179250, 1729⟩,
  ⟨6179250, 6183934, 281⟩,
  ⟨6183934, 6183935, 0⟩,
  ⟨6183935, 6227525, 2767⟩,
  ⟨6227525, 6275337, 3081⟩,
  ⟨6275337, 6276177, 50⟩,
  ⟨6276177, 6307613, 2066⟩,
  ⟨6307613, 6307614, 0⟩,
  ⟨6307614, 6325209, 1114⟩,
  ⟨6325209, 6374624, 3115⟩,
  ⟨6374624, 6400844, 1653⟩,
  ⟨6400844, 6424425, 1503⟩,
  ⟨6424425, 6433766, 588⟩,
  ⟨6433766, 6433767, 0⟩,
  ⟨6433767, 6474615, 2590⟩,
  ⟨6474615, 6525197, 3236⟩,
  ⟨6525197, 6528861, 229⟩,
  ⟨6528861, 6562442, 2156⟩,
  ⟨6562442, 6562443, 0⟩,
  ⟨6562443, 6576175, 872⟩,
  ⟨6576175, 6627551, 3288⟩,
  ⟨6627551, 6659439, 2001⟩,
  ⟨6659439, 6679328, 1264⟩,
  ⟨6679328, 6693691, 910⟩,
  ⟨6693691, 6693692, 0⟩,
  ⟨6693692, 6731510, 2434⟩,
  ⟨6731510, 6784099, 3352⟩,
  ⟨6784099, 6792629, 511⟩,
  ⟨6792629, 6827565, 2248⟩,
  ⟨6827565, 6827566, 0⟩,
  ⟨6827566, 6837099, 596⟩,
  ⟨6837099, 6890513, 3446⟩,
  ⟨6890513, 6928482, 2394⟩,
  ⟨6928482, 6944345, 1025⟩,
  ⟨6944345, 6964117, 1273⟩,
  ⟨6964117, 6964118, 0⟩,
  ⟨6964118, 6998597, 2187⟩,
  ⟨6998597, 7053273, 3505⟩,
  ⟨7053273, 7067052, 845⟩,
  ⟨7067052, 7103400, 2339⟩,
  ⟨7103400, 7103401, 1⟩,
  ⟨7103401, 7108376, 315⟩,
  ⟨7108376, 7163910, 3475⟩,
  ⟨7163910, 7208393, 2807⟩,
  ⟨7208393, 7219878, 726⟩,
  ⟨7219878, 7245469, 1624⟩,
  ⟨7245469, 7245470, 0⟩,
  ⟨7245470, 7276283, 1972⟩,
  ⟨7276283, 7333128, 3581⟩,
  ⟨7333128, 7352562, 1209⟩,
  ⟨7352562, 7390379, 2407⟩,
  ⟨7390379, 7390380, 0⟩,
  ⟨7390380, 7390418, 2⟩,
  ⟨7390418, 7448155, 3661⟩,
  ⟨7448155, 7499613, 3212⟩,
  ⟨7499613, 7506343, 429⟩,
  ⟨7506343, 7538187, 1980⟩,
  ⟨7538187, 7538188, 0⟩,
  ⟨7538188, 7564986, 1713⟩,
  ⟨7564986, 7624087, 3720⟩,
  ⟨7624087, 7649606, 1632⟩,
  ⟨7649606, 7683650, 2144⟩,
  ⟨7683650, 7688951, 340⟩,
  ⟨7688951, 7688952, 0⟩]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem countBins26_verified : checkPrimeBins 2040001 1804475 countBins26 = true := by
  decide +kernel

private def publishedGrid0 : List (ℕ × ℕ × ℕ) :=
  [
    (7688952, 7743678, 3435),
    (7743678, 7802598, 3687),
    (7802598, 7804175, 89),
    (7804175, 7842731, 2455),
    (7842731, 7842732, 0),
    (7842732, 7865145, 1432),
    (7865145, 7926591, 3863),
    (7926591, 7958651, 2011),
    (7958651, 7988517, 1906),
    (7988517, 7999586, 676),
    (7999586, 7999587, 0),
    (7999587, 8050927, 3196),
    (8050927, 8113824, 3935),
    (8113824, 8117824, 253),
    (8117824, 8159578, 2634),
    (8159578, 8159579, 0),
    (8159579, 8177213, 1094),
    (8177213, 8241097, 4054),
    (8241097, 8280181, 2435),
    (8280181, 8305480, 1596),
    (8305480, 8322770, 1089),
    (8322770, 8322771, 0),
    (8322771, 8370366, 2977),
    (8370366, 8388607, 1146),
    (8388607, 8388608, 0),
    (8388608, 8435759, 2939),
    (8435759, 8445785, 596),
    (8445785, 8489226, 2743),
    (8489226, 8489227, 1),
    (8489227, 8501663, 786),
    (8501663, 8568082, 4180),
    (8568082, 8614701, 2970),
    (8614701, 8635020, 1258),
    (8635020, 8659011, 1521),
    (8659011, 8659012, 0),
    (8659012, 8702481, 2716),
    (8702481, 8770469, 4293),
    (8770469, 8786996, 1041),
    (8786996, 8832192, 2803),
    (8832192, 8832193, 0),
    (8832193, 8838988, 407),
    (8838988, 8908042, 4287),
    (8908042, 8962736, 3427),
    (8962736, 8977636, 931),
    (8977636, 9008836, 1942),
    (9008836, 9008837, 1),
    (9008837, 9047773, 2422),
    (9047773, 9118458, 4379),
    (9118458, 9141991, 1486),
    (9141991, 9189013, 2927),
    (9189013, 9189014, 0),
    (9189014, 9189695, 52),
    (9189695, 9261489, 4508),
    (9261489, 9324832, 3935),
    (9324832, 9333844, 565),
    (9333844, 9372794, 2442),
    (9372794, 9372795, 0),
    (9372795, 9406764, 2102),
    (9406764, 9480254, 4534),
    (9480254, 9511329, 1950),
    (9511329, 9554318, 2660),
    (9554318, 9560250, 381),
    (9560250, 9560251, 0),
    (9560251, 9628961, 4293),
    (9628961, 9701556, 4500),
    (9701556, 9704187, 163),
    (9704187, 9751456, 2960),
    (9751456, 9751457, 1),
    (9751457, 9780000, 1740),
    (9780000, 9856406, 4738),
    (9856406, 9895588, 2433),
    (9895588, 9933409, 2321),
    (9933409, 9946486, 811),
    (9946486, 9946487, 1),
    (9946487, 10011013, 3950),
    (10011013, 10089224, 4891),
    (10089224, 10093500, 264),
    (10093500, 10145416, 3237),
    (10145416, 10145417, 0),
    (10145417, 10168046, 1382),
    (10168046, 10247483, 4881),
    (10247483, 10295370, 2982),
    (10295370, 10327541, 1985),
    (10327541, 10348325, 1268),
    (10348325, 10348326, 0),
    (10348326, 10408224, 3741),
    (10408224, 10489538, 5059),
    (10489538, 10501277, 731),
    (10501277, 10555292, 3348),
    (10555292, 10555293, 0),
    (10555293, 10571487, 1015),
    (10571487, 10654076, 5088),
    (10654076, 10711304, 3591),
    (10711304, 10737310, 1600),
    (10737310, 10766398, 1794),
    (10766398, 10766399, 0),
    (10766399, 10821195, 3342),
    (10821195, 10905735, 5251),
    (10905735, 10925530, 1207),
    (10925530, 10981726, 3482),
    (10981726, 10981727, 0),
    (10981727, 10990936, 552),
    (10990936, 11076802, 5314),
    (11076802, 11144040, 4122),
    (11144040, 11163339, 1214),
    (11163339, 11201361, 2365),
    (11201361, 11201362, 0),
    (11201362, 11250552, 3013),
    (11250552, 11338446, 5389),
    (11338446, 11366922, 1745),
    (11366922, 11425389, 3582),
    (11425389, 11425390, 0),
    (11425390, 11427027, 100),
    (11427027, 11516300, 5480),
    (11516300, 11594261, 4838),
    (11594261, 11606271, 742),
    (11606271, 11653897, 2955),
    (11653897, 11653898, 0),
    (11653898, 11696944, 2629),
    (11696944, 11788326, 5622),
    (11788326, 11826147, 2325),
    (11826147, 11880422, 3331),
    (11880422, 11886975, 389),
    (11886975, 11886976, 0),
    (11886976, 11973237, 5309),
    (11973237, 12062670, 5492),
    (12062670, 12066777, 254),
    (12066777, 12124715, 3523),
    (12124715, 12124716, 0),
    (12124716, 12161048, 2237),
    (12161048, 12256056, 5801),
    (12256056, 12303924, 2950),
    (12303924, 12351806, 2929),
    (12351806, 12367210, 993),
    (12367210, 12367211, 0),
    (12367211, 12448304, 4976),
    (12448304, 12545556, 5914),
    (12545556, 12550003, 268),
    (12550003, 12614555, 3949),
    (12614555, 12614556, 0),
    (12614556, 12643568, 1792),
    (12643568, 12742345, 6069),
    (12742345, 12801003, 3599),
    (12801003, 12841894, 2498),
    (12841894, 12866847, 1542),
    (12866847, 12866848, 0),
    (12866848, 12942221, 4533),
    (12942221, 13043332, 6150),
    (13043332, 13057024, 837),
    (13057024, 13124184, 4033),
    (13124184, 13124185, 0),
    (13124185, 13145233, 1304),
    (13145233, 13247930, 6267),
    (13247930, 13318165, 4288),
    (13318165, 13351429, 2008),
    (13351429, 13386668, 2154),
    (13386668, 13386669, 0),
    (13386669, 13455737, 4182),
    (13455737, 13560859, 6363),
    (13560859, 13584528, 1439),
    (13584528, 13654402, 4278),
    (13654402, 13654403, 0),
    (13654403, 13666803, 769),
    (13666803, 13773574, 6487),
    (13773574, 13856220, 5076),
    (13856220, 13881180, 1516),
    (13881180, 13927491, 2862),
    (13927491, 13927492, 0),
    (13927492, 13989626, 3704),
    (13989626, 14098919, 6635),
    (14098919, 14133345, 2105),
    (14133345, 14206041, 4366),
    (14206041, 14206042, 0),
    (14206042, 14209066, 187),
    (14209066, 14320074, 6776),
    (14320074, 14416012, 5878),
    (14416012, 14431949, 958),
    (14431949, 14490162, 3524),
    (14490162, 14490163, 1),
    (14490163, 14544698, 3287),
    (14544698, 14658328, 6851),
    (14658328, 14704333, 2802),
    (14704333, 14772846, 4181),
    (14772846, 14779966, 445),
    (14779966, 14779967, 0),
    (14779967, 14888258, 6536),
    (14888258, 14998420, 6631),
    (14998420, 15004572, 364),
    (15004572, 15075566, 4292),
    (15075566, 15075567, 0),
    (15075567, 15121795, 2797),
    (15121795, 15239934, 7123),
    (15239934, 15298389, 3565),
    (15298389, 15358995, 3673),
    (15358995, 15377078, 1063),
    (15377078, 15377079, 0),
    (15377079, 15478987, 6100),
    (15478987, 15599916, 7371),
    (15599916, 15604357, 272),
    (15604357, 15684620, 4841),
    (15684620, 15684621, 0),
    (15684621, 15721790, 2259),
    (15721790, 15844616, 7382),
    (15844616, 15916444, 4363),
    (15916444, 15968402, 3144),
    (15968402, 15998313, 1796),
    (15998313, 15998314, 0),
    (15998314, 16093155, 5688),
    (16093155, 16218882, 7582),
    (16218882, 16234773, 934),
    (16234773, 16318280, 5050),
    (16318280, 16318281, 0),
    (16318281, 16345592, 1596),
    (16345592, 16473291, 7688),
    (16473291, 16559469, 5155),
    (16559469, 16601988, 2588),
    (16601988, 16644646, 2585),
    (16644646, 16644647, 0),
    (16644647, 16731691, 5225),
    (16731691, 16777215, 2762),
    (16777215, 16777216, 0),
    (16777216, 16862407, 5132),
    (16862407, 16890659, 1680),
    (16890659, 16977539, 5286),
    (16977539, 16977540, 0),
    (16977540, 16994144, 997),
    (16994144, 17126910, 7987),
    (17126910, 17228473, 6002),
    (17228473, 17260713, 1954),
    (17260713, 17317090, 3414),
    (17317090, 17317091, 0),
    (17317091, 17395562, 4716),
    (17395562, 17531464, 8241),
    (17531464, 17573042, 2512),
    (17573042, 17663432, 5391),
    (17663432, 17663433, 0),
    (17663433, 17668428, 289),
    (17668428, 17806462, 8262),
    (17806462, 17924504, 7021),
    (17924504, 17945574, 1282),
    (17945574, 18016701, 4316),
    (18016701, 18016702, 0),
    (18016702, 18085773, 4059),
    (18085773, 18227068, 8412),
    (18227068, 18282994, 3429),
    (18282994, 18369466, 5151),
    (18369466, 18377036, 445),
    (18377036, 18377037, 0),
    (18377037, 18512977, 8065),
    (18512977, 18648655, 8168),
    (18648655, 18657609, 553),
    (18657609, 18744577, 5181),
    (18744577, 18744578, 0),
    (18744578, 18803371, 3489),
    (18803371, 18950272, 8790),
    (18950272, 19021628, 4220),
    (19021628, 19098321, 4565),
    (19098321, 19119469, 1251),
    (19119469, 19119470, 0),
    (19119470, 19247526, 7622),
    (19247526, 19397897, 9005),
    (19397897, 19402061, 234),
    (19402061, 19501859, 5961),
    (19501859, 19501860, 0),
    (19501860, 19549443, 2803),
    (19549443, 19702173, 9069),
    (19702173, 19790102, 5249),
    (19790102, 19856096, 3958),
    (19856096, 19891897, 2137),
    (19891897, 19891898, 0),
    (19891898, 20011221, 7101),
    (20011221, 20167558, 9306),
    (20167558, 20185905, 1131),
    (20185905, 20289735, 6107),
    (20289735, 20289736, 0),
    (20289736, 20325117, 2099),
    (20325117, 20483906, 9374),
    (20483906, 20589623, 6304),
    (20589623, 20643936, 3213),
    (20643936, 20695530, 3107),
    (20695530, 20695531, 0),
    (20695531, 20805216, 6510),
    (20805216, 20967756, 9608),
    (20967756, 21001416, 1999),
    (21001416, 21109441, 6424),
    (21109441, 21109442, 0),
    (21109442, 21131566, 1308),
    (21131566, 21296656, 9779),
    (21296656, 21421445, 7375),
    (21421445, 21463036, 2501),
    (21463036, 21531630, 4028),
    (21531630, 21531631, 0),
    (21531631, 21630715, 5896),
    (21630715, 21799704, 10030),
    (21799704, 21849874, 2967),
    (21849874, 21962263, 6714),
    (21962263, 21962264, 0),
    (21962264, 21970014, 441),
    (21970014, 22141654, 10101),
    (22141654, 22286872, 8500),
    (22286872, 22314635, 1653),
    (22314635, 22401509, 5110),
    (22401509, 22401510, 0),
    (22401510, 22488968, 5145),
    (22488968, 22664663, 10409),
    (22664663, 22732610, 4041),
    (22732610, 22841730, 6407),
    (22841730, 22849540, 485),
    (22849540, 22849541, 0),
    (22849541, 23020181, 10108),
    (23020181, 23187263, 9846),
    (23187263, 23200026, 723),
    (23200026, 23306531, 6310),
    (23306531, 23306532, 0),
    (23306532, 23381276, 4430),
    (23381276, 23563942, 10737),
    (23563942, 23651009, 5101),
    (23651009, 23748035, 5696),
    (23748035, 23772662, 1451),
    (23772662, 23772663, 0),
    (23772663, 23933566, 9478),
    (23933566, 24120546, 10982),
    (24120546, 24124029, 184),
    (24124029, 24248116, 7351),
    (24248116, 24248117, 0),
    (24248117, 24308987, 3633),
    (24308987, 24498900, 11130),
    (24498900, 24606510, 6324),
    (24606510, 24690297, 4981),
    (24690297, 24733079, 2531),
    (24733079, 24733080, 0),
    (24733080, 24883189, 8767),
    (24883189, 25077588, 11390),
    (25077588, 25098640, 1245),
    (25098640, 25227741, 7508),
    (25227741, 25227742, 0),
    (25227742, 25273506, 2662),
    (25273506, 25470955, 11582),
    (25470955, 25600613, 7597),
    (25600613, 25669946, 4030),
    (25669946, 25732296, 3662),
    (25732296, 25732297, 0),
    (25732297, 25870492, 8158),
    (25870492, 26072605, 11832),
    (26072605, 26112626, 2332),
    (26112626, 26246942, 7845),
    (26246942, 26246943, 0),
    (26246943, 26276297, 1705),
    (26276297, 26481580, 12042),
    (26481580, 26634879, 9020),
    (26634879, 26688467, 3156),
    (26688467, 26771881, 4821),
    (26771881, 26771882, 0),
    (26771882, 26896970, 7324),
    (26896970, 27107102, 12332),
    (27107102, 27167577, 3549),
    (27167577, 27307319, 8096),
    (27307319, 27307320, 0),
    (27307320, 27318876, 656),
    (27318876, 27532304, 12463),
    (27532304, 27710928, 10452),
    (27710928, 27747400, 2182),
    (27747400, 27853466, 6099),
    (27853466, 27853467, 0),
    (27853467, 27964176, 6504),
    (27964176, 28182646, 12723),
    (28182646, 28265147, 4828),
    (28265147, 28402822, 8031),
    (28402822, 28410536, 445),
    (28410536, 28410537, 0),
    (28410537, 28624719, 12504),
    (28624719, 28830450, 11936),
    (28830450, 28848349, 1020),
    (28848349, 28978747, 7592),
    (28978747, 28978748, 0),
    (28978748, 29073726, 5509),
    (29073726, 29300864, 13208),
    (29300864, 29407060, 6210),
    (29407060, 29529777, 7082),
    (29529777, 29558322, 1664),
    (29558322, 29558323, 0),
    (29558323, 29760478, 11766),
    (29760478, 29992981, 13581),
    (29992981, 29995201, 132),
    (29995201, 30149489, 9039),
    (30149489, 30149490, 0),
    (30149490, 30227301, 4519),
    (30227301, 30463451, 13667),
    (30463451, 30595106, 7687),
    (30595106, 30701446, 6225),
    (30701446, 30752479, 2941),
    (30752479, 30752480, 0),
    (30752480, 30941301, 10970),
    (30941301, 31183029, 13870),
    (31183029, 31207008, 1405),
    (31207008, 31367529, 9319),
    (31367529, 31367530, 0),
    (31367530, 31426646, 3420),
    (31426646, 31672166, 14168),
    (31672166, 31831149, 9200),
    (31831149, 31919604, 5142),
    (31919604, 31994880, 4366),
    (31994880, 31994881, 0),
    (31994881, 32168975, 10073),
    (32168975, 32420295, 14536),
    (32420295, 32467772, 2735),
    (32467772, 32634778, 9717),
    (32634778, 32634779, 0),
    (32634779, 32673578, 2219),
    (32673578, 32928840, 14718),
    (32928840, 33117128, 10878),
    (33117128, 33186096, 3997),
    (33186096, 33287474, 5877),
    (33287474, 33287475, 0),
    (33287475, 33445362, 9163),
    (33445362, 33554431, 6258),
    (33554431, 33554432, 0),
    (33554432, 33706653, 8774),
    (33706653, 33779471, 4239),
    (33779471, 33953224, 9987),
    (33953224, 33953225, 0),
    (33953225, 33969986, 953),
    (33969986, 34235376, 15172),
    (34235376, 34455060, 12587),
    (34455060, 34502839, 2766),
    (34502839, 34632289, 7467),
    (34632289, 34632290, 0),
    (34632290, 34772392, 7987),
    (34772392, 35044051, 15654),
    (35044051, 35144162, 5741),
    (35144162, 35317832, 10025),
    (35317832, 35324935, 409),
    (35324935, 35324936, 0),
    (35324936, 35593752, 15466),
    (35593752, 35847046, 14581),
    (35847046, 35871828, 1408),
    (35871828, 36031434, 9201),
    (36031434, 36031435, 0),
    (36031435, 36152076, 6919),
    (36152076, 36434514, 16215),
    (36434514, 36563987, 7446),
    (36563987, 36719158, 8862),
    (36719158, 36752063, 1876),
    (36752063, 36752064, 0),
    (36752064, 37006026, 14563),
    (37006026, 37295135, 16602),
    (37295135, 37295267, 7),
    (37295267, 37487105, 11012),
    (37487105, 37487106, 0),
    (37487106, 37586503, 5697),
    (37586503, 37880147, 16822),
    (37880147, 38041173, 9198),
    (38041173, 38176085, 7800),
    (38176085, 38236848, 3502),
    (38236848, 38236849, 0),
    (38236849, 38474335, 13644),
    (38474335, 38774915, 17217),
    (38774915, 38801998, 1573),
    (38801998, 39001585, 11419),
    (39001585, 39001586, 0),
    (39001586, 39077844, 4346),
    (39077844, 39383139, 17566),
    (39383139, 39578038, 11181),
    (39578038, 39690819, 6511),
    (39690819, 39781617, 5172),
    (39781617, 39781618, 0),
    (39781618, 40000903, 12454),
    (40000903, 40313410, 17881),
    (40313410, 40369599, 3232),
    (40369599, 40577250, 11800),
    (40577250, 40577251, 0),
    (40577251, 40628358, 2894),
    (40628358, 40945767, 18130),
    (40945767, 41176992, 13224),
    (41176992, 41265655, 5035),
    (41265655, 41388796, 7017),
    (41388796, 41388797, 0),
    (41388797, 41588042, 11288),
    (41588042, 41912948, 18526),
    (41912948, 42000532, 4910),
    (42000532, 42216572, 12337),
    (42216572, 42216573, 0),
    (42216573, 42240392, 1339),
    (42240392, 42570395, 18856),
    (42570395, 42840543, 15352),
    (42840543, 42902976, 3502),
    (42902976, 43060904, 8923),
    (43060904, 43060905, 0),
    (43060905, 43238155, 10127),
    (43238155, 43575953, 19282),
    (43575953, 43697355, 6792),
    (43697355, 43916390, 12407),
    (43916390, 43922123, 315),
    (43922123, 43922124, 0),
    (43922124, 44259486, 19194),
    (44259486, 44571302, 17716),
    (44571302, 44605263, 1981),
    (44605263, 44800566, 11118),
    (44800566, 44800567, 0),
    (44800567, 44953741, 8666),
    (44953741, 45304942, 19984),
    (45304942, 45462729, 9037),
    (45462729, 45658886, 11158),
    (45658886, 45696578, 2118),
    (45696578, 45696579, 0),
    (45696579, 46015596, 18102),
    (46015596, 46371984, 20121),
    (46371984, 46375092, 178),
    (46375092, 46610510, 13355),
    (46610510, 46610511, 0),
    (46610511, 46737397, 7172),
    (46737397, 47102532, 20633),
    (47102532, 47299424, 11185),
    (47299424, 47470520, 9637),
    (47470520, 47542721, 4151),
    (47542721, 47542722, 0),
    (47542722, 47841383, 16807),
    (47841383, 48215143, 21073),
    (48215143, 48245413, 1663),
    (48245413, 48493576, 14049),
    (48493576, 48493577, 0),
    (48493577, 48591823, 5552),
    (48591823, 48971446, 21407),
    (48971446, 49210321, 13516),
    (49210321, 49354035, 8093),
    (49354035, 49463448, 6205),
    (49463448, 49463449, 0),
    (49463449, 49739613, 15647),
    (49739613, 50128203, 21958),
    (50128203, 50194529, 3702),
    (50194529, 50452717, 14555),
    (50452717, 50452718, 0),
    (50452718, 50519829, 3809),
    (50519829, 50914515, 22298),
    (50914515, 51198420, 15904),
    (51198420, 51312284, 6399),
    (51312284, 51461772, 8431),
    (51461772, 51461773, 0),
    (51461773, 51713161, 14166),
    (51713161, 52117170, 22819),
    (52117170, 52222388, 5902),
    (52222388, 52491008, 15069),
    (52491008, 52491009, 0),
    (52491009, 52524335, 1864),
    (52524335, 52934681, 23131),
    (52934681, 53266836, 18669),
    (53266836, 53348233, 4619),
    (53348233, 53540829, 10714),
    (53540829, 53540830, 0),
    (53540830, 53765016, 12586),
    (53765016, 54185055, 23581),
    (54185055, 54332174, 8219),
    (54332174, 54608375, 15469),
    (54608375, 54611646, 176),
    (54611646, 54611647, 0),
    (54611647, 55035002, 23740),
    (55035002, 55418818, 21542),
    (55418818, 55464962, 2583),
    (55464962, 55703879, 13410),
    (55703879, 55703880, 0),
    (55703880, 55898282, 10913),
    (55898282, 56334987, 24536),
    (56334987, 56527195, 10684)
  ]

private def publishedBins0 : List PrimeBin :=
  publishedGrid0.map (fun (a, b, c) => ⟨a, b, c⟩)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem publishedBins0_sound (bin : PrimeBin) (h : bin ∈ publishedBins0) : bin.Valid := by
  obtain ⟨⟨a, b, c⟩, hm, rfl⟩ := List.mem_map.mp h
  exact Prove2MeErdos1095.prime_interval_counts_7688952_56527195 a b c hm

private def publishedGrid1 : List (ℕ × ℕ × ℕ) :=
  [
    (56527195, 56775104, 14024),
    (56775104, 56817957, 2427),
    (56817957, 56817958, 0),
    (56817958, 57218659, 22370),
    (57218659, 57657739, 24620),
    (57657739, 57665679, 451),
    (57665679, 57954317, 16074),
    (57954317, 57954318, 0),
    (57954318, 58116192, 9050),
    (58116192, 58570224, 25425),
    (58570224, 58810894, 13500),
    (58810894, 59027803, 12085),
    (59027803, 59113404, 4774),
    (59113404, 59113405, 0),
    (59113405, 59488957, 20896),
    (59488957, 59953714, 25978),
    (59953714, 59987113, 1847),
    (59987113, 60295673, 17217),
    (60295673, 60295674, 0),
    (60295674, 60422102, 7122),
    (60422102, 60894149, 26397),
    (60894149, 61186856, 16264),
    (61186856, 61369884, 10135),
    (61369884, 61501587, 7382),
    (61501587, 61501588, 0),
    (61501588, 61849336, 19313),
    (61849336, 62332533, 26982),
    (62332533, 62410593, 4343),
    (62410593, 62731619, 17833),
    (62731619, 62731620, 0),
    (62731620, 62819505, 4934),
    (62819505, 63310282, 27311),
    (63310282, 63658805, 19410),
    (63658805, 63804893, 8192),
    (63804893, 63986252, 10111),
    (63986252, 63986253, 0),
    (63986253, 64303368, 17691),
    (64303368, 64805738, 27742),
    (64805738, 64931982, 7014),
    (64931982, 65265978, 18507),
    (65265978, 65265979, 0),
    (65265979, 65312032, 2606),
    (65312032, 65822282, 28330),
    (65822282, 66230622, 22793),
    (66230622, 66336518, 5943),
    (66336518, 66571298, 13034),
    (66571298, 66571299, 0),
    (66571299, 66854772, 15745),
    (66854772, 67108863, 14092),
    (67108863, 67108864, 0),
    (67108864, 67377074, 14897),
    (67377074, 67555234, 9940),
    (67555234, 67902724, 19274),
    (67902724, 67902725, 0),
    (67902725, 67903457, 44),
    (67903457, 68433952, 29372),
    (68433952, 68906340, 26147),
    (68906340, 68968592, 3409),
    (68968592, 69260779, 16135),
    (69260779, 69260780, 0),
    (69260780, 69507409, 13773),
    (69507409, 70050435, 30055),
    (70050435, 70284466, 12946),
    (70284466, 70597704, 17424),
    (70597704, 70645995, 2607),
    (70645995, 70645996, 0),
    (70645996, 71149248, 27838),
    (71149248, 71690156, 29970),
    (71690156, 71705101, 803),
    (71705101, 72058915, 19502),
    (72058915, 72058916, 0),
    (72058916, 72265297, 11527),
    (72265297, 72829869, 31159),
    (72829869, 73123959, 16267),
    (73123959, 73398852, 15151),
    (73398852, 73500094, 5537),
    (73500094, 73500095, 0),
    (73500095, 73972280, 26156),
    (73972280, 74550188, 31752),
    (74550188, 74586438, 1982),
    (74586438, 74970096, 21188),
    (74970096, 74970097, 1),
    (74970097, 75132611, 8930),
    (75132611, 75719584, 32464),
    (75719584, 76078168, 19847),
    (76078168, 76311143, 12774),
    (76311143, 76469498, 8704),
    (76469498, 76469499, 0),
    (76469499, 76907323, 24022),
    (76907323, 77508161, 33091),
    (77508161, 77599731, 5044),
    (77599731, 77998888, 21951),
    (77998888, 77998889, 1),
    (77998889, 78113693, 6328),
    (78113693, 78723956, 33465),
    (78723956, 79151726, 23554),
    (79151726, 79338986, 10222),
    (79338986, 79558866, 12113),
    (79558866, 79558867, 1),
    (79558867, 79958821, 21999),
    (79958821, 80583499, 34294),
    (80583499, 80734761, 8276),
    (80734761, 81150044, 23039),
    (81150044, 81150045, 0),
    (81150045, 81213057, 3453),
    (81213057, 81847534, 34804),
    (81847534, 82349457, 27507),
    (82349457, 82486967, 7537),
    (82486967, 82773045, 15674),
    (82773045, 82773046, 0),
    (82773046, 83131396, 19709),
    (83131396, 83780860, 35530),
    (83780860, 83996446, 11950),
    (83996446, 84428506, 23515),
    (84428506, 84428507, 1),
    (84428507, 84435397, 369),
    (84435397, 85095048, 36084),
    (85095048, 85676376, 31856),
    (85676376, 85759853, 4554),
    (85759853, 86117077, 19597),
    (86117077, 86117078, 0),
    (86117078, 86429851, 17063),
    (86429851, 87105084, 36973),
    (87105084, 87389904, 15550),
    (87389904, 87785592, 21542),
    (87785592, 87839419, 2958),
    (87839419, 87839420, 0),
    (87839420, 88471416, 34680),
    (88471416, 89137702, 36354),
    (89137702, 89162598, 1394),
    (89162598, 89596208, 23606),
    (89596208, 89596209, 0),
    (89596209, 89859180, 14259),
    (89859180, 90561204, 38429),
    (90561204, 90920457, 19591),
    (90920457, 91268713, 19043),
    (91268713, 91388133, 6533),
    (91388133, 91388134, 0),
    (91388134, 91981749, 32364),
    (91981749, 92700356, 39136),
    (92700356, 92738866, 2102),
    (92738866, 93215896, 25932),
    (93215896, 93215897, 1),
    (93215897, 93424577, 11387),
    (93424577, 94154456, 39763),
    (94154456, 94593645, 23871),
    (94593645, 94890037, 16244),
    (94890037, 95080214, 10387),
    (95080214, 95080215, 0),
    (95080215, 95631365, 30012),
    (95631365, 96378485, 40590),
    (96378485, 96485518, 5813),
    (96485518, 96981819, 27061),
    (96981819, 96981820, 0),
    (96981820, 97131441, 8139),
    (97131441, 97890280, 41301),
    (97890280, 98655047, 41601),
    (98655047, 98921456, 14302),
    (98921456, 98921457, 0),
    (98921457, 99425789, 27300),
    (99425789, 100202552, 42293),
    (100202552, 100899886, 37683),
    (100899886, 100899887, 0),
    (100899887, 100985384, 4693),
    (100985384, 101774332, 42813),
    (101774332, 102569443, 43295),
    (102569443, 102917884, 18886),
    (102917884, 102917885, 0),
    (102917885, 103370766, 24511),
    (103370766, 103999999, 34110)
  ]

private def publishedBins1 : List PrimeBin :=
  publishedGrid1.map (fun (a, b, c) => ⟨a, b, c⟩)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem publishedBins1_sound (bin : PrimeBin) (h : bin ∈ publishedBins1) : bin.Valid := by
  obtain ⟨⟨a, b, c⟩, hm, rfl⟩ := List.mem_map.mp h
  exact Prove2MeErdos1095.prime_interval_counts_56527195_103999999 a b c hm

private abbrev CertifiedPrimeBins := { bins : List PrimeBin // ∀ bin ∈ bins, bin.Valid }

private def certifiedPrimeBatches : List CertifiedPrimeBins := [
  ⟨countBins0, checkPrimeBins_sound countBins0_verified⟩,
  ⟨countBins1, checkPrimeBins_sound countBins1_verified⟩,
  ⟨countBins2, checkPrimeBins_sound countBins2_verified⟩,
  ⟨countBins3, checkPrimeBins_sound countBins3_verified⟩,
  ⟨countBins4, checkPrimeBins_sound countBins4_verified⟩,
  ⟨countBins5, checkPrimeBins_sound countBins5_verified⟩,
  ⟨countBins6, checkPrimeBins_sound countBins6_verified⟩,
  ⟨countBins7, checkPrimeBins_sound countBins7_verified⟩,
  ⟨countBins8, checkPrimeBins_sound countBins8_verified⟩,
  ⟨countBins9, checkPrimeBins_sound countBins9_verified⟩,
  ⟨countBins10, checkPrimeBins_sound countBins10_verified⟩,
  ⟨countBins11, checkPrimeBins_sound countBins11_verified⟩,
  ⟨countBins12, checkPrimeBins_sound countBins12_verified⟩,
  ⟨countBins13, checkPrimeBins_sound countBins13_verified⟩,
  ⟨countBins14, checkPrimeBins_sound countBins14_verified⟩,
  ⟨countBins15, checkPrimeBins_sound countBins15_verified⟩,
  ⟨countBins16, checkPrimeBins_sound countBins16_verified⟩,
  ⟨countBins17, checkPrimeBins_sound countBins17_verified⟩,
  ⟨countBins18, checkPrimeBins_sound countBins18_verified⟩,
  ⟨countBins19, checkPrimeBins_sound countBins19_verified⟩,
  ⟨countBins20, checkPrimeBins_sound countBins20_verified⟩,
  ⟨countBins21, checkPrimeBins_sound countBins21_verified⟩,
  ⟨countBins22, checkPrimeBins_sound countBins22_verified⟩,
  ⟨countBins23, checkPrimeBins_sound countBins23_verified⟩,
  ⟨countBins24, checkPrimeBins_sound countBins24_verified⟩,
  ⟨countBins25, checkPrimeBins_sound countBins25_verified⟩,
  ⟨countBins26, checkPrimeBins_sound countBins26_verified⟩,
  ⟨publishedBins0, publishedBins0_sound⟩,
  ⟨publishedBins1, publishedBins1_sound⟩]

private def allPrimeBins : List PrimeBin := certifiedPrimeBatches.flatMap Subtype.val

private lemma allPrimeBins_sound (bin : PrimeBin) (h : bin ∈ allPrimeBins) : bin.Valid := by
  change bin ∈ certifiedPrimeBatches.flatMap Subtype.val at h
  obtain ⟨batch, _, hbin⟩ := List.mem_flatMap.mp h
  exact batch.property bin hbin


namespace Erdos1095.Effective
private def packedRows0 : List BlockCertificate := [
  ⟨100001, 100501, 1388, 93751, 31, 6447⟩,
  ⟨100502, 101004, 1395, 94221, 31, 6447⟩,
  ⟨101005, 101510, 1402, 94693, 31, 6447⟩,
  ⟨101511, 102018, 1409, 95167, 31, 6447⟩,
  ⟨102019, 102529, 1416, 95643, 31, 6447⟩,
  ⟨102530, 103042, 1424, 96122, 31, 6447⟩,
  ⟨103043, 103558, 1431, 96603, 31, 6447⟩,
  ⟨103559, 104076, 1438, 97087, 31, 6447⟩,
  ⟨104077, 104597, 1445, 97573, 31, 6447⟩,
  ⟨104598, 105120, 1452, 98061, 31, 6447⟩,
  ⟨105121, 105646, 1460, 98551, 32, 6656⟩,
  ⟨105647, 106175, 1467, 99045, 32, 6656⟩,
  ⟨106176, 106706, 1474, 99540, 32, 6656⟩,
  ⟨106707, 107240, 1482, 100038, 32, 6656⟩,
  ⟨107241, 107777, 1489, 100539, 32, 6656⟩,
  ⟨107778, 108316, 1496, 101042, 32, 6656⟩,
  ⟨108317, 108858, 1504, 101548, 32, 6656⟩,
  ⟨108859, 109403, 1511, 102056, 32, 6656⟩,
  ⟨109404, 109951, 1519, 102567, 32, 6656⟩,
  ⟨109952, 110501, 1527, 103080, 32, 6656⟩,
  ⟨110502, 111054, 1534, 103596, 33, 6865⟩,
  ⟨111055, 111610, 1542, 104115, 33, 6865⟩,
  ⟨111611, 112169, 1550, 104636, 33, 6865⟩,
  ⟨112170, 112730, 1557, 105160, 33, 6865⟩,
  ⟨112731, 113294, 1565, 105686, 33, 6865⟩,
  ⟨113295, 113861, 1573, 106215, 33, 6865⟩,
  ⟨113862, 114431, 1581, 106746, 33, 6865⟩,
  ⟨114432, 115004, 1589, 107280, 33, 6865⟩,
  ⟨115005, 115580, 1597, 107818, 34, 7074⟩,
  ⟨115581, 116158, 1605, 108358, 34, 7074⟩,
  ⟨116159, 116739, 1613, 108900, 34, 7074⟩,
  ⟨116740, 117323, 1621, 109444, 33, 6865⟩,
  ⟨117324, 117910, 1629, 109992, 33, 6865⟩,
  ⟨117911, 118500, 1637, 110542, 34, 7074⟩,
  ⟨118501, 119093, 1645, 111095, 34, 7074⟩,
  ⟨119094, 119689, 1654, 111651, 34, 7074⟩,
  ⟨119690, 120288, 1662, 112210, 34, 7074⟩,
  ⟨120289, 120890, 1670, 112771, 34, 7074⟩,
  ⟨120891, 121495, 1679, 113336, 34, 7074⟩,
  ⟨121496, 122103, 1687, 113903, 35, 7283⟩,
  ⟨122104, 122714, 1695, 114473, 35, 7283⟩,
  ⟨122715, 123328, 1704, 115046, 35, 7283⟩,
  ⟨123329, 123945, 1712, 115621, 35, 7283⟩,
  ⟨123946, 124565, 1721, 116200, 35, 7283⟩,
  ⟨124566, 125188, 1730, 116781, 36, 7492⟩,
  ⟨125189, 125814, 1738, 117365, 36, 7492⟩,
  ⟨125815, 126444, 1747, 117952, 36, 7492⟩,
  ⟨126445, 127077, 1756, 118543, 36, 7492⟩,
  ⟨127078, 127713, 1764, 119136, 36, 7492⟩,
  ⟨127714, 128352, 1773, 119732, 36, 7492⟩,
  ⟨128353, 128994, 1782, 120331, 36, 7492⟩,
  ⟨128995, 129639, 1791, 120933, 36, 7492⟩,
  ⟨129640, 130288, 1800, 121538, 36, 7492⟩,
  ⟨130289, 130940, 1809, 122146, 36, 7492⟩,
  ⟨130941, 131595, 1818, 122758, 36, 7922⟩,
  ⟨131596, 132253, 1827, 123372, 37, 8143⟩,
  ⟨132254, 132915, 1836, 123989, 36, 7922⟩,
  ⟨132916, 133580, 1846, 124609, 37, 8143⟩,
  ⟨133581, 134248, 1855, 125233, 37, 8143⟩,
  ⟨134249, 134920, 1864, 125859, 37, 8143⟩,
  ⟨134921, 135595, 1873, 126489, 37, 8143⟩,
  ⟨135596, 136273, 1883, 127122, 38, 8364⟩,
  ⟨136274, 136955, 1892, 127757, 37, 8143⟩,
  ⟨136956, 137640, 1902, 128397, 38, 8364⟩,
  ⟨137641, 138329, 1911, 129039, 38, 8364⟩,
  ⟨138330, 139021, 1921, 129685, 37, 8143⟩,
  ⟨139022, 139717, 1930, 130334, 38, 8364⟩,
  ⟨139718, 140416, 1940, 130986, 38, 8364⟩,
  ⟨140417, 141119, 1950, 131641, 38, 8364⟩,
  ⟨141120, 141825, 1960, 132300, 39, 8585⟩,
  ⟨141826, 142535, 1969, 132962, 39, 8585⟩,
  ⟨142536, 143248, 1979, 133628, 39, 8585⟩,
  ⟨143249, 143965, 1989, 134296, 39, 8585⟩,
  ⟨143966, 144685, 1999, 134969, 40, 8806⟩,
  ⟨144686, 145409, 2009, 135644, 39, 8585⟩,
  ⟨145410, 146137, 2019, 136322, 39, 8585⟩,
  ⟨146138, 146868, 2029, 137005, 39, 8585⟩,
  ⟨146869, 147603, 2039, 137690, 39, 8585⟩,
  ⟨147604, 148342, 2050, 138379, 39, 8585⟩,
  ⟨148343, 149084, 2060, 139072, 40, 8806⟩,
  ⟨149085, 149830, 2070, 139768, 39, 8585⟩,
  ⟨149831, 150580, 2080, 140467, 40, 8806⟩,
  ⟨150581, 151333, 2091, 141170, 40, 8806⟩,
  ⟨151334, 152090, 2101, 141876, 39, 8585⟩,
  ⟨152091, 152851, 2112, 142586, 40, 8806⟩,
  ⟨152852, 153616, 2122, 143299, 40, 8806⟩,
  ⟨153617, 154385, 2133, 144016, 41, 9027⟩,
  ⟨154386, 155157, 2144, 144737, 41, 9027⟩,
  ⟨155158, 155933, 2154, 145461, 42, 9248⟩,
  ⟨155934, 156713, 2165, 146189, 41, 9027⟩,
  ⟨156714, 157497, 2176, 146920, 42, 9248⟩,
  ⟨157498, 158285, 2187, 147655, 42, 9248⟩,
  ⟨158286, 159077, 2198, 148394, 42, 9248⟩,
  ⟨159078, 159873, 2209, 149136, 42, 9248⟩,
  ⟨159874, 160673, 2220, 149882, 42, 9248⟩,
  ⟨160674, 161477, 2231, 150632, 42, 9248⟩,
  ⟨161478, 162285, 2242, 151386, 42, 9248⟩,
  ⟨162286, 163097, 2253, 152144, 42, 9248⟩,
  ⟨163098, 163913, 2265, 152905, 42, 9248⟩,
  ⟨163914, 164733, 2276, 153670, 42, 9248⟩]
private def packedRows100 : List BlockCertificate := [
  ⟨164734, 165557, 2287, 154439, 42, 9248⟩,
  ⟨165558, 166385, 2299, 155211, 42, 9248⟩,
  ⟨166386, 167217, 2310, 155987, 42, 9248⟩,
  ⟨167218, 168054, 2322, 156767, 43, 9469⟩,
  ⟨168055, 168895, 2334, 157552, 43, 9469⟩,
  ⟨168896, 169740, 2345, 158340, 43, 9469⟩,
  ⟨169741, 170589, 2357, 159133, 43, 9469⟩,
  ⟨170590, 171442, 2369, 159929, 43, 9469⟩,
  ⟨171443, 172300, 2381, 160728, 43, 9469⟩,
  ⟨172301, 173162, 2393, 161533, 43, 9469⟩,
  ⟨173163, 174028, 2405, 162341, 44, 9690⟩,
  ⟨174029, 174899, 2417, 163153, 43, 9469⟩,
  ⟨174900, 175774, 2429, 163969, 44, 9690⟩,
  ⟨175775, 176653, 2441, 164790, 44, 9690⟩,
  ⟨176654, 177537, 2453, 165614, 44, 9690⟩,
  ⟨177538, 178425, 2465, 166442, 45, 9911⟩,
  ⟨178426, 179318, 2478, 167275, 44, 9690⟩,
  ⟨179319, 180215, 2490, 168112, 45, 9911⟩,
  ⟨180216, 181117, 2503, 168953, 46, 10132⟩,
  ⟨181118, 182023, 2515, 169799, 46, 10132⟩,
  ⟨182024, 182934, 2528, 170648, 46, 10132⟩,
  ⟨182935, 183849, 2540, 171502, 46, 10132⟩,
  ⟨183850, 184769, 2553, 172360, 46, 10132⟩,
  ⟨184770, 185693, 2566, 173222, 46, 10132⟩,
  ⟨185694, 186622, 2579, 174089, 46, 10132⟩,
  ⟨186623, 187556, 2591, 174960, 47, 10353⟩,
  ⟨187557, 188494, 2604, 175835, 48, 10574⟩,
  ⟨188495, 189437, 2617, 176715, 47, 10353⟩,
  ⟨189438, 190385, 2631, 177599, 48, 10574⟩,
  ⟨190386, 191337, 2644, 178487, 48, 10574⟩,
  ⟨191338, 192294, 2657, 179380, 48, 10574⟩,
  ⟨192295, 193256, 2670, 180277, 48, 10574⟩,
  ⟨193257, 194223, 2684, 181179, 49, 10795⟩,
  ⟨194224, 195195, 2697, 182085, 49, 10795⟩,
  ⟨195196, 196171, 2711, 182997, 49, 10795⟩,
  ⟨196172, 197152, 2724, 183912, 49, 10795⟩,
  ⟨197153, 198138, 2738, 184831, 49, 10795⟩,
  ⟨198139, 199129, 2751, 185756, 49, 10795⟩,
  ⟨199130, 200125, 2765, 186685, 49, 10795⟩,
  ⟨200126, 201126, 2779, 187619, 49, 10795⟩,
  ⟨201127, 202132, 2793, 188557, 49, 10795⟩,
  ⟨202133, 203143, 2807, 189500, 49, 10795⟩,
  ⟨203144, 204159, 2821, 190448, 50, 11016⟩,
  ⟨204160, 205180, 2835, 191400, 50, 11016⟩,
  ⟨205181, 206206, 2849, 192358, 50, 11016⟩,
  ⟨206207, 207238, 2863, 193320, 50, 11016⟩,
  ⟨207239, 208275, 2878, 194287, 50, 11016⟩,
  ⟨208276, 209317, 2892, 195259, 50, 11016⟩,
  ⟨209318, 210364, 2907, 196236, 50, 11016⟩,
  ⟨210365, 211416, 2921, 197218, 51, 11237⟩,
  ⟨211417, 212474, 2936, 198204, 51, 11237⟩,
  ⟨212475, 213537, 2951, 199196, 51, 11237⟩,
  ⟨213538, 214605, 2965, 200192, 52, 11458⟩,
  ⟨214606, 215679, 2980, 201194, 52, 11458⟩,
  ⟨215680, 216758, 2995, 202200, 52, 11458⟩,
  ⟨216759, 217842, 3010, 203212, 53, 11679⟩,
  ⟨217843, 218932, 3025, 204228, 53, 11679⟩,
  ⟨218933, 220027, 3040, 205250, 53, 11679⟩,
  ⟨220028, 221128, 3055, 206277, 53, 11679⟩,
  ⟨221129, 222234, 3071, 207309, 54, 11900⟩,
  ⟨222235, 223346, 3086, 208346, 53, 11679⟩,
  ⟨223347, 224463, 3102, 209388, 53, 11679⟩,
  ⟨224464, 225586, 3117, 210435, 53, 11679⟩,
  ⟨225587, 226714, 3133, 211488, 53, 11679⟩,
  ⟨226715, 227848, 3148, 212546, 54, 11900⟩,
  ⟨227849, 228988, 3164, 213609, 54, 11900⟩,
  ⟨228989, 230133, 3180, 214678, 54, 11900⟩,
  ⟨230134, 231284, 3196, 215751, 55, 12121⟩,
  ⟨231285, 232441, 3212, 216830, 56, 12342⟩,
  ⟨232442, 233604, 3228, 217915, 56, 12342⟩,
  ⟨233605, 234773, 3244, 219005, 56, 12342⟩,
  ⟨234774, 235947, 3260, 220101, 56, 12342⟩,
  ⟨235948, 237127, 3277, 221202, 56, 12342⟩,
  ⟨237128, 238313, 3293, 222308, 56, 12342⟩,
  ⟨238314, 239505, 3309, 223420, 56, 12342⟩,
  ⟨239506, 240703, 3326, 224537, 56, 12342⟩,
  ⟨240704, 241907, 3343, 225660, 56, 12342⟩,
  ⟨241908, 243117, 3359, 226789, 57, 12563⟩,
  ⟨243118, 244333, 3376, 227924, 57, 12563⟩,
  ⟨244334, 245555, 3393, 229064, 57, 12563⟩,
  ⟨245556, 246783, 3410, 230209, 56, 12342⟩,
  ⟨246784, 248017, 3427, 231360, 56, 12342⟩,
  ⟨248018, 249258, 3444, 232517, 57, 12563⟩,
  ⟨249259, 250505, 3461, 233681, 58, 12784⟩,
  ⟨250506, 251758, 3479, 234850, 58, 12784⟩,
  ⟨251759, 253017, 3496, 236025, 59, 13005⟩,
  ⟨253018, 254283, 3514, 237205, 59, 13005⟩,
  ⟨254284, 255555, 3531, 238392, 59, 13005⟩,
  ⟨255556, 256833, 3549, 239584, 60, 13226⟩,
  ⟨256834, 258118, 3567, 240782, 60, 13226⟩,
  ⟨258119, 259409, 3584, 241987, 60, 13226⟩,
  ⟨259410, 260707, 3602, 243197, 60, 13226⟩,
  ⟨260708, 262011, 3620, 244414, 60, 13226⟩,
  ⟨262012, 263322, 3639, 245637, 60, 13944⟩,
  ⟨263323, 264639, 3657, 246866, 61, 14177⟩,
  ⟨264640, 265963, 3675, 248100, 60, 13944⟩,
  ⟨265964, 267293, 3693, 249342, 60, 13944⟩,
  ⟨267294, 268630, 3712, 250589, 61, 14177⟩,
  ⟨268631, 269974, 3730, 251842, 61, 14177⟩,
  ⟨269975, 271324, 3749, 253102, 61, 14177⟩]
private def packedRows200 : List BlockCertificate := [
  ⟨271325, 272681, 3768, 254368, 62, 14410⟩,
  ⟨272682, 274045, 3787, 255640, 62, 14410⟩,
  ⟨274046, 275416, 3806, 256919, 62, 14410⟩,
  ⟨275417, 276794, 3825, 258204, 63, 14643⟩,
  ⟨276795, 278178, 3844, 259496, 63, 14643⟩,
  ⟨278179, 279569, 3863, 260793, 63, 14643⟩,
  ⟨279570, 280967, 3882, 262097, 64, 14876⟩,
  ⟨280968, 282372, 3902, 263408, 65, 15109⟩,
  ⟨282373, 283784, 3921, 264725, 65, 15109⟩,
  ⟨283785, 285203, 3941, 266049, 65, 15109⟩,
  ⟨285204, 286630, 3961, 267379, 65, 15109⟩,
  ⟨286631, 288064, 3980, 268717, 65, 15109⟩,
  ⟨288065, 289505, 4000, 270061, 65, 15109⟩,
  ⟨289506, 290953, 4020, 271412, 65, 15109⟩,
  ⟨290954, 292408, 4041, 272770, 65, 15109⟩,
  ⟨292409, 293871, 4061, 274134, 65, 15109⟩,
  ⟨293872, 295341, 4081, 275505, 66, 15342⟩,
  ⟨295342, 296818, 4101, 276884, 65, 15109⟩,
  ⟨296819, 298303, 4122, 278268, 66, 15342⟩,
  ⟨298304, 299795, 4143, 279660, 66, 15342⟩,
  ⟨299796, 301294, 4163, 281059, 66, 15342⟩,
  ⟨301295, 302801, 4184, 282465, 66, 15342⟩,
  ⟨302802, 304316, 4205, 283877, 66, 15342⟩,
  ⟨304317, 305838, 4226, 285298, 66, 15342⟩,
  ⟨305839, 307368, 4247, 286725, 67, 15575⟩,
  ⟨307369, 308905, 4269, 288159, 68, 15808⟩,
  ⟨308906, 310450, 4290, 289600, 68, 15808⟩,
  ⟨310451, 312003, 4311, 291048, 68, 15808⟩,
  ⟨312004, 313564, 4333, 292504, 68, 15808⟩,
  ⟨313565, 315132, 4355, 293968, 69, 16041⟩,
  ⟨315133, 316708, 4376, 295438, 69, 16041⟩,
  ⟨316709, 318292, 4398, 296915, 70, 16274⟩,
  ⟨318293, 319884, 4420, 298400, 70, 16274⟩,
  ⟨319885, 321484, 4442, 299893, 72, 16740⟩,
  ⟨321485, 323092, 4465, 301393, 72, 16740⟩,
  ⟨323093, 324708, 4487, 302900, 73, 16973⟩,
  ⟨324709, 326332, 4509, 304415, 72, 16740⟩,
  ⟨326333, 327964, 4532, 305938, 72, 16740⟩,
  ⟨327965, 329604, 4555, 307468, 72, 16740⟩,
  ⟨329605, 331253, 4577, 309005, 73, 16973⟩,
  ⟨331254, 332910, 4600, 310551, 74, 17206⟩,
  ⟨332911, 334575, 4623, 312105, 75, 17439⟩,
  ⟨334576, 336248, 4646, 313665, 75, 17439⟩,
  ⟨336249, 337930, 4670, 315234, 75, 17439⟩,
  ⟨337931, 339620, 4693, 316811, 75, 17439⟩,
  ⟨339621, 341319, 4716, 318395, 75, 17439⟩,
  ⟨341320, 343026, 4740, 319988, 75, 17439⟩,
  ⟨343027, 344742, 4764, 321588, 75, 17439⟩,
  ⟨344743, 346466, 4788, 323197, 75, 17439⟩,
  ⟨346467, 348199, 4812, 324813, 76, 17672⟩,
  ⟨348200, 349941, 4836, 326438, 76, 17672⟩,
  ⟨349942, 351691, 4860, 328071, 75, 17439⟩,
  ⟨351692, 353450, 4884, 329712, 76, 17672⟩,
  ⟨353451, 355218, 4909, 331361, 76, 17672⟩,
  ⟨355219, 356995, 4933, 333018, 77, 17905⟩,
  ⟨356996, 358780, 4958, 334684, 77, 17905⟩,
  ⟨358781, 360574, 4983, 336358, 78, 18138⟩,
  ⟨360575, 362377, 5007, 338040, 78, 18138⟩,
  ⟨362378, 364189, 5033, 339730, 78, 18138⟩,
  ⟨364190, 366010, 5058, 341429, 79, 18371⟩,
  ⟨366011, 367841, 5083, 343136, 79, 18371⟩,
  ⟨367842, 369681, 5108, 344852, 79, 18371⟩,
  ⟨369682, 371530, 5134, 346577, 79, 18371⟩,
  ⟨371531, 373388, 5160, 348311, 80, 18604⟩,
  ⟨373389, 375255, 5185, 350053, 80, 18604⟩,
  ⟨375256, 377132, 5211, 351803, 80, 18604⟩,
  ⟨377133, 379018, 5237, 353563, 80, 18604⟩,
  ⟨379019, 380914, 5264, 355331, 80, 18604⟩,
  ⟨380915, 382819, 5290, 357108, 81, 18837⟩,
  ⟨382820, 384734, 5316, 358894, 81, 18837⟩,
  ⟨384735, 386658, 5343, 360690, 82, 19070⟩,
  ⟨386659, 388592, 5370, 362493, 82, 19070⟩,
  ⟨388593, 390535, 5397, 364306, 82, 19070⟩,
  ⟨390536, 392488, 5424, 366128, 82, 19070⟩,
  ⟨392489, 394451, 5451, 367959, 82, 19070⟩,
  ⟨394452, 396424, 5478, 369799, 84, 19536⟩,
  ⟨396425, 398407, 5505, 371649, 84, 19536⟩,
  ⟨398408, 400400, 5533, 373508, 85, 19769⟩,
  ⟨400401, 402403, 5561, 375376, 85, 19769⟩,
  ⟨402404, 404416, 5588, 377254, 85, 19769⟩,
  ⟨404417, 406439, 5616, 379141, 86, 20002⟩,
  ⟨406440, 408472, 5645, 381038, 86, 20002⟩,
  ⟨408473, 410515, 5673, 382944, 87, 20235⟩,
  ⟨410516, 412568, 5701, 384859, 87, 20235⟩,
  ⟨412569, 414631, 5730, 386784, 87, 20235⟩,
  ⟨414632, 416705, 5758, 388718, 88, 20468⟩,
  ⟨416706, 418789, 5787, 390662, 88, 20468⟩,
  ⟨418790, 420883, 5816, 392616, 88, 20468⟩,
  ⟨420884, 422988, 5845, 394579, 87, 20235⟩,
  ⟨422989, 425103, 5874, 396553, 88, 20468⟩,
  ⟨425104, 427229, 5904, 398535, 88, 20468⟩,
  ⟨427230, 429366, 5933, 400529, 89, 20701⟩,
  ⟨429367, 431513, 5963, 402532, 89, 20701⟩,
  ⟨431514, 433671, 5993, 404545, 90, 20934⟩,
  ⟨433672, 435840, 6023, 406568, 91, 21167⟩,
  ⟨435841, 438020, 6053, 408601, 92, 21400⟩,
  ⟨438021, 440211, 6083, 410645, 92, 21400⟩,
  ⟨440212, 442413, 6114, 412699, 92, 21400⟩,
  ⟨442414, 444626, 6144, 414764, 93, 21633⟩,
  ⟨444627, 446850, 6175, 416838, 94, 21866⟩]
private def packedRows300 : List BlockCertificate := [
  ⟨446851, 449085, 6206, 418923, 94, 21866⟩,
  ⟨449086, 451331, 6237, 421019, 94, 21866⟩,
  ⟨451332, 453588, 6268, 423124, 95, 22099⟩,
  ⟨453589, 455856, 6299, 425240, 95, 22099⟩,
  ⟨455857, 458136, 6331, 427366, 96, 22332⟩,
  ⟨458137, 460427, 6363, 429504, 97, 22565⟩,
  ⟨460428, 462730, 6394, 431652, 96, 22332⟩,
  ⟨462731, 465044, 6426, 433811, 95, 22099⟩,
  ⟨465045, 467370, 6458, 435980, 95, 22099⟩,
  ⟨467371, 469707, 6491, 438161, 96, 22332⟩,
  ⟨469708, 472056, 6523, 440352, 96, 22332⟩,
  ⟨472057, 474417, 6556, 442554, 97, 22565⟩,
  ⟨474418, 476790, 6589, 444767, 96, 22332⟩,
  ⟨476791, 479174, 6622, 446992, 97, 22565⟩,
  ⟨479175, 481570, 6655, 449227, 98, 22798⟩,
  ⟨481571, 483978, 6688, 451473, 98, 22798⟩,
  ⟨483979, 486398, 6721, 453731, 99, 23031⟩,
  ⟨486399, 488830, 6755, 456000, 99, 23031⟩,
  ⟨488831, 491275, 6789, 458280, 100, 23264⟩,
  ⟨491276, 493732, 6823, 460572, 101, 23497⟩,
  ⟨493733, 496201, 6857, 462875, 102, 23730⟩,
  ⟨496202, 498683, 6891, 465190, 102, 23730⟩,
  ⟨498684, 501177, 6926, 467517, 104, 24196⟩,
  ⟨501178, 503683, 6960, 469855, 103, 23963⟩,
  ⟨503684, 506202, 6995, 472204, 103, 23963⟩,
  ⟨506203, 508734, 7030, 474566, 104, 24196⟩,
  ⟨508735, 511278, 7065, 476940, 103, 23963⟩,
  ⟨511279, 513835, 7101, 479325, 104, 24196⟩,
  ⟨513836, 516405, 7136, 481722, 104, 24196⟩,
  ⟨516406, 518988, 7172, 484131, 104, 24196⟩,
  ⟨518989, 521583, 7208, 486553, 107, 24895⟩,
  ⟨521584, 524191, 7244, 488985, 106, 24662⟩,
  ⟨524192, 526812, 7280, 491430, 106, 25932⟩,
  ⟨526813, 529447, 7316, 493888, 108, 26422⟩,
  ⟨529448, 532095, 7353, 496358, 107, 26177⟩,
  ⟨532096, 534756, 7390, 498840, 108, 26422⟩,
  ⟨534757, 537430, 7427, 501335, 107, 26177⟩,
  ⟨537431, 540118, 7464, 503842, 109, 26667⟩,
  ⟨540119, 542819, 7501, 506362, 109, 26667⟩,
  ⟨542820, 545534, 7539, 508894, 110, 26912⟩,
  ⟨545535, 548262, 7576, 511440, 110, 26912⟩,
  ⟨548263, 551004, 7614, 513997, 111, 27157⟩,
  ⟨551005, 553760, 7652, 516568, 112, 27402⟩,
  ⟨553761, 556529, 7691, 519151, 111, 27157⟩,
  ⟨556530, 559312, 7729, 521747, 111, 27157⟩,
  ⟨559313, 562109, 7768, 524356, 111, 27157⟩,
  ⟨562110, 564920, 7807, 526979, 111, 27157⟩,
  ⟨564921, 567745, 7846, 529614, 112, 27402⟩,
  ⟨567746, 570584, 7885, 532262, 112, 27402⟩,
  ⟨570585, 573437, 7924, 534924, 113, 27647⟩,
  ⟨573438, 576305, 7964, 537599, 113, 27647⟩,
  ⟨576306, 579187, 8004, 540287, 114, 27892⟩,
  ⟨579188, 582083, 8044, 542989, 115, 28137⟩,
  ⟨582084, 584994, 8084, 545704, 116, 28382⟩,
  ⟨584995, 587919, 8124, 548433, 116, 28382⟩,
  ⟨587920, 590859, 8165, 551175, 117, 28627⟩,
  ⟨590860, 593814, 8206, 553932, 117, 28627⟩,
  ⟨593815, 596784, 8247, 556702, 118, 28872⟩,
  ⟨596785, 599768, 8288, 559486, 119, 29117⟩,
  ⟨599769, 602767, 8330, 562284, 120, 29362⟩,
  ⟨602768, 605781, 8371, 565095, 121, 29607⟩,
  ⟨605782, 608810, 8413, 567921, 122, 29852⟩,
  ⟨608811, 611855, 8455, 570761, 121, 29607⟩,
  ⟨611856, 614915, 8498, 573615, 122, 29852⟩,
  ⟨614916, 617990, 8540, 576484, 123, 30097⟩,
  ⟨617991, 621080, 8583, 579367, 123, 30097⟩,
  ⟨621081, 624186, 8626, 582264, 123, 30097⟩,
  ⟨624187, 627307, 8669, 585176, 124, 30342⟩,
  ⟨627308, 630444, 8712, 588102, 123, 30097⟩,
  ⟨630445, 633597, 8756, 591043, 125, 30587⟩,
  ⟨633598, 636765, 8799, 593999, 125, 30587⟩,
  ⟨636766, 639949, 8843, 596969, 125, 30587⟩,
  ⟨639950, 643149, 8888, 599954, 126, 30832⟩,
  ⟨643150, 646365, 8932, 602954, 126, 30832⟩,
  ⟨646366, 649597, 8977, 605969, 127, 31077⟩,
  ⟨649598, 652845, 9022, 608999, 127, 31077⟩,
  ⟨652846, 656110, 9067, 612044, 127, 31077⟩,
  ⟨656111, 659391, 9112, 615105, 128, 31322⟩,
  ⟨659392, 662688, 9158, 618180, 127, 31077⟩,
  ⟨662689, 666002, 9204, 621271, 128, 31322⟩,
  ⟨666003, 669333, 9250, 624378, 129, 31567⟩,
  ⟨669334, 672680, 9296, 627501, 129, 31567⟩,
  ⟨672681, 676044, 9342, 630639, 131, 32057⟩,
  ⟨676045, 679425, 9389, 633793, 131, 32057⟩,
  ⟨679426, 682823, 9436, 636962, 131, 32057⟩,
  ⟨682824, 686238, 9483, 640148, 133, 32547⟩,
  ⟨686239, 689670, 9531, 643350, 135, 33037⟩,
  ⟨689671, 693119, 9578, 646567, 135, 33037⟩,
  ⟨693120, 696585, 9626, 649800, 135, 33037⟩,
  ⟨696586, 700068, 9674, 653050, 136, 33282⟩,
  ⟨700069, 703569, 9723, 656315, 136, 33282⟩,
  ⟨703570, 707087, 9771, 659597, 137, 33527⟩,
  ⟨707088, 710623, 9820, 662895, 138, 33772⟩,
  ⟨710624, 714177, 9869, 666210, 138, 33772⟩,
  ⟨714178, 717748, 9919, 669542, 140, 34262⟩,
  ⟨717749, 721337, 9968, 672890, 140, 34262⟩,
  ⟨721338, 724944, 10018, 676255, 140, 34262⟩,
  ⟨724945, 728569, 10068, 679636, 142, 34752⟩,
  ⟨728570, 732212, 10119, 683035, 142, 34752⟩,
  ⟨732213, 735874, 10169, 686450, 142, 34752⟩]
private def packedRows400 : List BlockCertificate := [
  ⟨735875, 739554, 10220, 689883, 143, 34997⟩,
  ⟨739555, 743252, 10271, 693333, 144, 35242⟩,
  ⟨743253, 746969, 10322, 696800, 144, 35242⟩,
  ⟨746970, 750704, 10374, 700285, 145, 35487⟩,
  ⟨750705, 754458, 10426, 703786, 146, 35732⟩,
  ⟨754459, 758231, 10478, 707306, 146, 35732⟩,
  ⟨758232, 762023, 10531, 710843, 146, 35732⟩,
  ⟨762024, 765834, 10583, 714398, 147, 35977⟩,
  ⟨765835, 769664, 10636, 717971, 148, 36222⟩,
  ⟨769665, 773513, 10689, 721561, 148, 36222⟩,
  ⟨773514, 777381, 10743, 725170, 148, 36222⟩,
  ⟨777382, 781268, 10796, 728796, 149, 36467⟩,
  ⟨781269, 785175, 10850, 732440, 149, 36467⟩,
  ⟨785176, 789101, 10905, 736103, 150, 36712⟩,
  ⟨789102, 793047, 10959, 739784, 151, 36957⟩,
  ⟨793048, 797013, 11014, 743483, 152, 37202⟩,
  ⟨797014, 800999, 11069, 747201, 155, 37937⟩,
  ⟨801000, 805005, 11125, 750938, 156, 38182⟩,
  ⟨805006, 809031, 11180, 754694, 155, 37937⟩,
  ⟨809032, 813077, 11236, 758468, 157, 38427⟩,
  ⟨813078, 817143, 11292, 762261, 157, 38427⟩,
  ⟨817144, 821229, 11349, 766073, 157, 38427⟩,
  ⟨821230, 825336, 11405, 769904, 158, 38672⟩,
  ⟨825337, 829463, 11463, 773754, 158, 38672⟩,
  ⟨829464, 833611, 11520, 777623, 159, 38917⟩,
  ⟨833612, 837780, 11577, 781512, 160, 39162⟩,
  ⟨837781, 841969, 11635, 785420, 160, 39162⟩,
  ⟨841970, 846179, 11694, 789347, 161, 39407⟩,
  ⟨846180, 850410, 11752, 793294, 162, 39652⟩,
  ⟨850411, 854663, 11811, 797261, 162, 39652⟩,
  ⟨854664, 858937, 11870, 801248, 162, 39652⟩,
  ⟨858938, 863232, 11929, 805255, 163, 39897⟩,
  ⟨863233, 867549, 11989, 809281, 164, 40142⟩,
  ⟨867550, 871887, 12049, 813329, 165, 40387⟩,
  ⟨871888, 876247, 12109, 817395, 166, 40632⟩,
  ⟨876248, 880629, 12170, 821483, 166, 40632⟩,
  ⟨880630, 885033, 12230, 825591, 166, 40632⟩,
  ⟨885034, 889459, 12292, 829720, 167, 40877⟩,
  ⟨889460, 893907, 12353, 833869, 167, 40877⟩,
  ⟨893908, 898377, 12415, 838039, 169, 41367⟩,
  ⟨898378, 902869, 12477, 842230, 170, 41612⟩,
  ⟨902870, 907384, 12539, 846441, 171, 41857⟩,
  ⟨907385, 911921, 12602, 850674, 171, 41857⟩,
  ⟨911922, 916481, 12665, 854927, 173, 42347⟩,
  ⟨916482, 921064, 12728, 859202, 174, 42592⟩,
  ⟨921065, 925670, 12792, 863499, 174, 42592⟩,
  ⟨925671, 930299, 12856, 867817, 174, 42592⟩,
  ⟨930300, 934951, 12920, 872157, 175, 42837⟩,
  ⟨934952, 939626, 12985, 876518, 175, 42837⟩,
  ⟨939627, 944325, 13050, 880901, 176, 43082⟩,
  ⟨944326, 949047, 13115, 885306, 177, 43327⟩,
  ⟨949048, 953793, 13181, 889733, 177, 43327⟩,
  ⟨953794, 958562, 13247, 894182, 178, 43572⟩,
  ⟨958563, 963355, 13313, 898653, 179, 43817⟩,
  ⟨963356, 968172, 13379, 903147, 181, 44307⟩,
  ⟨968173, 973013, 13446, 907663, 181, 44307⟩,
  ⟨973014, 977879, 13514, 912201, 181, 44307⟩,
  ⟨977880, 982769, 13581, 916763, 183, 44797⟩,
  ⟨982770, 987683, 13649, 921347, 183, 44797⟩,
  ⟨987684, 992622, 13717, 925954, 182, 44552⟩,
  ⟨992623, 997586, 13786, 930585, 183, 44797⟩,
  ⟨997587, 1002574, 13855, 935238, 184, 45042⟩,
  ⟨1002575, 1007587, 13924, 939915, 185, 45287⟩,
  ⟨1007588, 1012625, 13994, 944614, 185, 45287⟩,
  ⟨1012626, 1017689, 14064, 949337, 188, 46022⟩,
  ⟨1017690, 1022778, 14134, 954085, 189, 46267⟩,
  ⟨1022779, 1027892, 14205, 958856, 190, 46512⟩,
  ⟨1027893, 1033032, 14276, 963650, 191, 46757⟩,
  ⟨1033033, 1038198, 14347, 968469, 191, 46757⟩,
  ⟨1038199, 1043389, 14419, 973312, 192, 47002⟩,
  ⟨1043390, 1048606, 14491, 978179, 193, 49561⟩,
  ⟨1048607, 1053850, 14563, 983070, 195, 50075⟩,
  ⟨1053851, 1059120, 14636, 987986, 197, 50589⟩,
  ⟨1059121, 1064416, 14710, 992926, 197, 50589⟩,
  ⟨1064417, 1069739, 14783, 997891, 197, 50589⟩,
  ⟨1069740, 1075088, 14857, 1002882, 198, 50846⟩,
  ⟨1075089, 1080464, 14931, 1007896, 198, 50846⟩,
  ⟨1080465, 1085867, 15006, 1012936, 198, 50846⟩,
  ⟨1085868, 1091297, 15081, 1018002, 199, 51103⟩,
  ⟨1091298, 1096754, 15156, 1023092, 199, 51103⟩,
  ⟨1096755, 1102238, 15232, 1028208, 200, 51360⟩,
  ⟨1102239, 1107750, 15308, 1033350, 202, 51874⟩,
  ⟨1107751, 1113289, 15385, 1038517, 202, 51874⟩,
  ⟨1113290, 1118856, 15462, 1043710, 204, 52388⟩,
  ⟨1118857, 1124451, 15539, 1048929, 205, 52645⟩,
  ⟨1124452, 1130074, 15617, 1054174, 207, 53159⟩,
  ⟨1130075, 1135725, 15695, 1059446, 208, 53416⟩,
  ⟨1135726, 1141404, 15773, 1064744, 209, 53673⟩,
  ⟨1141405, 1147112, 15852, 1070068, 210, 53930⟩,
  ⟨1147113, 1152848, 15932, 1075419, 212, 54444⟩,
  ⟨1152849, 1158613, 16011, 1080796, 212, 54444⟩,
  ⟨1158614, 1164407, 16091, 1086201, 214, 54958⟩,
  ⟨1164408, 1170230, 16172, 1091633, 215, 55215⟩,
  ⟨1170231, 1176082, 16253, 1097092, 215, 55215⟩,
  ⟨1176083, 1181963, 16334, 1102578, 216, 55472⟩,
  ⟨1181964, 1187873, 16416, 1108092, 217, 55729⟩,
  ⟨1187874, 1193813, 16498, 1113632, 217, 55729⟩,
  ⟨1193814, 1199783, 16580, 1119201, 219, 56243⟩,
  ⟨1199784, 1205782, 16663, 1124798, 220, 56500⟩,
  ⟨1205783, 1211811, 16746, 1130422, 222, 57014⟩]
private def packedRows500 : List BlockCertificate := [
  ⟨1211812, 1217871, 16830, 1136074, 222, 57014⟩,
  ⟨1217872, 1223961, 16914, 1141755, 224, 57528⟩,
  ⟨1223962, 1230081, 16999, 1147465, 225, 57785⟩,
  ⟨1230082, 1236232, 17084, 1153202, 227, 58299⟩,
  ⟨1236233, 1242414, 17169, 1158969, 226, 58042⟩,
  ⟨1242415, 1248627, 17255, 1164765, 226, 58042⟩,
  ⟨1248628, 1254871, 17342, 1170589, 227, 58299⟩,
  ⟨1254872, 1261146, 17428, 1176443, 229, 58813⟩,
  ⟨1261147, 1267452, 17515, 1182326, 229, 58813⟩,
  ⟨1267453, 1273790, 17603, 1188238, 229, 58813⟩,
  ⟨1273791, 1280159, 17691, 1194180, 229, 58813⟩,
  ⟨1280160, 1286560, 17780, 1200150, 231, 59327⟩,
  ⟨1286561, 1292993, 17868, 1206151, 233, 59841⟩,
  ⟨1292994, 1299458, 17958, 1212182, 234, 60098⟩,
  ⟨1299459, 1305956, 18048, 1218243, 234, 60098⟩,
  ⟨1305957, 1312486, 18138, 1224335, 236, 60612⟩,
  ⟨1312487, 1319049, 18228, 1230457, 237, 60869⟩,
  ⟨1319050, 1325645, 18320, 1236610, 241, 61897⟩,
  ⟨1325646, 1332274, 18411, 1242794, 241, 61897⟩,
  ⟨1332275, 1338936, 18503, 1249008, 241, 61897⟩,
  ⟨1338937, 1345631, 18596, 1255254, 242, 62154⟩,
  ⟨1345632, 1352360, 18689, 1261530, 243, 62411⟩,
  ⟨1352361, 1359122, 18782, 1267839, 243, 62411⟩,
  ⟨1359123, 1365918, 18876, 1274178, 244, 62668⟩,
  ⟨1365919, 1372748, 18971, 1280550, 246, 63182⟩,
  ⟨1372749, 1379612, 19065, 1286953, 247, 63439⟩,
  ⟨1379613, 1386511, 19161, 1293388, 247, 63439⟩,
  ⟨1386512, 1393444, 19257, 1299855, 249, 63953⟩,
  ⟨1393445, 1400412, 19353, 1306355, 251, 64467⟩,
  ⟨1400413, 1407415, 19450, 1312888, 251, 64467⟩,
  ⟨1407416, 1414453, 19547, 1319453, 253, 64981⟩,
  ⟨1414454, 1421526, 19645, 1326051, 254, 65238⟩,
  ⟨1421527, 1428634, 19743, 1332682, 255, 65495⟩,
  ⟨1428635, 1435778, 19842, 1339346, 257, 66009⟩,
  ⟨1435779, 1442957, 19941, 1346043, 257, 66009⟩,
  ⟨1442958, 1450172, 20041, 1352774, 260, 66780⟩,
  ⟨1450173, 1457423, 20141, 1359538, 261, 67037⟩,
  ⟨1457424, 1464711, 20242, 1366335, 263, 67551⟩,
  ⟨1464712, 1472035, 20343, 1373168, 264, 67808⟩,
  ⟨1472036, 1479396, 20444, 1380034, 264, 67808⟩,
  ⟨1479397, 1486793, 20547, 1386935, 265, 68065⟩,
  ⟨1486794, 1494227, 20649, 1393870, 268, 68836⟩,
  ⟨1494228, 1501699, 20753, 1400839, 267, 68579⟩,
  ⟨1501700, 1509208, 20856, 1407844, 269, 69093⟩,
  ⟨1509209, 1516755, 20961, 1414884, 271, 69607⟩,
  ⟨1516756, 1524339, 21066, 1421959, 275, 70635⟩,
  ⟨1524340, 1531961, 21171, 1429069, 275, 70635⟩,
  ⟨1531962, 1539621, 21277, 1436215, 275, 70635⟩,
  ⟨1539622, 1547320, 21383, 1443396, 276, 70892⟩,
  ⟨1547321, 1555057, 21490, 1450614, 277, 71149⟩,
  ⟨1555058, 1562833, 21598, 1457867, 279, 71663⟩,
  ⟨1562834, 1570648, 21706, 1465157, 279, 71663⟩,
  ⟨1570649, 1578502, 21814, 1472484, 281, 72177⟩,
  ⟨1578503, 1586395, 21923, 1479847, 282, 72434⟩,
  ⟨1586396, 1594327, 22033, 1487247, 283, 72691⟩,
  ⟨1594328, 1602299, 22143, 1494683, 282, 72434⟩,
  ⟨1602300, 1610311, 22254, 1502157, 285, 73205⟩,
  ⟨1610312, 1618363, 22365, 1509668, 284, 72948⟩,
  ⟨1618364, 1626455, 22477, 1517217, 285, 73205⟩,
  ⟨1626456, 1634588, 22589, 1524803, 287, 73719⟩,
  ⟨1634589, 1642761, 22702, 1532428, 289, 74233⟩,
  ⟨1642762, 1650975, 22816, 1540090, 291, 74747⟩,
  ⟨1650976, 1659230, 22930, 1547790, 292, 75004⟩,
  ⟨1659231, 1667527, 23044, 1555530, 293, 75261⟩,
  ⟨1667528, 1675865, 23160, 1563308, 295, 75775⟩,
  ⟨1675866, 1684245, 23275, 1571125, 296, 76032⟩,
  ⟨1684246, 1692667, 23392, 1578981, 298, 76546⟩,
  ⟨1692668, 1701131, 23509, 1586877, 300, 77060⟩,
  ⟨1701132, 1709637, 23626, 1594812, 302, 77574⟩,
  ⟨1709638, 1718186, 23744, 1602786, 303, 77831⟩,
  ⟨1718187, 1726777, 23863, 1610801, 304, 78088⟩,
  ⟨1726778, 1735411, 23983, 1618855, 305, 78345⟩,
  ⟨1735412, 1744089, 24102, 1626949, 307, 78859⟩,
  ⟨1744090, 1752810, 24223, 1635085, 306, 78602⟩,
  ⟨1752811, 1761575, 24344, 1643261, 310, 79630⟩,
  ⟨1761576, 1770383, 24466, 1651478, 311, 79887⟩,
  ⟨1770384, 1779235, 24588, 1659735, 312, 80144⟩,
  ⟨1779236, 1788132, 24711, 1668034, 313, 80401⟩,
  ⟨1788133, 1797073, 24835, 1676375, 315, 80915⟩,
  ⟨1797074, 1806059, 24959, 1684757, 316, 81172⟩,
  ⟨1806060, 1815090, 25084, 1693182, 317, 81429⟩,
  ⟨1815091, 1824166, 25209, 1701648, 318, 81686⟩,
  ⟨1824167, 1833287, 25335, 1710157, 319, 81943⟩,
  ⟨1833288, 1842454, 25462, 1718708, 321, 82457⟩,
  ⟨1842455, 1851667, 25589, 1727302, 323, 82971⟩,
  ⟨1851668, 1860926, 25717, 1735939, 325, 83485⟩,
  ⟨1860927, 1870231, 25846, 1744620, 328, 84256⟩,
  ⟨1870232, 1879583, 25975, 1753343, 327, 83999⟩,
  ⟨1879584, 1888981, 26105, 1762110, 331, 85027⟩,
  ⟨1888982, 1898426, 26235, 1770921, 334, 85798⟩,
  ⟨1898427, 1907919, 26367, 1779776, 334, 85798⟩,
  ⟨1907920, 1917459, 26498, 1788675, 336, 86312⟩,
  ⟨1917460, 1927047, 26631, 1797619, 339, 87083⟩,
  ⟨1927048, 1936683, 26764, 1806608, 339, 87083⟩,
  ⟨1936684, 1946367, 26898, 1815642, 340, 87340⟩,
  ⟨1946368, 1956099, 27032, 1824720, 343, 88111⟩,
  ⟨1956100, 1965880, 27168, 1833844, 342, 87854⟩,
  ⟨1965881, 1975710, 27303, 1843014, 346, 88882⟩,
  ⟨1975711, 1985589, 27440, 1852230, 347, 89139⟩,
  ⟨1985590, 1995517, 27577, 1861491, 348, 89396⟩]
private def packedRows600 : List BlockCertificate := [
  ⟨1995518, 2005495, 27715, 1870799, 349, 89653⟩,
  ⟨2005496, 2015523, 27854, 1880153, 351, 90167⟩,
  ⟨2015524, 2025601, 27993, 1889554, 351, 90167⟩,
  ⟨2025602, 2035730, 28133, 1899002, 354, 90938⟩,
  ⟨2035731, 2045909, 28274, 1908498, 356, 91452⟩,
  ⟨2045910, 2056139, 28415, 1918041, 356, 91452⟩,
  ⟨2056140, 2066420, 28557, 1927632, 358, 91966⟩,
  ⟨2066421, 2076753, 28700, 1937270, 359, 92223⟩,
  ⟨2076754, 2087137, 28843, 1946957, 360, 92480⟩,
  ⟨2087138, 2097573, 28988, 1956692, 362, 97336⟩,
  ⟨2097574, 2108061, 29132, 1966476, 364, 97874⟩,
  ⟨2108062, 2118602, 29278, 1976309, 369, 99219⟩,
  ⟨2118603, 2129196, 29425, 1986191, 370, 99488⟩,
  ⟨2129197, 2139842, 29572, 1996123, 371, 99757⟩,
  ⟨2139843, 2150542, 29720, 2006103, 372, 100026⟩,
  ⟨2150543, 2161295, 29868, 2016135, 372, 100026⟩,
  ⟨2161296, 2172102, 30018, 2026215, 374, 100564⟩,
  ⟨2172103, 2182963, 30168, 2036347, 376, 101102⟩,
  ⟨2182964, 2193878, 30318, 2046529, 377, 101371⟩,
  ⟨2193879, 2204848, 30470, 2056762, 380, 102178⟩,
  ⟨2204849, 2215873, 30622, 2067046, 381, 102447⟩,
  ⟨2215874, 2226953, 30776, 2077382, 384, 103254⟩,
  ⟨2226954, 2238088, 30929, 2087770, 385, 103523⟩,
  ⟨2238089, 2249279, 31084, 2098209, 388, 104330⟩,
  ⟨2249280, 2260526, 31240, 2108700, 388, 104330⟩,
  ⟨2260527, 2271829, 31396, 2119245, 391, 105137⟩,
  ⟨2271830, 2283189, 31553, 2129841, 392, 105406⟩,
  ⟨2283190, 2294605, 31710, 2140491, 394, 105944⟩,
  ⟨2294606, 2306079, 31869, 2151194, 397, 106751⟩,
  ⟨2306080, 2317610, 32028, 2161950, 396, 106482⟩,
  ⟨2317611, 2329199, 32189, 2172761, 398, 107020⟩,
  ⟨2329200, 2340846, 32350, 2183625, 401, 107827⟩,
  ⟨2340847, 2352551, 32511, 2194545, 401, 107827⟩,
  ⟨2352552, 2364314, 32674, 2205518, 405, 108903⟩,
  ⟨2364315, 2376136, 32837, 2216546, 407, 109441⟩,
  ⟨2376137, 2388017, 33001, 2227629, 408, 109710⟩,
  ⟨2388018, 2399958, 33166, 2238767, 410, 110248⟩,
  ⟨2399959, 2411958, 33332, 2249962, 413, 111055⟩,
  ⟨2411959, 2424018, 33499, 2261212, 412, 110786⟩,
  ⟨2424019, 2436139, 33666, 2272518, 413, 111055⟩,
  ⟨2436140, 2448320, 33835, 2283882, 416, 111862⟩,
  ⟨2448321, 2460562, 34004, 2295301, 418, 112400⟩,
  ⟨2460563, 2472865, 34174, 2306778, 420, 112938⟩,
  ⟨2472866, 2485230, 34345, 2318312, 422, 113476⟩,
  ⟨2485231, 2497657, 34517, 2329905, 424, 114014⟩,
  ⟨2497658, 2510146, 34689, 2341555, 428, 115090⟩,
  ⟨2510147, 2522697, 34863, 2353263, 430, 115628⟩,
  ⟨2522698, 2535311, 35037, 2365030, 431, 115897⟩,
  ⟨2535312, 2547988, 35212, 2376855, 434, 116704⟩,
  ⟨2547989, 2560728, 35388, 2388740, 434, 116704⟩,
  ⟨2560729, 2573532, 35565, 2400684, 436, 117242⟩,
  ⟨2573533, 2586400, 35743, 2412688, 440, 118318⟩,
  ⟨2586401, 2599333, 35922, 2424751, 441, 118587⟩,
  ⟨2599334, 2612330, 36101, 2436876, 445, 119663⟩,
  ⟨2612331, 2625392, 36282, 2449061, 446, 119932⟩,
  ⟨2625393, 2638519, 36463, 2461306, 447, 120201⟩,
  ⟨2638520, 2651712, 36646, 2473613, 450, 121008⟩,
  ⟨2651713, 2664971, 36829, 2485981, 453, 121815⟩,
  ⟨2664972, 2678296, 37013, 2498412, 455, 122353⟩,
  ⟨2678297, 2691688, 37198, 2510904, 458, 123160⟩,
  ⟨2691689, 2705147, 37384, 2523459, 459, 123429⟩,
  ⟨2705148, 2718673, 37571, 2536077, 461, 123967⟩,
  ⟨2718674, 2732267, 37759, 2548757, 465, 125043⟩,
  ⟨2732268, 2745929, 37948, 2561502, 466, 125312⟩,
  ⟨2745930, 2759659, 38137, 2574310, 469, 126119⟩,
  ⟨2759660, 2773458, 38328, 2587182, 468, 125850⟩,
  ⟨2773459, 2787326, 38520, 2600118, 470, 126388⟩,
  ⟨2787327, 2801263, 38712, 2613120, 475, 127733⟩,
  ⟨2801264, 2815270, 38906, 2626185, 476, 128002⟩,
  ⟨2815271, 2829347, 39100, 2639317, 479, 128809⟩,
  ⟨2829348, 2843494, 39296, 2652514, 480, 129078⟩,
  ⟨2843495, 2857712, 39492, 2665777, 481, 129347⟩,
  ⟨2857713, 2872001, 39690, 2679106, 486, 130692⟩,
  ⟨2872002, 2886362, 39888, 2692502, 488, 131230⟩,
  ⟨2886363, 2900794, 40088, 2705966, 488, 131230⟩,
  ⟨2900795, 2915298, 40288, 2719496, 489, 131499⟩,
  ⟨2915299, 2929875, 40490, 2733093, 493, 132575⟩,
  ⟨2929876, 2944525, 40692, 2746759, 496, 133382⟩,
  ⟨2944526, 2959248, 40896, 2760494, 500, 134458⟩,
  ⟨2959249, 2974045, 41100, 2774296, 501, 134727⟩,
  ⟨2974046, 2988916, 41306, 2788169, 503, 135265⟩,
  ⟨2988917, 3003861, 41512, 2802110, 507, 136341⟩,
  ⟨3003862, 3018881, 41720, 2816121, 506, 136072⟩,
  ⟨3018882, 3033976, 41928, 2830202, 508, 136610⟩,
  ⟨3033977, 3049146, 42138, 2844354, 508, 136610⟩,
  ⟨3049147, 3064392, 42349, 2858576, 511, 137417⟩,
  ⟨3064393, 3079714, 42561, 2872869, 514, 138224⟩,
  ⟨3079715, 3095113, 42773, 2887233, 517, 139031⟩,
  ⟨3095114, 3110589, 42987, 2901670, 519, 139569⟩,
  ⟨3110590, 3126142, 43202, 2916179, 523, 140645⟩,
  ⟨3126143, 3141773, 43418, 2930760, 524, 140914⟩,
  ⟨3141774, 3157482, 43635, 2945414, 527, 141721⟩,
  ⟨3157483, 3173270, 43853, 2960141, 532, 143066⟩,
  ⟨3173271, 3189137, 44073, 2974942, 533, 143335⟩,
  ⟨3189138, 3205083, 44293, 2989817, 535, 143873⟩,
  ⟨3205084, 3221109, 44515, 3004767, 538, 144680⟩,
  ⟨3221110, 3237215, 44737, 3019791, 540, 145218⟩,
  ⟨3237216, 3253402, 44961, 3034890, 544, 146294⟩,
  ⟨3253403, 3269670, 45186, 3050066, 549, 147639⟩,
  ⟨3269671, 3286019, 45412, 3065317, 553, 148715⟩]
private def packedRows700 : List BlockCertificate := [
  ⟨3286020, 3302450, 45639, 3080644, 554, 148984⟩,
  ⟨3302451, 3318963, 45867, 3096048, 555, 149253⟩,
  ⟨3318964, 3335558, 46096, 3111529, 558, 150060⟩,
  ⟨3335559, 3352236, 46327, 3127087, 562, 151136⟩,
  ⟨3352237, 3368998, 46558, 3142723, 564, 151674⟩,
  ⟨3368999, 3385843, 46791, 3158437, 565, 151943⟩,
  ⟨3385844, 3402773, 47025, 3174229, 569, 153019⟩,
  ⟨3402774, 3419787, 47260, 3190101, 570, 153288⟩,
  ⟨3419788, 3436886, 47497, 3206052, 572, 153826⟩,
  ⟨3436887, 3454071, 47734, 3222082, 574, 154364⟩,
  ⟨3454072, 3471342, 47973, 3238193, 574, 154364⟩,
  ⟨3471343, 3488699, 48213, 3254385, 578, 155440⟩,
  ⟨3488700, 3506143, 48454, 3270657, 581, 156247⟩,
  ⟨3506144, 3523674, 48696, 3287010, 582, 156516⟩,
  ⟨3523675, 3541293, 48939, 3303446, 586, 157592⟩,
  ⟨3541294, 3559000, 49184, 3319964, 588, 158130⟩,
  ⟨3559001, 3576796, 49430, 3336564, 590, 158668⟩,
  ⟨3576797, 3594680, 49677, 3353248, 593, 159475⟩,
  ⟨3594681, 3612654, 49926, 3370014, 595, 160013⟩,
  ⟨3612655, 3630718, 50175, 3386865, 598, 160820⟩,
  ⟨3630719, 3648872, 50426, 3403800, 601, 161627⟩,
  ⟨3648873, 3667117, 50678, 3420819, 601, 161627⟩,
  ⟨3667118, 3685453, 50932, 3437924, 602, 161896⟩,
  ⟨3685454, 3703881, 51186, 3455114, 606, 162972⟩,
  ⟨3703882, 3722401, 51442, 3472390, 610, 164048⟩,
  ⟨3722402, 3741014, 51700, 3489752, 616, 165662⟩,
  ⟨3741015, 3759720, 51958, 3507202, 620, 166738⟩,
  ⟨3759721, 3778519, 52218, 3524739, 622, 167276⟩,
  ⟨3778520, 3797412, 52479, 3542363, 629, 169159⟩,
  ⟨3797413, 3816400, 52741, 3560075, 631, 169697⟩,
  ⟨3816401, 3835483, 53005, 3577876, 635, 170773⟩,
  ⟨3835484, 3854661, 53270, 3595767, 638, 171580⟩,
  ⟨3854662, 3873935, 53536, 3613746, 637, 171311⟩,
  ⟨3873936, 3893305, 53804, 3631815, 639, 171849⟩,
  ⟨3893306, 3912772, 54073, 3649975, 646, 173732⟩,
  ⟨3912773, 3932336, 54344, 3668225, 649, 174539⟩,
  ⟨3932337, 3951998, 54615, 3686566, 651, 175077⟩,
  ⟨3951999, 3971758, 54888, 3705000, 654, 175884⟩,
  ⟨3971759, 3991617, 55163, 3723525, 656, 176422⟩,
  ⟨3991618, 4000000, 55439, 3742142, 607, 163241⟩,
  ⟨4000001, 4080001, 55555, 3750001, 912, 245286⟩,
  ⟨4080002, 4161602, 56666, 3825002, 940, 252818⟩,
  ⟨4161603, 4244835, 57800, 3901503, 961, 269997⟩,
  ⟨4244836, 4329732, 58956, 3979534, 984, 276460⟩,
  ⟨4329733, 4416327, 60135, 4059125, 998, 280394⟩,
  ⟨4416328, 4504654, 61337, 4140308, 1020, 286576⟩,
  ⟨4504655, 4594748, 62564, 4223115, 1039, 291915⟩,
  ⟨4594749, 4686643, 63815, 4307578, 1061, 298097⟩,
  ⟨4686644, 4780376, 65092, 4393729, 1086, 305122⟩,
  ⟨4780377, 4875984, 66394, 4481604, 1098, 308494⟩,
  ⟨4875985, 4973504, 67722, 4571236, 1124, 315800⟩,
  ⟨4973505, 5072975, 69076, 4662661, 1145, 321701⟩,
  ⟨5072976, 5174435, 70458, 4755915, 1171, 329007⟩,
  ⟨5174436, 5277924, 71867, 4851034, 1189, 334065⟩,
  ⟨5277925, 5383483, 73304, 4948055, 1212, 340528⟩,
  ⟨5383484, 5491153, 74770, 5047017, 1230, 345586⟩,
  ⟨5491154, 5600977, 76266, 5147957, 1253, 352049⟩,
  ⟨5600978, 5712997, 77791, 5250917, 1272, 357388⟩,
  ⟨5712998, 5827257, 79347, 5355936, 1294, 363570⟩,
  ⟨5827258, 5943803, 80934, 5463055, 1316, 369752⟩,
  ⟨5943804, 6062680, 82552, 5572317, 1344, 377620⟩,
  ⟨6062681, 6183934, 84203, 5683764, 1380, 387736⟩,
  ⟨6183935, 6307613, 85887, 5797440, 1401, 393637⟩,
  ⟨6307614, 6433766, 87605, 5913389, 1432, 402348⟩,
  ⟨6433767, 6562442, 89357, 6031657, 1447, 406563⟩,
  ⟨6562443, 6693691, 91145, 6152291, 1482, 416398⟩,
  ⟨6693692, 6827565, 92967, 6275337, 1504, 422580⟩,
  ⟨6827566, 6964117, 94827, 6400844, 1535, 431291⟩,
  ⟨6964118, 7103400, 96723, 6528861, 1566, 440002⟩,
  ⟨7103401, 7245469, 98658, 6659439, 1598, 448994⟩,
  ⟨7245470, 7390379, 100631, 6792629, 1629, 457705⟩,
  ⟨7390380, 7538187, 102644, 6928482, 1654, 464730⟩,
  ⟨7538188, 7688951, 104697, 7067052, 1685, 473441⟩,
  ⟨7688952, 7842731, 106791, 7208393, 1713, 481309⟩,
  ⟨7842732, 7999586, 108926, 7352562, 1752, 492268⟩,
  ⟨7999587, 8159578, 111105, 7499613, 1777, 499293⟩,
  ⟨8159579, 8322770, 113327, 7649606, 1815, 509971⟩,
  ⟨8322771, 8489226, 115594, 7802598, 1845, 540539⟩,
  ⟨8489227, 8659011, 117905, 7958651, 1872, 548450⟩,
  ⟨8659012, 8832192, 120264, 8117824, 1910, 559584⟩,
  ⟨8832193, 9008836, 122669, 8280181, 1946, 570132⟩,
  ⟨9008837, 9189013, 125122, 8445785, 1995, 584489⟩,
  ⟨9189014, 9372794, 127625, 8614701, 2021, 592107⟩,
  ⟨9372795, 9560250, 130177, 8786996, 2062, 604120⟩,
  ⟨9560251, 9751456, 132781, 8962736, 2098, 614668⟩,
  ⟨9751457, 9946486, 135436, 9141991, 2150, 629904⟩,
  ⟨9946487, 10145416, 138145, 9324832, 2176, 637522⟩,
  ⟨10145417, 10348325, 140908, 9511329, 2226, 652172⟩,
  ⟨10348326, 10555292, 143726, 9701556, 2255, 660669⟩,
  ⟨10555293, 10766398, 146601, 9895588, 2303, 674733⟩,
  ⟨10766399, 10981726, 149533, 10093500, 2347, 687625⟩,
  ⟨10981727, 11201361, 152523, 10295370, 2395, 701689⟩,
  ⟨11201362, 11425389, 155574, 10501277, 2440, 714874⟩,
  ⟨11425390, 11653897, 158685, 10711304, 2477, 725715⟩,
  ⟨11653898, 11886975, 161859, 10925530, 2535, 742709⟩,
  ⟨11886976, 12124715, 165096, 11144040, 2576, 754722⟩,
  ⟨12124716, 12367210, 168398, 11366922, 2636, 772302⟩,
  ⟨12367211, 12614555, 171766, 11594261, 2674, 783436⟩,
  ⟨12614556, 12866847, 175202, 11826147, 2732, 800430⟩,
  ⟨12866848, 13124184, 178706, 12062670, 2774, 812736⟩]
private def packedRows800 : List BlockCertificate := [
  ⟨13124185, 13386668, 182280, 12303924, 2831, 829437⟩,
  ⟨13386669, 13654402, 185925, 12550003, 2874, 842036⟩,
  ⟨13654403, 13927491, 189644, 12801003, 2920, 855514⟩,
  ⟨13927492, 14206041, 193437, 13057024, 2983, 873973⟩,
  ⟨14206042, 14490162, 197306, 13318165, 3037, 889795⟩,
  ⟨14490163, 14779966, 201252, 13584528, 3112, 911770⟩,
  ⟨14779967, 15075566, 205277, 13856220, 3156, 924662⟩,
  ⟨15075567, 15377078, 209382, 14133345, 3229, 946051⟩,
  ⟨15377079, 15684620, 213570, 14416012, 3270, 958064⟩,
  ⟨15684621, 15998313, 217841, 14704333, 3349, 981211⟩,
  ⟨15998314, 16318280, 222198, 14998420, 3399, 995861⟩,
  ⟨16318281, 16644646, 226642, 15298389, 3471, 1016957⟩,
  ⟨16644647, 16977539, 231175, 15604357, 3526, 1075382⟩,
  ⟨16977540, 17317090, 235799, 15916444, 3580, 1091852⟩,
  ⟨17317091, 17663432, 240515, 16234773, 3650, 1113202⟩,
  ⟨17663433, 18016701, 245325, 16559469, 3726, 1136382⟩,
  ⟨18016702, 18377036, 250231, 16890659, 3818, 1164442⟩,
  ⟨18377037, 18744577, 255236, 17228473, 3881, 1183657⟩,
  ⟨18744578, 19119469, 260341, 17573042, 3955, 1206227⟩,
  ⟨19119470, 19501859, 265548, 17924504, 4019, 1225747⟩,
  ⟨19501860, 19891897, 270859, 18282994, 4108, 1252892⟩,
  ⟨19891898, 20289735, 276276, 18648655, 4168, 1271192⟩,
  ⟨20289736, 20695530, 281801, 19021628, 4259, 1298947⟩,
  ⟨20695531, 21109441, 287437, 19402061, 4327, 1319687⟩,
  ⟨21109442, 21531630, 293186, 19790102, 4413, 1345917⟩,
  ⟨21531631, 21962263, 299050, 20185905, 4485, 1367877⟩,
  ⟨21962264, 22401509, 305031, 20589623, 4580, 1396852⟩,
  ⟨22401510, 22849540, 311132, 21001416, 4673, 1425217⟩,
  ⟨22849541, 23306531, 317354, 21421445, 4752, 1449312⟩,
  ⟨23306532, 23772662, 323701, 21849874, 4856, 1481032⟩,
  ⟨23772663, 24248116, 330175, 22286872, 4933, 1504517⟩,
  ⟨24248117, 24733079, 336779, 22732610, 5047, 1539287⟩,
  ⟨24733080, 25227741, 343515, 23187263, 5120, 1561552⟩,
  ⟨25227742, 25732296, 350385, 23651009, 5229, 1594797⟩,
  ⟨25732297, 26246942, 357393, 24124029, 5314, 1620722⟩,
  ⟨26246943, 26771881, 364540, 24606510, 5411, 1650307⟩,
  ⟨26771882, 27307319, 371831, 25098640, 5508, 1679892⟩,
  ⟨27307320, 27853466, 379268, 25600613, 5620, 1714052⟩,
  ⟨27853467, 28410536, 386853, 26112626, 5735, 1749127⟩,
  ⟨28410537, 28978747, 394590, 26634879, 5830, 1778102⟩,
  ⟨28978748, 29558322, 402482, 27167577, 5958, 1817142⟩,
  ⟨29558323, 30149489, 410532, 27710928, 6051, 1845507⟩,
  ⟨30149490, 30752479, 418742, 28265147, 6196, 1889732⟩,
  ⟨30752480, 31367529, 427117, 28830450, 6289, 1918097⟩,
  ⟨31367530, 31994880, 435660, 29407060, 6427, 1960187⟩,
  ⟨31994881, 32634778, 444373, 29995201, 6523, 1989467⟩,
  ⟨32634779, 33287474, 453260, 30595106, 6644, 2026372⟩,
  ⟨33287475, 33953224, 462326, 31207008, 6768, 2145406⟩,
  ⟨33953225, 34632289, 471572, 31831149, 6870, 2177740⟩,
  ⟨34632290, 35324935, 481004, 32467772, 7003, 2219901⟩,
  ⟨35324936, 36031434, 490624, 33117128, 7116, 2255722⟩,
  ⟨36031435, 36752063, 500436, 33779471, 7298, 2313416⟩,
  ⟨36752064, 37487105, 510445, 34455060, 7427, 2354309⟩,
  ⟨37487106, 38236848, 520654, 35144162, 7609, 2412003⟩,
  ⟨38236849, 39001585, 531067, 35847046, 7712, 2444654⟩,
  ⟨39001586, 39781617, 541688, 36563987, 7885, 2499495⟩,
  ⟨39781618, 40577250, 552522, 37295267, 8018, 2541656⟩,
  ⟨40577251, 41388796, 563572, 38041173, 8184, 2594278⟩,
  ⟨41388797, 42216572, 574844, 38801998, 8318, 2636756⟩,
  ⟨42216573, 43060904, 586341, 39578038, 8459, 2681453⟩,
  ⟨43060905, 43922123, 598068, 40369599, 8624, 2733758⟩,
  ⟨43922124, 44800566, 610029, 41176992, 8773, 2780991⟩,
  ⟨44800567, 45696578, 622230, 42000532, 8986, 2848512⟩,
  ⟨45696579, 46610510, 634674, 42840543, 9122, 2891624⟩,
  ⟨46610511, 47542721, 647368, 43697355, 9350, 2963900⟩,
  ⟨47542722, 48493576, 660315, 44571302, 9487, 3007329⟩,
  ⟨48493577, 49463448, 673521, 45462729, 9675, 3066925⟩,
  ⟨49463449, 50452717, 686992, 46371984, 9820, 3112890⟩,
  ⟨50452718, 51461772, 700732, 47299424, 10017, 3175339⟩,
  ⟨51461773, 52491008, 714746, 48245413, 10207, 3235569⟩,
  ⟨52491009, 53540829, 729041, 49210321, 10401, 3297067⟩,
  ⟨53540830, 54611646, 743622, 50194529, 10605, 3361735⟩,
  ⟨54611647, 55703879, 758495, 51198420, 10789, 3420063⟩,
  ⟨55703880, 56817957, 773665, 52222388, 11024, 3494558⟩,
  ⟨56817958, 57954317, 789138, 53266836, 11197, 3549399⟩,
  ⟨57954318, 59113404, 804921, 54332174, 11471, 3636257⟩,
  ⟨59113405, 60295673, 821019, 55418818, 11639, 3689513⟩,
  ⟨60295674, 61501587, 837439, 56527195, 11897, 3771299⟩,
  ⟨61501588, 62731619, 854188, 57657739, 12063, 3823921⟩,
  ⟨62731620, 63986252, 871272, 58810894, 12304, 3900318⟩,
  ⟨63986253, 65265978, 888697, 59987113, 12530, 3971960⟩,
  ⟨65265979, 66571298, 906471, 61186856, 12757, 4043919⟩,
  ⟨66571299, 67902724, 924601, 62410593, 13020, 4283528⟩,
  ⟨67902725, 69260779, 943093, 63658805, 13200, 4342748⟩,
  ⟨69260780, 70645995, 961955, 64931982, 13500, 4441448⟩,
  ⟨70645996, 72058915, 981194, 66230622, 13712, 4511196⟩,
  ⟨72058916, 73500094, 1000818, 67555234, 14085, 4633913⟩,
  ⟨73500095, 74970096, 1020834, 68906340, 14289, 4701029⟩,
  ⟨74970097, 76469498, 1041251, 70284466, 14612, 4807296⟩,
  ⟨76469499, 77998888, 1062076, 71690156, 14825, 4877373⟩,
  ⟨77998889, 79558866, 1083317, 73123959, 15124, 4975744⟩,
  ⟨79558867, 81150044, 1104984, 74586438, 15388, 5062600⟩,
  ⟨81150045, 82773045, 1127083, 76078168, 15667, 5154391⟩,
  ⟨82773046, 84428506, 1149625, 77599731, 15987, 5259671⟩,
  ⟨84428507, 86117077, 1172618, 79151726, 16282, 5356726⟩,
  ⟨86117078, 87839419, 1196070, 80734761, 16652, 5478456⟩,
  ⟨87839420, 89596208, 1219991, 82349457, 16897, 5559061⟩,
  ⟨89596209, 91388133, 1244391, 83996446, 17284, 5686384⟩,
  ⟨91388134, 93215896, 1269279, 85676376, 17546, 5772582⟩,
  ⟨93215897, 95080214, 1294665, 87389904, 17944, 5903524⟩]
private def packedRows900 : List BlockCertificate := [
  ⟨95080215, 96981819, 1320558, 89137702, 18210, 5991038⟩,
  ⟨96981820, 98921456, 1346969, 90920457, 18596, 6118032⟩,
  ⟨98921457, 100899886, 1373909, 92738866, 18980, 6244368⟩,
  ⟨100899887, 102917884, 1401387, 94593645, 19403, 6383535⟩,
  ⟨102917885, 103999999, 1429415, 96485518, 16403, 5396535⟩]
private def packedRows : List BlockCertificate :=
  packedRows0 ++
  packedRows100 ++
  packedRows200 ++
  packedRows300 ++
  packedRows400 ++
  packedRows500 ++
  packedRows600 ++
  packedRows700 ++
  packedRows800 ++
  packedRows900
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
private theorem packedRowsVerified : checkKernelWide allPrimeBins 100001 104000000 packedRows = true := by
  decide +kernel
end Erdos1095.Effective

namespace Erdos1095.Effective
private lemma certified_kernel_sieve (k : ℕ) (hk : 100001 ≤ k) (hmax : k < 104000000) :
    ∃ n : ℕ, k + 1 < n ∧ n < Nat.lcmUpto k ∧ ∀ p : ℕ, p.Prime → p ∣ n.choose k → k < p :=
  checkKernelWide_sound allPrimeBins_sound packedRowsVerified hk hmax
end Erdos1095.Effective

theorem solution (k : ℕ) (hlo : 100001 ≤ k) (hhi : k < 104000000) :
    ∃ n : ℕ, k + 1 < n ∧ n < Nat.lcmUpto k ∧
      ∀ p : ℕ, p.Prime → p ∣ n.choose k → k < p :=
  Erdos1095.Effective.certified_kernel_sieve k hlo hhi

#print axioms solution
