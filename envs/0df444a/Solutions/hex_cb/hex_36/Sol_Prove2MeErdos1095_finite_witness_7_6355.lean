-- Prove2me | solution 1 for Prove2MeErdos1095.finite_witness_7_6355
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T19:57:47.145862+00:00
-- url     : https://prove2.me/submissions/3e537034-a746-4255-b85e-6f37c301308b

import Mathlib

set_option linter.all false
set_option Elab.async false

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



namespace Erdos1095.Effective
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

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
example : (progressionBits 3 24 1000000 >>> 2999988) = 585 := by decide +kernel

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

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
example : bitCount (progressionBits 3 24 1000000) 3000000 22 24 = 1000000 := by decide +kernel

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

private def witnessIndices0 : List ℕ := [0, 1, 2, 4, 5, 7, 8, 10, 13, 14, 17, 19, 20, 22, 25, 28, 29, 32, 34, 35, 38, 40, 43, 47, 49, 50, 52, 53, 55, 62, 64, 67, 68, 73, 74, 77, 80, 82, 85, 88, 89, 94, 95, 97, 98, 104, 110, 112, 113, 115, 118, 119, 124, 127, 130, 133, 134, 137, 139, 140, 145, 152, 154, 155, 157, 164, 167, 172, 173, 175, 178, 182, 185, 188, 190, 193, 197, 199, 203, 208, 209, 214, 215, 218, 220, 223, 227, 229, 230, 232, 238, 242, 244, 248, 250, 253, 259, 260, 269, 272, 277, 280, 283, 284, 287, 292, 295, 298, 299, 302, 305, 307, 308, 314, 319, 320, 322, 325, 328, 329, 335, 337, 340, 344, 349, 353, 358, 362, 365, 368, 370, 374, 377, 379, 383, 385, 392, 397, 403, 404, 409, 410, 412, 413, 418, 425, 427, 428, 430, 437]
private def witnessIndices150 : List ℕ := [439, 440, 442, 452, 454, 458, 463, 467, 469, 472, 475, 482, 484, 487, 490, 494, 497, 503, 505, 508, 509, 514, 515, 518, 523, 524, 529, 530, 533, 542, 544, 545, 547, 550, 553, 557, 560, 563, 574, 575, 580, 584, 589, 592, 595, 599, 605, 607, 610, 613, 614, 617, 623, 628, 637, 638, 640, 643, 644, 647, 649, 650, 652, 658, 659, 662, 679, 682, 685, 689, 698, 703, 710, 712, 713, 715, 718, 722, 724, 725, 728, 734, 739, 740, 742, 743, 745, 748, 754, 760, 764, 770, 773, 775, 778, 782, 784, 788, 790, 797, 799, 802, 803, 805, 808, 809, 812, 817, 827, 830, 832, 833, 845, 847, 848, 853, 859, 860, 865, 869, 872, 875, 878, 887, 890, 892, 893, 899, 904, 910, 914, 922, 929, 932, 934, 935, 937, 938, 943, 949, 952, 955, 964, 965, 973, 974, 985, 988, 992, 995]
private def witnessIndices300 : List ℕ := [997, 998, 1000, 1004, 1007, 1012, 1013, 1018, 1025, 1030, 1033, 1039, 1040, 1042, 1043, 1048, 1054, 1055, 1063, 1064, 1067, 1069, 1070, 1075, 1079, 1088, 1100, 1102, 1105, 1109, 1117, 1118, 1120, 1124, 1132, 1133, 1135, 1139, 1142, 1145, 1147, 1153, 1154, 1165, 1168, 1169, 1172, 1174, 1177, 1184, 1187, 1189, 1190, 1193, 1195, 1198, 1204, 1207, 1210, 1217, 1219, 1222, 1228, 1232, 1235, 1237, 1250, 1259, 1264, 1268, 1270, 1273, 1274, 1277, 1288, 1294, 1295, 1303, 1307, 1309, 1315, 1322, 1327, 1328, 1330, 1334, 1337, 1340, 1342, 1343, 1345, 1348, 1352, 1354, 1355, 1358, 1363, 1364, 1369, 1373, 1375, 1382, 1387, 1393, 1394, 1397, 1399, 1400, 1408, 1415, 1417, 1420, 1424, 1427, 1429, 1438, 1442, 1447, 1450, 1453, 1457, 1462, 1468, 1475, 1477, 1480, 1483, 1484, 1498, 1499, 1504, 1508, 1510, 1517, 1519, 1523, 1529, 1532, 1538, 1540, 1543, 1553, 1558, 1559, 1567, 1580, 1582, 1583, 1589, 1592]
private def witnessIndices450 : List ℕ := [1594, 1600, 1603, 1607, 1609, 1613, 1624, 1625, 1627, 1628, 1634, 1648, 1649, 1652, 1655, 1658, 1660, 1663, 1664, 1670, 1672, 1678, 1679, 1684, 1685, 1693, 1694, 1702, 1705, 1715, 1723, 1727, 1729, 1730, 1732, 1733, 1744, 1748, 1754, 1757, 1762, 1763, 1765, 1768, 1769, 1772, 1777, 1778, 1784, 1789, 1790, 1795, 1802, 1805, 1807, 1810, 1814, 1817, 1820, 1828, 1834, 1835, 1837, 1844, 1847, 1849, 1853, 1858, 1862, 1865, 1868, 1879, 1882, 1883, 1888, 1895, 1897, 1900, 1909, 1910, 1915, 1922, 1924, 1925, 1930, 1937, 1939, 1943, 1952, 1954, 1957, 1958, 1960, 1963, 1964, 1970, 1972, 1982, 1993, 1999, 2000, 2002, 2005, 2008, 2009, 2012, 2023, 2024, 2027, 2035, 2038, 2044, 2045, 2048, 2054, 2062, 2063, 2065, 2068, 2075, 2077, 2078, 2087, 2099, 2104, 2107, 2108, 2113, 2114, 2119, 2120, 2125, 2128, 2129, 2134, 2135, 2140, 2143, 2147, 2162, 2167, 2168, 2173, 2177, 2180, 2185, 2194, 2197, 2203, 2209]
private def witnessIndices600 : List ℕ := [2210, 2219, 2222, 2224, 2227, 2230, 2239, 2240, 2245, 2252, 2255, 2257, 2258, 2260, 2272, 2273, 2279, 2282, 2290, 2294, 2297, 2300, 2309, 2317, 2318, 2320, 2323, 2324, 2327, 2330, 2335, 2338, 2344, 2350, 2359, 2360, 2363, 2365, 2374, 2378, 2390, 2392, 2393, 2395, 2398, 2399, 2405, 2407, 2414, 2429, 2434, 2437, 2443, 2450, 2453, 2458, 2464, 2465, 2467, 2470, 2474, 2477, 2482, 2483, 2485, 2492, 2495, 2498, 2500, 2503, 2504, 2509, 2510, 2518, 2524, 2528, 2537, 2539, 2542, 2548, 2549, 2552, 2555, 2558, 2572, 2575, 2582, 2584, 2588, 2593, 2597, 2603, 2612, 2614, 2615, 2617, 2629, 2635, 2638, 2639, 2647, 2650, 2653, 2660, 2665, 2672, 2674, 2689, 2692, 2695, 2698, 2702, 2705, 2707, 2708, 2714, 2717, 2719, 2720, 2723, 2734, 2737, 2738, 2740, 2749, 2750, 2752, 2758, 2759, 2762, 2764, 2777, 2780, 2783, 2785, 2789, 2794, 2810, 2818, 2819, 2822, 2824, 2825, 2827, 2828, 2833, 2840, 2843, 2845, 2849]
private def witnessIndices750 : List ℕ := [2854, 2857, 2867, 2869, 2870, 2873, 2888, 2890, 2894, 2899, 2902, 2905, 2909, 2912, 2918, 2920, 2923, 2924, 2927, 2929, 2932, 2933, 2938, 2939, 2947, 2950, 2960, 2962, 2968, 2975, 2989, 2992, 3002, 3004, 3013, 3017, 3020, 3022, 3025, 3032, 3035, 3038, 3043, 3044, 3049, 3055, 3059, 3064, 3065, 3070, 3074, 3080, 3085, 3097, 3098, 3100, 3104, 3107, 3109, 3113, 3122, 3127, 3130, 3133, 3134, 3137, 3142, 3148, 3149, 3154, 3157, 3160, 3163, 3167, 3170, 3175]

private def witnessIndices : List ℕ :=
  witnessIndices0 ++
  witnessIndices150 ++
  witnessIndices300 ++
  witnessIndices450 ++
  witnessIndices600 ++
  witnessIndices750

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem witnessIndices_mask :
    indexBits witnessIndices = sieveKernel 0 3177 trialLarge := by decide +kernel

private def orderedIndices : List ℕ → Bool
  | [] | [_] => true
  | a :: b :: xs => (a < b) && orderedIndices (b :: xs)

private lemma orderedIndices_sound {xs : List ℕ} (h : orderedIndices xs = true) : xs.Pairwise (· < ·) := by
  induction xs using orderedIndices.induct with
  | case1 => simp
  | case2 x => simp
  | case3 a b xs ih =>
    simp only [orderedIndices, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [List.pairwise_cons]
    refine ⟨?_, ih h.2⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact h.1
    · exact h.1.trans ((List.pairwise_cons.mp (ih h.2)).1 p hp)

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem witnessIndices_sorted : orderedIndices witnessIndices = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem witnessIndices_bounds : witnessIndices.all (fun i => decide (i + 1 < 3177)) = true := by decide +kernel

private def witnessBasePrimes : List ℕ := 2 :: witnessIndices.map (fun i => 2 * (i + 1) + 1)

private lemma witnessBasePrimes_sorted : witnessBasePrimes.Pairwise (· < ·) := by
  unfold witnessBasePrimes
  rw [List.pairwise_cons, List.pairwise_map]
  refine ⟨?_, (orderedIndices_sound witnessIndices_sorted).imp (fun {a b} h => by omega)⟩
  rintro p hp
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
  omega

private lemma witnessBasePrimes_mem {p : ℕ} : p ∈ witnessBasePrimes ↔ p ≤ 6354 ∧ p.Prime := by
  have run_sieve (i : ℕ) (hi : i < 3177) :
      (indexBits witnessIndices).testBit i = true ↔ (2 * i + 1).Prime := by
    rw [witnessIndices_mask]
    simpa only [Nat.zero_add] using sieveKernel_spec 0 3177 trialLarge i trialLarge_sound (by
      intro d hp hn hsq
      apply trialLarge_cover d hp hn
      by_contra! hh
      have hm := Nat.mul_le_mul hh hh
      omega) hi (by decide)
  simp only [witnessBasePrimes, List.mem_cons, List.mem_map]
  constructor
  · rintro (rfl | ⟨i, hi, rfl⟩)
    · exact ⟨by decide, Nat.prime_two⟩
    · have hb := of_decide_eq_true (List.all_eq_true.mp witnessIndices_bounds i hi)
      exact ⟨by omega, (run_sieve (i + 1) hb).1 (indexBits_get _ _ |>.2 ⟨i, hi, rfl⟩)⟩
  · rintro ⟨hb, hp⟩
    by_cases he : p = 2
    · exact Or.inl he
    · have hodd := Nat.odd_iff.mp (hp.odd_of_ne_two he)
      let i := p / 2
      have hi : i < 3177 := by dsimp [i]; omega
      have heq : 2 * i + 1 = p := by dsimp [i]; omega
      have hbit := (run_sieve i hi).2 (heq ▸ hp)
      obtain ⟨j, hj, hj'⟩ := (indexBits_get _ _).1 hbit
      exact Or.inr ⟨j, hj, by rwa [← hj']⟩

private def boundedWitnessPrimes (b : ℕ) : List ℕ := witnessBasePrimes.takeWhile (fun p => decide (p ≤ b))

private lemma boundedWitnessPrimes_eq {b : ℕ} (hb : b ≤ 6354) :
    boundedWitnessPrimes b = certificatePrimes b := by
  have hsort := witnessBasePrimes_sorted.imp (fun {a b} h => h.le)
  unfold boundedWitnessPrimes
  rw [Erdos1095.Effective.takeWhile_eq_filter_sorted hsort]
  refine List.Pairwise.eq_of_mem_iff (witnessBasePrimes_sorted.filter _) (List.pairwise_lt_range.filter _) ?_
  intro p
  simp only [List.mem_filter, witnessBasePrimes_mem, decide_eq_true_eq, certificatePrimes_mem, Nat.mem_primesLE]
  exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.trans hb, h.2⟩, h.1⟩⟩

private def smallNatLog (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, b => if b < p then 0 else smallNatLog p fuel (b / p) + 1

private lemma smallNatLog_eq (p fuel b : ℕ) (hp : 2 ≤ p) (hb : b < p ^ fuel) :
    smallNatLog p fuel b = p.log b := by
  induction fuel generalizing b with
  | zero =>
    have hz : b = 0 := by simpa using hb
    simp [smallNatLog, hz]
  | succ n ih =>
    by_cases h : b < p
    · rw [smallNatLog, if_pos h, Nat.log_of_lt h]
    · rw [smallNatLog, if_neg h, ih _ ((Nat.div_lt_iff_lt_mul (by omega)).2 (by rwa [← pow_succ])),
        Nat.log_div_base]
      have hpos := Nat.log_pos (show 1 < p by omega) (by omega : p ≤ b)
      omega

private def witnessLog (p b : ℕ) : ℕ := smallNatLog p 17 b

private lemma witnessLog_eq {p b : ℕ} (hp : 2 ≤ p) (hb : b ≤ 6354) : witnessLog p b = p.log b :=
  smallNatLog_eq p 17 b hp (lt_of_lt_of_le (show b < 2 ^ 17 by omega) (Nat.pow_le_pow_left hp _))

private def pairProducts : List ℕ → List ℕ
  | a :: b :: xs => a * b :: pairProducts xs
  | xs => xs

private lemma pairProducts_prod (xs : List ℕ) : (pairProducts xs).prod = xs.prod := by
  induction xs using pairProducts.induct with
  | case1 a b xs ih => simp [pairProducts, ih, Nat.mul_assoc]
  | case2 xs h =>
    cases xs with
    | nil => rfl
    | cons a xs => cases xs <;> (first | rfl | exact (h _ _ _ rfl).elim)

private def kernelProd : ℕ → List ℕ → ℕ
  | 0, xs => xs.prod
  | n + 1, xs => kernelProd n (pairProducts xs)

private lemma kernelProd_eq (n : ℕ) (xs : List ℕ) : kernelProd n xs = xs.prod := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih => rw [kernelProd, ih, pairProducts_prod]

private def kernelLcm (b : ℕ) : ℕ :=
  kernelProd 15 ((boundedWitnessPrimes b).map (fun p => p ^ witnessLog p b))

private lemma kernelLcm_eq {b : ℕ} (hb : b ≤ 6354) : kernelLcm b = Nat.lcmUpto b := by
  rw [kernelLcm, kernelProd_eq, boundedWitnessPrimes_eq hb, ← certificateLcm_eq]
  unfold certificateLcm
  congr 1
  apply List.map_congr_left
  intro p hp
  rw [witnessLog_eq ((Nat.mem_primesLE.mp (certificatePrimes_mem.mp hp)).2.two_le) hb]

private def kernelDigitLoop (p : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | len + 1, a, b, n =>
    let aq := a / p
    let bq := b / p
    let d := if aq == bq then b % p else p - 1
    (d ≤ n % p) && kernelDigitLoop p len aq bq (n / p)

private lemma kernelDigitLoop_sound (p len a b n : ℕ) (h : kernelDigitLoop p len a b n = true) :
    ∀ j < len, digitCeiling p (a / p ^ j) (b / p ^ j) ≤ n / p ^ j % p := by
  induction len generalizing a b n with
  | zero => simp
  | succ len ih =>
    simp only [kernelDigitLoop, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    intro j hj
    cases j with
    | zero => simpa [digitCeiling] using h.1
    | succ j =>
      simpa only [Nat.div_div_eq_div_mul, ← pow_succ'] using ih _ _ _ h.2 j (by omega)

private def kernelDigits (a b n : ℕ) (p : ℕ) : Bool :=
  let len := witnessLog p b + 1
  kernelDigitLoop p len (max a p) b (n % p ^ len)

private def kernelPrimeChunks (a b n : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | 0, _ :: _ => false
  | fuel + 1, p :: ps =>
    let batch := p :: ps.take 127
    let modulus := kernelProd 7 (batch.map (fun q => q ^ (witnessLog q b + 1)))
    batch.all (kernelDigits a b (n % modulus)) && kernelPrimeChunks a b n fuel (ps.drop 127)

private lemma kernelPrimeChunks_sound (a b n fuel : ℕ) (ps : List ℕ)
    (h : kernelPrimeChunks a b n fuel ps = true) :
    ∀ p ∈ ps, kernelDigits a b n p = true := by
  induction fuel generalizing ps with
  | zero => cases ps <;> simp [kernelPrimeChunks] at h ⊢
  | succ fuel ih =>
    cases ps with
    | nil => simp
    | cons q qs =>
      simp only [kernelPrimeChunks, Bool.and_eq_true, List.all_eq_true, kernelProd_eq] at h
      intro p hp
      have hm : p ∈ (q :: qs.take 127) ++ qs.drop 127 := by simpa using hp
      rcases List.mem_append.mp hm with hpart | hrest
      · have hdvd := dvd_product_of_mem _ _ (List.mem_map_of_mem (f := fun t : ℕ => t ^ (witnessLog t b + 1)) hpart)
        simpa only [kernelDigits, Nat.mod_mod_of_dvd _ hdvd] using h.1 p hpart
      · exact ih _ h.2 _ hrest

private structure KernelWitnessRow where
  lo : ℕ
  hi : ℕ
  increased : ℕ
  removed : ℕ
  multiplier : ℕ

private def witnessValue (r : KernelWitnessRow) : ℕ :=
  let factors := (boundedWitnessPrimes r.hi).map fun p =>
    p ^ (witnessLog p r.hi + (if p ≤ r.increased then 1 else 0) - (if r.removed ≤ p then 1 else 0))
  r.multiplier * kernelProd 15 factors - 1

private def checkKernelWitness (r : KernelWitnessRow) : Bool :=
  let n := witnessValue r
  (r.lo ≤ r.hi ∧ r.hi ≤ 6354) && (r.hi + 1 < n) && (n < kernelLcm r.lo) &&
    kernelPrimeChunks r.lo r.hi n r.hi (boundedWitnessPrimes r.hi)

private lemma checkKernelWitness_sound {r : KernelWitnessRow} {k : ℕ}
    (h : checkKernelWitness r = true) (ha : r.lo ≤ k) (hb : k ≤ r.hi) :
    ∃ n : ℕ, k + 1 < n ∧ n < Nat.lcmUpto k ∧ ∀ p : ℕ, p.Prime → p ∣ n.choose k → k < p := by
  simp only [checkKernelWitness, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hab, hcap⟩, hnlo⟩, hnhi⟩, hd⟩ := h
  rw [kernelLcm_eq (hab.trans hcap)] at hnhi
  refine ⟨witnessValue r, witness_interval ha hb hnlo hnhi ?_⟩
  intro p hp j hj
  have hp' : p ∈ boundedWitnessPrimes r.hi := by rw [boundedWitnessPrimes_eq hcap]; exact certificatePrimes_mem.mpr hp
  have hlog := witnessLog_eq (Nat.mem_primesLE.mp hp).2.two_le hcap
  have he := kernelPrimeChunks_sound _ _ _ _ _ hd p hp'
  unfold kernelDigits at he
  rw [hlog] at he
  simpa only [primeDigits_digit _ _ _ _ hj] using kernelDigitLoop_sound _ _ _ _ _ he j (by omega)

private def checkKernelRows (finish : ℕ) : ℕ → List KernelWitnessRow → Bool
  | start, [] => decide (finish ≤ start)
  | start, r :: rs => (r.lo == start) && checkKernelWitness r && checkKernelRows finish (r.hi + 1) rs

private lemma checkKernelRows_sound {finish start k : ℕ} {rows : List KernelWitnessRow}
    (h : checkKernelRows finish start rows = true) (hstart : start ≤ k) (hfinish : k < finish) :
    ∃ n : ℕ, k + 1 < n ∧ n < Nat.lcmUpto k ∧ ∀ p : ℕ, p.Prime → p ∣ n.choose k → k < p := by
  induction rows generalizing start with
  | nil => simp [checkKernelRows] at h; omega
  | cons r rs ih =>
    simp only [checkKernelRows, Bool.and_eq_true, beq_iff_eq] at h
    by_cases hk : k ≤ r.hi
    · exact checkKernelWitness_sound h.1.2 (h.1.1 ▸ hstart) hk
    · exact ih h.2 (by omega)


private structure WitnessPacket where
  lo : ℕ
  hi : ℕ
  encoded : ℕ
  product : ℕ
  inverse : ℕ

private def decodePrimePacket : ℕ → ℕ → List ℕ
  | 0, _ => []
  | fuel + 1, word =>
    if word = 0 then [] else (word &&& 131071) :: decodePrimePacket fuel (word >>> 17)

private def packetPrimes (packet : WitnessPacket) : List ℕ := decodePrimePacket 128 packet.encoded

private def packetPrefix (b : ℕ) (packet : WitnessPacket) : ℕ :=
  if b < packet.lo then 1
  else if packet.hi ≤ b then packet.product
  else ((packetPrimes packet).filter (fun p => decide (p ≤ b))).prod

private def packedPrimorial (packets : List WitnessPacket) (b : ℕ) : ℕ :=
  kernelProd 7 (packets.map (packetPrefix b))

private def smallPrimePowers (small : List ℕ) (b : ℕ) : ℕ :=
  kernelProd 7 (small.map (fun p => p ^ (witnessLog p b - 1)))

private def packedLcm (packets : List WitnessPacket) (small : List ℕ) (b : ℕ) : ℕ :=
  packedPrimorial packets b * smallPrimePowers small b

private def packedWitnessValue (packets : List WitnessPacket) (small : List ℕ) (r : KernelWitnessRow) : ℕ :=
  r.multiplier * packedPrimorial packets (min r.hi (r.removed - 1)) *
    packedPrimorial packets (min r.hi r.increased) * smallPrimePowers small r.hi - 1

private def packedDigitLoop (a b n reduced : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, word =>
    if word = 0 then true else
      let p := word &&& 131071
      if b < p then packedDigitLoop a b n reduced fuel (word >>> 17) else
        let nd := if p ≤ 316 then kernelDigits a b n p
          else kernelDigitLoop p 2 (max a p) b (reduced % (p * p))
        nd && packedDigitLoop a b n reduced fuel (word >>> 17)

private def checkWitnessPacket (a b n : ℕ) (packet : WitnessPacket) : Bool :=
  if b < packet.lo then true
  else packedDigitLoop a b n (n % (packet.product * packet.product)) 128 packet.encoded

private def checkPackedWitness (packets : List WitnessPacket) (small : List ℕ) (r : KernelWitnessRow) : Bool :=
  let n := packedWitnessValue packets small r
  (r.lo ≤ r.hi ∧ r.hi ≤ 6354) && (r.hi + 1 < n) && (n < packedLcm packets small r.lo) &&
    packets.all (checkWitnessPacket r.lo r.hi n)

private def explicitWitnessPackets : List WitnessPacket := [
  ⟨2, 719, 0x16780b14057a02b3015580a9405420295014980a34050e02830140809dc04d6026901328097c04b2025701288092c0482023b011c808cc045a0223010e8082c041201fd00fb807cc03d601e700ef8074c039e01cd00e480704037601b700d8806bc034a01a300cc80644031a018500bf805ec02ea016f00b38058402ba015b00a88052c027a0139009b804cc024a011b008c80454021e010d00838040401f600f10077803a401ca00e3006f8034c018e00c50060802fc016a00b300568029c0146009d004b80254011600890041801fc00e2006d00358019c00ca0061002c8014c009e004900238010c007a003b001a800bc0056002900128007c003a0017000980044001a000b00038001400060002, 0x3cb2bbe860c95193ac35c2f7bc3271e045dcc6ae6be995ba7a73e8e75fdafbeb255c1fa7fd220a1135b3d2733116044ec1bd8e935cfdca9fd60ae55815da4cdb25b55fb0c26bef47c9d17e0a0249925161ae33aa43035d901ef3041f962b0c84412d3d8034901a62663664a40366df567ab682b6348acfce775ec712, 0x49f389175815e2672278b4792e0353111abeeec8628bb8af54dc6227bb572bfa88be6fa255f776240186f31cab8b562c3f7e48899332f6ccf01a0d62940bb404b833bbb94271f797ff32150153de180928167d02bb78c4e9883ce958ae5b3ecade8342663a67a4c5ce2d209e12281477b50d50ad1c56af33b4db903⟩,
  ⟨727, 1619, 0x329819340c9206470320818f40c5e062b03118187c0c2e061103068181c0bf605f302f38176c0baa05d102e78172c0b9205bf02d9816b40b5605a702cf816640b2a059302c7816040aee056502ae8155c0aa2052f02948149c0a360517028a814440a1605090281813fc09fa04eb027081354099e04cd026381304097a04b102548128c093a049302458120408fe046902318117408aa044f0224811140886043f02168109c084a041b020c8103c0812040701fe80fec07ea03f101f280f7c07ae03d101e580f1c077203b301d680ea40742039701c780e2c06ee037301b880db406be035b01ac80d54068e033d019d80cdc066a032b019480c7406260305018080be405ea02ef017380b8c05ba02d7, 0xffff9dd5efdd3137d597b0ce4292c6a8215f3507806be5fbc20e76c95ef419f90ef32c180318de0805e012244382c656cf00a67698de002b5fe2cbc6d4551e3e0b1b58ac8d7aa3a227be74fb7a840be66adeec5c7623c3b99aeb7dc1f685cdeaee4942232d3ebe6fe7ce3c021e0d0b3dbe35a8f0c1dc08ce36f01eec2d3e3dfd8f83e1f6948f602275143c97499fe65bd6ba16ec13c506433bda8ee0af0d0a4980f0b, 0xeb154de3ad2fa9a6ec75c3025017353a35e4c93e78addc09ebcae10bd233f2eaa82a87cb93048cd1b5e7a064fb5b3669e07b12919cad5117ef3508b202a1afd9e2da96b9b4c8cbc7a37faf815729a5844bbfda92ae0f4350876ba55edadc228a3d1f45b84edfa4a4be5e29d2534df5adcfad585ebb6b9c80b98a8730df36a35cde88e361088186df7a0b92b757e65d69dbb43478614d30b1ad30c6bb3282e44fb98ea⟩,
  ⟨1621, 2657, 0x5308295c14920a3d051c828c414420a1f0509827f413ee09f504f7827ac13c609d904e3826b4135209a304cd8263c1312098504bb825c412d6095f04ac82554129e094d04a48250c126a092f0495824941246091d04838241411f208f50477823a411c208dd046d8232c118608bf045e822b4114a089f044d8220c10e20869042f8217410b20853042882104107e083304148209c10460821040a8203c100a07f703f681fac0fc207db03e981f3c0f9a07c903e181eec0f6a079f03ce81e340f16077903b981db40ec2075703aa81d440e9e074b03a281cdc0e4e071f038981c240dfa06fb037b81bc40dbe06d9036981b340d8a06bb035c81ab40d4606a1034e81a140d06067f033c819940cb60655, 0x32ff088735325464f9598999449813b70562b9936f1214e544768b72d95d075a51855af8abe923d145a57a1fa7ffc75b5613c2fcd654197998584b35a41961412536d35c87298965833b95db54b9a723ef8bc852e94064293555d06316b4e802ece2f0a0ba1153a9b8cf040ec17f72290276d400d92a12d527af75b09eb7bf47b963054fa9909deb2f81ceacdac455456c807baf52d2472e519c78b4737dcab6459e6421099d48787714012b4af2ac86d3, 0x9fea9c20f5a46ef352c03aaa0a73195fb3b499ba09c67001f97c5b5d05797efadef52b5cff8215ec1bb319179d4c9b97c8c29d44bee58ecb3b29388f89980ac28986f3b2021096ad7d8c62dd60bd8b8fe3c0f7cc7819da989f31ec8c118c57ef124cc23b1b19c1518e47820f2aeabeca3dcc66ace4f4b906441a96bc6fad967dc8cf8f2371df172d06f00f7f7db707be19bef80ddc2a28fd9d01f49c1260e8efab58ab65e26cec7b22a308f70240611d6⟩,
  ⟨2659, 3671, 0x72b8392c1c760e3507178389c1c420e1d070b838241bfe0dfd06f98379c1bca0ddb06ea8374c1b9a0dc906e3836f41b6e0dab06d1836341b160d8706c2836041af20d6906aa8353c1a7e0d3d0696834ac1a420d1f06898343c1a060d01067d833dc19e20ceb06728338c198e0cbb065c832d419660c9d064a8324419120c83063b831cc18da0c61062f8316c18820c3106178309418220c0b060382fec17ea0be905f082f74179e0bcb05e182ee4176e0b9b05cc82e4c171a0b8905bd82dbc16ca0b5d05ab82d44168e0b3f059682ca416460b1b058a82c4416060af3057882bb415ce0ae5056c82b3c15820abd055a82aac15520a9f054c82a5c15260a8b054282a0414fe0a7b053a829bc14ce0a63, 0x6c634fc4e770eea01dc7b33e873109a6c02e1dc247dee0848aedd94456987f700fbddcc65e6f370c62037d8643911c014fa232ee332a1578f0096dec4d21e0dafcdf1003d2cde82f4a0de9f73eb0194061dfb19c03ce237c3aaa9f3284fc61cc5ae87ea68601731a53a4617fd2cf62296cec96253cef0c10b1c0e30f1eaf8c9ec1072f5bb37173de16cf5cf339ea88618b8a80755e892d8c84eb776ab02b59bc2c61c5c1c3bd1dad792798b7149fbcb533f6abd46157c2569737, 0x3641d64faf8a2b531132d54be973351e45a34ae81fde264b96879b0c0cb043504852f0d24c3c74f7dbe12a962088ac545b1166a9099e83fecb34330b464197dff4d16d7ea747dbc8036df7e961d0365a358426f93c8dd1e964e00b181ed122df4785b928b6da2d3dfe46407f8205e90c0523aabded3b74e22a325ab1e270c503242429c91d41af462248fda504e69459fd7e114cfd398666e07b6d868d466a7a12235b24fa1f17d63765cdfc8a30ade5bf145deb73ba3120f69a⟩,
  ⟨3673, 4751, 0x947849f424f2127309388497c24a612470920848dc2462122b09148488c243e121d0906847ec23ea11ef08f38475c23a211c508e1846ac234e11a508d08466c231a118308c0845bc22d2116308af84564228e1145089c844b4224e111508858441421fa10f308788439c219210c1085d842c4215e10a50851842742126109108438421420f610790839841a420a2103f081e840e42056102508108407c201e100307fe83fec1fde0fe907ec83f4c1fa20fbb07da83ecc1f5a0fa707d183e841f2a0f7f07b583d9c1eb60f5907a983d3c1e9a0f4707a183cc41e520f25078b83c341e160f07077c83bbc1dda0edb076a83b441d860eb9075b83ac41d360e95074783a1c1cfa0e750738839ac1cba0e59, 0x142e037461c0773d9c8602d9502f4e33877ffa69ee2cbc2ce8dd74ab8ed6c9a897fd21bf81ede1b066e489a76d730e63a97266006d3e9cae0985885b75b0b31a81cf6c15b3bff9fa3e2f923994b18aa1608e3ebacc2a337c49407376e2747cc938f7d9d8f239f1ce08bc60ab6cc1572237297abf6c7035b5755849347ccd983400b2355744b9ca21b80c5a1f3a07767f52c940b4646a3e5d7080048685c5816053d6e69e9b530c5fd7de8237b4501c5cdb5d5bd9ac53ecac395619c15addf5b08d, 0x3c2b465231b39c6f2e1b0291eb8ef1a67f310625eaaf97cf4fc0e6b4977c79c62710ad425a153ce3af1107fced94042140006536c98712232524ba21050aabaec6d7462b280fe4a5b59a5ecad1158dd14fc74c55bc419b3bf9b5b8d45551d1fc3952e68f33db6286da63e9f414a6ff4d34324b7c098f33415737a8e8c2f427d854f29e7517ee8105f17adccb3faf11caef3b212129ddc7f7b06e4a62a60298a354361eb666382a01684cac43646284fb677003804d9806b405129a13789f683ce⟩,
  ⟨4759, 5849, 0xb6c85b4c2d9e16c30b5e85ad42d5e16a90b4f85a5c2d2616750b37859b42cd216550b27859142c7a16390b19858942c3616190b0a8584c2c1e16090b03857dc2bae15cd0ae2857042b7615b50acd8565c2b22158f0ac1855fc2afa156b0ab3855942abe15490aa1855042a7a15370a95854a42a4a151f0a8b854442a1615050a738538c29aa14cb0a5e852dc296214a10a4f85264291a14750a38851bc28d614590a2685114287614330a1785084283613ff09fc84fcc27da13eb09ef84f6427aa13c309dd84ebc273e139d09c984e442716138709c084dec26da136909b384d7426ae134f09a484d1426861337099684c9c2632130d098384bf425be12d1096684b04257e12b9095a84acc255e1297, 0xc566aa802e3b53b06bda8a9d010b4a1edfebdd68e4c490ea09100f75ea94b004784dab6aed3b62f93240ccde20e2506c5fd58842bd386ad65f9272f7446b61252ee920ca7a991a8d05046d691b6f39e3cf3f1aedd49b69356163b45f11e3d7e986f3fa4cf6bfd4f81fe2dfe4ad5cfe14b0e7c56bd2810793b54eed4120287cb1abd26186cb446808ea08a92210891e176ade8125a3b0e406f5b540f35e042f5c1376993dfb4d9125334842b1688aac0a81dbcc9ede5662bd67505a4b389812208a1640cf5759, 0x17651f5467fe72ccc83d77973c428d4e44182bfdc6f130c78dd8a804d5f79d91f599eb3afbbac7470effa85c7b86f5223d4cbcf990bae3834907c5520a7ee6b2fbb5633688509f94af4ee0f959e2e34a7aa8f02733eb3d78947eb36f2ae3a18a80ac934f5becc1f0ab0d180fa7e0edf685e8df021c3256f154400812d380614b1638a59a33c8ce53cf2750e22fa4ea5d62f875464fd327167af160695c875f2945ee6a0975b27f7e42b3f6c21b259fb273ab54e98f0b4cd9009b9daf7a68b29e074e71b5af2f⟩,
  ⟨5851, 6353, 0x6344318e18c10c5c862cc315a18a70c4e8626c311e18850c3f861f430ee18710c3386154309a18490c21860ec306e18350c0e8604c300e17ff0bfa85fcc2fd217e10bea85f2c2f9217bf0bdc85ecc2f4a179f0bcd85e542f1a177b0bbb85d8c2eba17410b9985c9c2e46170f0b8485be42dee16ed0b7585b942dc216db, 0x42c60cc114f17cb3bbc2762ceafb9bae8d1bbb0f5b80e5600448f23abacb9ee540753eb0ca947c183a54041df0df53b4b87e0e20fa6de5dfe404d2ffa81bf3a8b3521d5272ef4f52b8997a0cd8eb7140b03567d6078222f63ee852d90d, 0xb4fdb69a51cbe875c50cce19f87cd093f66d49e602700b87f9bcad3ee2f10d36b8cb1cd8b881c3870edb36832e9812a98c8e5bc0cc9b17b649f3cd64cfbcebf0d29653630682a4b7ec41ea6454f27e5067aa51662e4433fda732f186f⟩]

private def explicitSmallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313]


private def WitnessPacket.Valid (pk : WitnessPacket) : Prop :=
  pk.product = (packetPrimes pk).prod ∧ ∀ p ∈ packetPrimes pk, pk.lo ≤ p ∧ p ≤ pk.hi

private def validPacket (pk : WitnessPacket) : Bool :=
  (pk.product == (packetPrimes pk).prod) &&
    (packetPrimes pk).all (fun p => decide (pk.lo ≤ p ∧ p ≤ pk.hi))

private lemma validPacket_sound {pk : WitnessPacket} (h : validPacket pk = true) : pk.Valid := by
  simpa only [WitnessPacket.Valid, validPacket, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] using h

private lemma packetPrefix_eq {pk : WitnessPacket} (h : pk.Valid) (b : ℕ) :
    packetPrefix b pk = ((packetPrimes pk).filter (fun p => decide (p ≤ b))).prod := by
  unfold packetPrefix
  split
  · rename_i hb
    have he : (packetPrimes pk).filter (fun p => decide (p ≤ b)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro p hp
      simp [not_le_of_gt (hb.trans_le (h.2 p hp).1)]
    rw [he]
    rfl
  · split
    · rename_i hb
      rw [h.1]
      congr 1
      symm
      exact List.filter_eq_self.mpr (fun p hp => decide_eq_true ((h.2 p hp).2.trans hb))
    · rfl

private lemma packedPrimorial_eq (pk : List WitnessPacket) (b : ℕ) (h : ∀ p ∈ pk, p.Valid) :
    packedPrimorial pk b = ((pk.flatMap packetPrimes).filter (fun p => decide (p ≤ b))).prod := by
  rw [packedPrimorial, kernelProd_eq]
  induction pk with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons, List.flatMap_cons, List.filter_append, List.prod_append]
    rw [packetPrefix_eq (h x (by simp)), ih (fun p hp => h p (by simp [hp]))]

private lemma prod_filter_eq_cond (xs : List ℕ) (pred : ℕ → Bool) (f : ℕ → ℕ) :
    ((xs.filter pred).map f).prod = (xs.map (fun p => if pred p then f p else 1)).prod := by
  induction xs with
  | nil => rfl
  | cons p ps ih => cases h : pred p <;> simp [h, ih]

private lemma prod_mul_eq (xs : List ℕ) (f g : ℕ → ℕ) :
    (xs.map f).prod * (xs.map g).prod = (xs.map (fun p => f p * g p)).prod := by
  induction xs with
  | nil => simp
  | cons p ps ih => simp only [List.map_cons, List.prod_cons, ← ih]; ac_rfl

private lemma packedLcm_eq (pk : List WitnessPacket) (small : List ℕ) {b : ℕ} (hb : b ≤ 6354)
    (hpk : ∀ x ∈ pk, x.Valid) (hall : pk.flatMap packetPrimes = witnessBasePrimes)
    (hs : small = witnessBasePrimes.filter (fun p => decide (p ≤ 316))) :
    packedLcm pk small b = Nat.lcmUpto b := by
  rw [packedLcm, packedPrimorial_eq pk b hpk, hall, smallPrimePowers, kernelProd_eq, hs, ← certificateLcm_eq]
  have hbase : witnessBasePrimes.filter (fun p => decide (p ≤ b)) = certificatePrimes b := by
    rw [← Erdos1095.Effective.takeWhile_eq_filter_sorted (witnessBasePrimes_sorted.imp (fun {a b} h => h.le))]
    exact boundedWitnessPrimes_eq hb
  unfold certificateLcm
  have hprod : (witnessBasePrimes.filter (fun p => decide (p ≤ b))).prod =
      (witnessBasePrimes.map (fun p => if p ≤ b then p else 1)).prod := by
    simpa using prod_filter_eq_cond witnessBasePrimes (fun p => decide (p ≤ b)) id
  rw [← hbase, hprod, prod_filter_eq_cond, prod_filter_eq_cond, prod_mul_eq]
  congr 1
  apply List.map_congr_left
  intro p hm
  have hp : p.Prime := (witnessBasePrimes_mem.mp hm).2
  have hlog := witnessLog_eq hp.two_le hb
  simp only [decide_eq_true_eq, id_eq, hlog]
  by_cases hpb : p ≤ b
  · have hpos := Nat.log_pos hp.one_lt hpb
    by_cases hsmall : p ≤ 316
    · simp only [hpb, hsmall, if_true]
      rw [← pow_succ', Nat.sub_add_cancel hpos]
    · have hs2 := Nat.mul_le_mul (show 317 ≤ p by omega) (show 317 ≤ p by omega)
      have hlog1 := Nat.log_eq_one_iff'.2 ⟨hpb, by omega⟩
      simp [hpb, hsmall, hlog1]
  · simp [hpb, Nat.log_of_lt (Nat.lt_of_not_ge hpb)]

private lemma packedDigitLoop_sound (a b n reduced fuel word : ℕ) {D : ℕ}
    (hq : reduced = n % (D*D)) (h : packedDigitLoop a b n reduced fuel word = true)
    (hcap : b ≤ 6354) (hpD : ∀ p ∈ decodePrimePacket fuel word, p ∣ D) :
    ∀ p ∈ decodePrimePacket fuel word, p.Prime → p ≤ b → kernelDigits a b n p = true := by
  induction fuel generalizing word with
  | zero => simp [decodePrimePacket]
  | succ f ih =>
    by_cases hz : word = 0
    · simp [decodePrimePacket, hz]
    · rw [packedDigitLoop, if_neg hz] at h
      by_cases hb : b < word &&& 131071
      · rw [if_pos hb] at h
        rw [decodePrimePacket, if_neg hz]
        intro p hm hp hpb
        rcases List.mem_cons.mp hm with rfl | hp'
        · omega
        · exact ih _ h (fun x hx => hpD x (by simp [decodePrimePacket, hz, hx])) p hp' hp hpb
      · rw [if_neg hb, Bool.and_eq_true] at h
        rw [decodePrimePacket, if_neg hz]
        intro p hm hp hpb
        rcases List.mem_cons.mp hm with rfl | hp'
        · by_cases hsmall : word &&& 131071 ≤ 316
          · simpa only [if_pos hsmall] using h.1
          · let p := word &&& 131071
            have hpbig : 317 ≤ word &&& 131071 := by omega
            have hsq := Nat.mul_le_mul hpbig hpbig
            have hed := (witnessLog_eq hp.two_le hcap).trans (Nat.log_eq_one_iff'.2 ⟨hpb, by omega⟩)
            have hdiv : p ∣ D := hpD p (by simp [decodePrimePacket, hz, p])
            have hdiv2 : p*p ∣ D*D := mul_dvd_mul hdiv hdiv
            have hd := h.1
            change (if p ≤ 316 then _ else kernelDigitLoop p 2 (max a p) b (reduced % (p*p))) = true at hd
            rw [if_neg hsmall, hq, Nat.mod_mod_of_dvd n hdiv2] at hd
            simpa only [kernelDigits, hed, show (1 : ℕ) + 1 = 2 by rfl, pow_two] using hd
        · exact ih _ h.2 (fun x hx => hpD x (by simp [decodePrimePacket, hz, hx])) p hp' hp hpb

private lemma checkWitnessPacket_sound {a b n : ℕ} {pk : WitnessPacket} (hvalid : pk.Valid)
    (h : checkWitnessPacket a b n pk = true) (hcap : b ≤ 6354) :
    ∀ p ∈ packetPrimes pk, p.Prime → p ≤ b → kernelDigits a b n p = true := by
  unfold checkWitnessPacket at h
  split at h
  · rename_i hb
    intro p hm _ hpb
    exact (Nat.not_lt_of_ge (hvalid.2 p hm).1 (hpb.trans_lt hb)).elim
  · exact packedDigitLoop_sound _ _ _ _ _ _ rfl h hcap (fun p hp => by
      rw [hvalid.1]
      exact dvd_product_of_mem _ _ hp)

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem explicitPackets_verified : explicitWitnessPackets.all validPacket = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem explicitPackets_primes : explicitWitnessPackets.flatMap packetPrimes = witnessBasePrimes := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem explicitSmallPrimes_verified :
    explicitSmallPrimes = witnessBasePrimes.takeWhile (fun p => decide (p ≤ 316)) := by decide +kernel

private def packetCoprime (D W n q : ℕ) : Bool :=
  (0 < D) && ((n+1) % D == 0) &&
  (List.range q).all (fun i =>
    D.gcd (((((n+1) / D) % D : ℕ) : ℤ) - (((i+1)*W : ℕ) : ℤ)).natAbs == 1)

private lemma div_nested_factor {p D N : ℕ} (hD : 0 < D) (hp : p ∣ D) (hN : D ∣ N) :
    N / p = (D / p) * (N / D) := by
  obtain ⟨t, rfl⟩ := hN
  rw [Nat.mul_div_cancel_left _ hD, Nat.mul_comm D t, Nat.mul_div_assoc _ hp, Nat.mul_comm]

private lemma packetCoprime_avoid {D W n q p i : ℕ} (hc : packetCoprime D W n q = true)
    (hp : p.Prime) (hpD : p ∣ D) (hinv : (D/p)*W % p = 1)
    (hi : 1 ≤ i) (hiq : i ≤ q) : (n+1) / p % p ≠ i := by
  simp only [packetCoprime, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hc
  obtain ⟨⟨hD, hnD⟩, hcop⟩ := hc
  have hDdivN := Nat.dvd_iff_mod_eq_zero.mpr hnD
  have hNq := div_nested_factor hD hpD hDdivN
  let U := D / p
  let V := (n+1) / D
  have hunit : (U : ZMod p) * (W : ZMod p) = 1 := by
    have hz : (((D/p)*W : ℕ) : ZMod p) = (1 : ℕ) :=
      (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (by rwa [Nat.mod_eq_of_lt hp.one_lt])
    simpa only [Nat.cast_mul, Nat.cast_one, U] using hz
  intro he
  have hi' : i < p := he ▸ Nat.mod_lt _ hp.pos
  have hz : (U : ZMod p) * (V : ZMod p) = (i : ZMod p) := by
    have hz' : (((((n+1) / p : ℕ)) : ZMod p)) = (i : ZMod p) :=
      (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (by rwa [Nat.mod_eq_of_lt hi'])
    rw [hNq, Nat.cast_mul] at hz'
    exact hz'
  have hv : (V : ZMod p) = (i : ZMod p) * (W : ZMod p) := by
    calc
      (V : ZMod p) = ((U : ZMod p) * (W : ZMod p)) * (V : ZMod p) := by rw [hunit, one_mul]
      _ = ((U : ZMod p) * (V : ZMod p)) * (W : ZMod p) := by ring
      _ = _ := by rw [hz]
  have hv' : (((V % D : ℕ) : ZMod p)) = ((i*W : ℕ) : ZMod p) := by
    rw [(ZMod.natCast_eq_natCast_iff' (V % D) V p).mpr (Nat.mod_mod_of_dvd _ hpD), Nat.cast_mul]
    exact hv
  have hzmod : ((i*W : ℕ) : ℤ) ≡ ((V % D : ℕ) : ℤ) [ZMOD p] := by
    apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
    simpa only [Int.cast_natCast] using hv'.symm
  have hdiv := Int.natCast_dvd.mp (Int.modEq_iff_dvd.mp hzmod)
  have hgc := Nat.dvd_gcd hpD hdiv
  have hh := hcop (i-1) (List.mem_range.mpr (by omega))
  rw [show i - 1 + 1 = i by omega] at hh
  exact hp.not_dvd_one (hh ▸ hgc)

private lemma packetCoprime_digits {D W n a b p q : ℕ}
    (hp : p.Prime) (hpD : p ∣ D) (hab : a ≤ b) (hpb : p ≤ b) (hn : b + 1 < n)
    (hsq : b < p*p) (hqb : b/p ≤ q) (hc : packetCoprime D W n q = true) (hinv : (D/p)*W % p = 1) :
    ∀ j ≤ p.log b, digitCeiling p (max a p / p ^ j) (b / p ^ j) ≤ n / p ^ j % p := by
  have hnD : D ∣ n+1 := by
    have h := hc
    simp only [packetCoprime, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    exact Nat.dvd_iff_mod_eq_zero.mpr h.1.2
  have hdvd := hpD.trans hnD
  have hmod := Nat.dvd_iff_mod_eq_zero.mp hdvd
  have he := Nat.mod_add_div (n+1) p
  rw [hmod, Nat.zero_add] at he
  have ht : (n+1)/p ≠ 0 := by
    intro h
    rw [h, Nat.mul_zero] at he
    omega
  have he' : p*((n+1)/p-1) + (p-1) = n := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one, he]
    have hp' := hp.pos
    have hpd := Nat.le_of_dvd (by omega : 0 < n+1) hdvd
    omega
  have hq : n/p = (n+1)/p-1 := by
    apply (Nat.div_eq_iff hp.pos).2
    rw [Nat.mul_comm ((n+1)/p-1) p]
    have hp' := hp.pos
    omega
  have hrem : n % p = p-1 := by
    have h := Nat.mod_add_div n p
    rw [hq] at h
    omega
  have hlog : p.log b = 1 := (Nat.log_eq_one_iff'.2 ⟨hpb, hsq⟩)
  intro j hj
  rw [hlog] at hj
  rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
  · simpa [hrem] using (show digitCeiling p (max a p) b ≤ p-1 by
      unfold digitCeiling
      split
      · have h := Nat.mod_lt b hp.pos; omega
      · rfl)
  · simp only [pow_one]
    have hmax : max a p ≤ b := max_le hab hpb
    have hdivb : b/p < p := (Nat.div_lt_iff_lt_mul hp.pos).2 hsq
    have hdiva : max a p/p < p := (Nat.div_le_div_right hmax).trans_lt hdivb
    rw [digitCeiling, Nat.div_eq_of_lt hdiva, Nat.div_eq_of_lt hdivb, if_pos rfl,
      Nat.mod_eq_of_lt hdivb]
    by_contra! hh
    let i := n/p%p+1
    have hi : i ≤ b/p := by dsimp [i]; omega
    have hq' : (n+1)/p = n/p+1 := by
      rw [hq, Nat.sub_add_cancel (Nat.pos_of_ne_zero ht)]
    have hre : (n+1)/p%p = i := by
      rw [hq', Nat.add_mod, Nat.mod_eq_of_lt (show 1 < p from hp.one_lt)]
      exact Nat.mod_eq_of_lt (hi.trans_lt hdivb)
    exact packetCoprime_avoid hc hp hpD hinv (by dsimp [i]; omega) (hi.trans hqb) hre


private def checkPacketInverse (pk : WitnessPacket) : Bool :=
  (packetPrimes pk).all (fun p => (((pk.product / p) % p) * (pk.inverse % p)) % p == 1)

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem witnessInverse_verified : explicitWitnessPackets.all checkPacketInverse = true := by decide +kernel

private lemma verifiedInverse {pk : WitnessPacket} (hpk : pk ∈ explicitWitnessPackets)
    {p : ℕ} (hp : p ∈ packetPrimes pk) : (pk.product/p)*pk.inverse % p = 1 := by
  have h := List.all_eq_true.mp witnessInverse_verified pk hpk
  have h' := beq_iff_eq.mp (List.all_eq_true.mp h p hp)
  rwa [← Nat.mul_mod] at h'

private def checkWitnessPacketCRT (a b n : ℕ) (packet : WitnessPacket) : Bool :=
  if b < packet.lo then true
  else if 316 < packet.lo ∧ packet.hi ≤ b ∧ b / packet.lo ≤ 48 then
    packetCoprime packet.product packet.inverse n (b/packet.lo) || checkWitnessPacket a b n packet
  else checkWitnessPacket a b n packet

private lemma checkWitnessPacketCRT_sound {a b n : ℕ} {pk : WitnessPacket}
    (hpk : pk ∈ explicitWitnessPackets) (hvalid : pk.Valid)
    (h : checkWitnessPacketCRT a b n pk = true) (hcap : b ≤ 6354) (hab : a ≤ b) (hn : b + 1 < n) :
    ∀ p ∈ packetPrimes pk, p.Prime → p ≤ b →
      ∀ j ≤ p.log b, digitCeiling p (max a p / p^j) (b / p^j) ≤ n / p^j % p := by
  have fallback (hh : checkWitnessPacket a b n pk = true) (p : ℕ) (hp : p ∈ packetPrimes pk)
      (hprime : p.Prime) (hpb : p ≤ b) (j : ℕ) (hj : j ≤ p.log b) :
      digitCeiling p (max a p / p^j) (b / p^j) ≤ n / p^j % p := by
    have hdig := checkWitnessPacket_sound hvalid hh hcap p hp hprime hpb
    unfold kernelDigits at hdig
    rw [witnessLog_eq hprime.two_le hcap] at hdig
    simpa only [primeDigits_digit _ _ _ _ hj] using kernelDigitLoop_sound _ _ _ _ _ hdig j (by omega)
  unfold checkWitnessPacketCRT at h
  split at h
  · rename_i hb
    intro p hp _ hpb
    exact (Nat.not_lt_of_ge (hvalid.2 p hp).1 (hpb.trans_lt hb)).elim
  · split at h
    · rename_i hg
      rw [Bool.or_eq_true] at h
      rcases h with hc | hh
      · intro p hm hp hpb
        have ⟨hlo, hhi⟩ := hvalid.2 p hm
        have hp2 := Nat.mul_le_mul (show 317 ≤ p by omega) (show 317 ≤ p by omega)
        have hdiv' : p ∣ pk.product := by rw [hvalid.1]; exact dvd_product_of_mem _ _ hm
        have hq : b / p ≤ b / pk.lo := Nat.div_le_div_left hlo ((by decide : (0 : ℕ) < 316).trans hg.1)
        have hsq : b < p*p := hcap.trans_lt ((show 6354 < 317 * 317 by decide).trans_le hp2)
        exact packetCoprime_digits hp hdiv' hab hpb hn hsq hq hc (verifiedInverse hpk hm)
      · exact fallback hh
    · exact fallback h

private def checkCRT (r : KernelWitnessRow) : Bool :=
  let n := packedWitnessValue explicitWitnessPackets explicitSmallPrimes r
  (r.lo ≤ r.hi ∧ r.hi ≤ 6354) && (r.hi + 1 < n) && (n < packedLcm explicitWitnessPackets explicitSmallPrimes r.lo) &&
    explicitWitnessPackets.all (checkWitnessPacketCRT r.lo r.hi n)

private lemma checkCRT_sound {r : KernelWitnessRow} {k : ℕ}
    (h : checkCRT r = true) (ha : r.lo ≤ k) (hb : k ≤ r.hi) :
    ∃ n : ℕ, k + 1 < n ∧ n < Nat.lcmUpto k ∧ ∀ p : ℕ, p.Prime → p ∣ n.choose k → k < p := by
  simp only [checkCRT, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hab, hcap⟩, hnlo⟩, hnhi⟩, hd⟩ := h
  have hvalid (pk : WitnessPacket) (hp : pk ∈ explicitWitnessPackets) : pk.Valid :=
    validPacket_sound (List.all_eq_true.mp explicitPackets_verified pk hp)
  have hsmall : explicitSmallPrimes = witnessBasePrimes.filter (fun p => decide (p ≤ 316)) :=
    explicitSmallPrimes_verified.trans (Erdos1095.Effective.takeWhile_eq_filter_sorted
      (witnessBasePrimes_sorted.imp (fun {a b} h => h.le)) 316)
  rw [packedLcm_eq _ _ (hab.trans hcap) hvalid explicitPackets_primes hsmall] at hnhi
  refine ⟨_, witness_interval ha hb hnlo hnhi ?_⟩
  intro p hp j hj
  obtain ⟨hpb, hprime⟩ := Nat.mem_primesLE.mp hp
  have hbase := witnessBasePrimes_mem.mpr ⟨hpb.trans hcap, hprime⟩
  rw [← explicitPackets_primes, List.mem_flatMap] at hbase
  obtain ⟨pk, hpk, hm⟩ := hbase
  exact checkWitnessPacketCRT_sound hpk (hvalid pk hpk) (hd pk hpk) hcap hab hnlo p hm hprime hpb j hj

private def checkCRTRows (finish : ℕ) : ℕ → List KernelWitnessRow → Bool
  | start, [] => decide (finish ≤ start)
  | start, r :: rs => (r.lo == start) && checkCRT r && checkCRTRows finish (r.hi + 1) rs

private lemma checkCRTRows_sound {finish start k : ℕ} {rows : List KernelWitnessRow}
    (h : checkCRTRows finish start rows = true) (hstart : start ≤ k) (hfinish : k < finish) :
    ∃ n : ℕ, k + 1 < n ∧ n < Nat.lcmUpto k ∧ ∀ p : ℕ, p.Prime → p ∣ n.choose k → k < p := by
  induction rows generalizing start with
  | nil => simp [checkCRTRows] at h; omega
  | cons r rs ih =>
    simp only [checkCRTRows, Bool.and_eq_true, beq_iff_eq] at h
    by_cases hk : k ≤ r.hi
    · exact checkCRT_sound h.1.2 (h.1.1 ▸ hstart) hk
    · exact ih h.2 (by omega)

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem explicitWitnessChunk0 : checkCRTRows 62 7 [
  ⟨7, 7, 3, 5, 2⟩,
  ⟨8, 8, 3, 5, 1⟩,
  ⟨9, 9, 2, 5, 5⟩,
  ⟨10, 10, 2, 7, 1⟩,
  ⟨11, 11, 4, 7, 5⟩,
  ⟨12, 12, 4, 7, 5⟩,
  ⟨13, 13, 4, 7, 7⟩,
  ⟨14, 14, 5, 11, 1⟩,
  ⟨15, 15, 5, 11, 1⟩,
  ⟨16, 16, 5, 11, 2⟩,
  ⟨17, 17, 5, 11, 2⟩,
  ⟨18, 18, 6, 11, 2⟩,
  ⟨19, 19, 6, 11, 2⟩,
  ⟨20, 22, 7, 13, 13⟩,
  ⟨23, 25, 5, 13, 65⟩,
  ⟨26, 28, 8, 17, 4⟩,
  ⟨29, 31, 8, 17, 4⟩,
  ⟨32, 35, 9, 19, 47⟩,
  ⟨36, 39, 10, 23, 17⟩,
  ⟨40, 43, 11, 23, 144⟩,
  ⟨44, 47, 11, 29, 22⟩,
  ⟨48, 51, 12, 29, 86⟩,
  ⟨52, 56, 13, 29, 1077⟩,
  ⟨57, 61, 13, 31, 434⟩] = true := by
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem explicitWitnessChunk1 : checkCRTRows 269 62 [
  ⟨62, 66, 14, 37, 7⟩,
  ⟨67, 71, 15, 41, 15⟩,
  ⟨72, 77, 16, 47, 1⟩,
  ⟨78, 83, 17, 47, 32⟩,
  ⟨84, 89, 17, 59, 21⟩,
  ⟨90, 96, 18, 61, 3⟩,
  ⟨97, 103, 19, 67, 69⟩,
  ⟨104, 110, 20, 73, 4⟩,
  ⟨111, 117, 21, 83, 9⟩,
  ⟨118, 125, 22, 83, 3⟩,
  ⟨126, 133, 23, 83, 134⟩,
  ⟨134, 141, 24, 101, 14⟩,
  ⟨142, 150, 25, 107, 6⟩,
  ⟨151, 159, 26, 113, 7⟩,
  ⟨160, 168, 27, 127, 25⟩,
  ⟨169, 178, 28, 137, 39⟩,
  ⟨179, 188, 29, 139, 8⟩,
  ⟨189, 198, 30, 149, 19⟩,
  ⟨199, 209, 31, 167, 9⟩,
  ⟨210, 220, 32, 167, 9⟩,
  ⟨221, 231, 33, 173, 44⟩,
  ⟨232, 243, 35, 191, 9⟩,
  ⟨244, 255, 36, 199, 14⟩,
  ⟨256, 268, 37, 211, 44⟩] = true := by
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem explicitWitnessChunk2 : checkCRTRows 704 269 [
  ⟨269, 281, 38, 229, 25⟩,
  ⟨282, 294, 39, 239, 29⟩,
  ⟨295, 308, 41, 251, 14⟩,
  ⟨309, 322, 42, 257, 6⟩,
  ⟨323, 337, 43, 271, 3⟩,
  ⟨338, 352, 44, 277, 27⟩,
  ⟨353, 367, 46, 293, 8⟩,
  ⟨368, 383, 47, 311, 15⟩,
  ⟨384, 399, 48, 331, 14⟩,
  ⟨400, 416, 50, 347, 11⟩,
  ⟨417, 433, 51, 353, 24⟩,
  ⟨434, 451, 52, 379, 18⟩,
  ⟨452, 469, 54, 397, 11⟩,
  ⟨470, 488, 55, 421, 22⟩,
  ⟨489, 507, 57, 433, 46⟩,
  ⟨508, 527, 58, 449, 72⟩,
  ⟨528, 547, 60, 461, 14⟩,
  ⟨548, 568, 61, 467, 31⟩,
  ⟨569, 589, 63, 491, 15⟩,
  ⟨590, 611, 64, 509, 58⟩,
  ⟨612, 633, 66, 547, 1⟩,
  ⟨634, 656, 67, 569, 7⟩,
  ⟨657, 679, 69, 593, 2⟩,
  ⟨680, 703, 71, 613, 13⟩] = true := by
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem explicitWitnessChunk3 : checkCRTRows 1448 704 [
  ⟨704, 727, 72, 631, 30⟩,
  ⟨728, 752, 74, 643, 2⟩,
  ⟨753, 777, 76, 661, 42⟩,
  ⟨778, 803, 77, 691, 4⟩,
  ⟨804, 829, 79, 709, 20⟩,
  ⟨830, 856, 81, 743, 2⟩,
  ⟨857, 884, 82, 769, 1⟩,
  ⟨885, 912, 84, 809, 7⟩,
  ⟨913, 941, 86, 823, 5⟩,
  ⟨942, 970, 88, 853, 92⟩,
  ⟨971, 1000, 89, 877, 2⟩,
  ⟨1001, 1031, 91, 907, 11⟩,
  ⟨1032, 1062, 93, 941, 18⟩,
  ⟨1063, 1094, 95, 983, 33⟩,
  ⟨1095, 1126, 97, 1009, 14⟩,
  ⟨1127, 1159, 99, 1039, 84⟩,
  ⟨1160, 1193, 101, 1051, 23⟩,
  ⟨1194, 1227, 103, 1087, 5⟩,
  ⟨1228, 1262, 105, 1103, 14⟩,
  ⟨1263, 1298, 107, 1151, 6⟩,
  ⟨1299, 1334, 109, 1187, 79⟩,
  ⟨1335, 1371, 111, 1229, 78⟩,
  ⟨1372, 1409, 113, 1237, 4⟩,
  ⟨1410, 1447, 115, 1279, 9⟩] = true := by
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem explicitWitnessChunk4 : checkCRTRows 2584 1448 [
  ⟨1448, 1486, 117, 1303, 4⟩,
  ⟨1487, 1526, 119, 1373, 11⟩,
  ⟨1527, 1566, 121, 1427, 1⟩,
  ⟨1567, 1607, 123, 1453, 149⟩,
  ⟨1608, 1649, 125, 1489, 9⟩,
  ⟨1650, 1691, 127, 1531, 19⟩,
  ⟨1692, 1734, 129, 1559, 161⟩,
  ⟨1735, 1778, 132, 1607, 14⟩,
  ⟨1779, 1823, 134, 1627, 83⟩,
  ⟨1824, 1868, 136, 1693, 47⟩,
  ⟨1869, 1914, 138, 1709, 15⟩,
  ⟨1915, 1961, 141, 1777, 9⟩,
  ⟨1962, 2009, 143, 1801, 79⟩,
  ⟨2010, 2057, 145, 1871, 12⟩,
  ⟨2058, 2106, 147, 1907, 46⟩,
  ⟨2107, 2156, 150, 1973, 17⟩,
  ⟨2157, 2207, 152, 2011, 20⟩,
  ⟨2208, 2258, 154, 2039, 49⟩,
  ⟨2259, 2310, 157, 2087, 5⟩,
  ⟨2311, 2363, 159, 2143, 17⟩,
  ⟨2364, 2417, 162, 2213, 10⟩,
  ⟨2418, 2472, 164, 2281, 59⟩,
  ⟨2473, 2527, 166, 2339, 14⟩,
  ⟨2528, 2583, 169, 2347, 11⟩] = true := by
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem explicitWitnessChunk5 : checkCRTRows 4194 2584 [
  ⟨2584, 2640, 171, 2389, 15⟩,
  ⟨2641, 2698, 174, 2437, 25⟩,
  ⟨2699, 2757, 176, 2543, 5⟩,
  ⟨2758, 2816, 179, 2617, 38⟩,
  ⟨2817, 2876, 182, 2671, 20⟩,
  ⟨2877, 2937, 184, 2707, 30⟩,
  ⟨2938, 2999, 187, 2749, 13⟩,
  ⟨3000, 3062, 189, 2801, 55⟩,
  ⟨3063, 3126, 192, 2857, 40⟩,
  ⟨3127, 3191, 195, 2917, 9⟩,
  ⟨3192, 3257, 197, 2969, 94⟩,
  ⟨3258, 3323, 200, 3037, 28⟩,
  ⟨3324, 3390, 203, 3109, 40⟩,
  ⟨3391, 3458, 205, 3209, 5⟩,
  ⟨3459, 3527, 208, 3251, 126⟩,
  ⟨3528, 3597, 211, 3319, 64⟩,
  ⟨3598, 3668, 214, 3391, 7⟩,
  ⟨3669, 3740, 216, 3467, 20⟩,
  ⟨3741, 3813, 219, 3547, 8⟩,
  ⟨3814, 3887, 222, 3607, 75⟩,
  ⟨3888, 3962, 225, 3673, 46⟩,
  ⟨3963, 4038, 228, 3739, 101⟩,
  ⟨4039, 4115, 231, 3821, 37⟩,
  ⟨4116, 4193, 234, 3889, 293⟩] = true := by
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem explicitWitnessChunk6 : checkCRTRows 6355 4194 [
  ⟨4194, 4272, 236, 3943, 8⟩,
  ⟨4273, 4351, 239, 4051, 35⟩,
  ⟨4352, 4431, 242, 4111, 119⟩,
  ⟨4432, 4512, 245, 4159, 12⟩,
  ⟨4513, 4594, 248, 4259, 50⟩,
  ⟨4595, 4677, 251, 4337, 1⟩,
  ⟨4678, 4761, 254, 4441, 8⟩,
  ⟨4762, 4846, 257, 4513, 34⟩,
  ⟨4847, 4932, 260, 4583, 52⟩,
  ⟨4933, 5019, 263, 4651, 51⟩,
  ⟨5020, 5107, 266, 4783, 57⟩,
  ⟨5108, 5196, 269, 4877, 8⟩,
  ⟨5197, 5287, 273, 4943, 98⟩,
  ⟨5288, 5379, 276, 5003, 77⟩,
  ⟨5380, 5472, 279, 5051, 10⟩,
  ⟨5473, 5566, 282, 5179, 65⟩,
  ⟨5567, 5661, 285, 5281, 30⟩,
  ⟨5662, 5757, 289, 5407, 288⟩,
  ⟨5758, 5854, 292, 5479, 51⟩,
  ⟨5855, 5952, 295, 5573, 131⟩,
  ⟨5953, 6051, 298, 5683, 52⟩,
  ⟨6052, 6151, 302, 5743, 89⟩,
  ⟨6152, 6252, 305, 5851, 22⟩,
  ⟨6253, 6354, 308, 5923, 34⟩] = true := by
  decide +kernel

theorem solution (k : ℕ) (hlo : 7 ≤ k) (hhi : k < 6355) :
    ∃ n : ℕ, k + 1 < n ∧ n < Nat.lcmUpto k ∧
      ∀ p : ℕ, p.Prime → p ∣ n.choose k → k < p := by
  by_cases h0 : k < 62
  · exact checkCRTRows_sound explicitWitnessChunk0 (by omega) h0
  by_cases h1 : k < 269
  · exact checkCRTRows_sound explicitWitnessChunk1 (by omega) h1
  by_cases h2 : k < 704
  · exact checkCRTRows_sound explicitWitnessChunk2 (by omega) h2
  by_cases h3 : k < 1448
  · exact checkCRTRows_sound explicitWitnessChunk3 (by omega) h3
  by_cases h4 : k < 2584
  · exact checkCRTRows_sound explicitWitnessChunk4 (by omega) h4
  by_cases h5 : k < 4194
  · exact checkCRTRows_sound explicitWitnessChunk5 (by omega) h5
  exact checkCRTRows_sound explicitWitnessChunk6 (by omega) hhi

#print axioms solution
