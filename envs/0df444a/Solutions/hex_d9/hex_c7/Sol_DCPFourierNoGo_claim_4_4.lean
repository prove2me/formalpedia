-- Prove2me | solution 1 for DCPFourierNoGo.claim_4_4
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-08T12:36:57.213984+00:00
-- url     : https://prove2.me/submissions/1da48696-6c5f-4a1d-b886-fe5380243941

import Mathlib
import Definitions.hex_36.hex_b5.Def_DCPFourierNoGo_SimonStep3

open Finset

namespace DCPFourierNoGo

lemma c44_card_ne {α : Type} [Fintype α] [DecidableEq α] (a : α) :
    Fintype.card {x // x ≠ a} = Fintype.card α - 1 := by
  rw [Fintype.card_subtype, Finset.filter_ne' , Finset.card_erase_of_mem (mem_univ _), card_univ]

/-- If the low part `w mod M` of `w = (A+E) mod RM` is at least `E`, subtracting `E` does not
change `⌊· / M⌋`. -/
lemma c44_arith (A E M R : ℕ) (hM : 0 < M) (hR : 0 < R)
    (h : E ≤ ((A + E) % (R * M)) % M) :
    ((A + E) % (R * M)) / M = (A % (R * M)) / M := by
  set N := R * M with hN
  set w := (A + E) % N with hw
  have hNpos : 0 < N := Nat.mul_pos hR hM
  have hwN : w < N := Nat.mod_lt _ hNpos
  have hEw : E ≤ w := le_trans h (Nat.mod_le _ _)
  have hmod : (w - E) % N = A % N := by
    have h1 : w - E + E ≡ A + E [MOD N] := by
      rw [Nat.sub_add_cancel hEw]; exact Nat.mod_modEq _ _
    exact Nat.ModEq.add_right_cancel' E h1
  have hlt : w - E < N := lt_of_le_of_lt (Nat.sub_le _ _) hwN
  rw [← hmod, Nat.mod_eq_of_lt hlt]
  have hdecomp : w - E = (w % M - E) + M * (w / M) := by
    have := Nat.mod_add_div w M
    omega
  have hsmall : w % M - E < M := lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt w hM)
  rw [hdecomp, Nat.add_mul_div_left _ _ hM, Nat.div_eq_of_lt hsmall, zero_add]

lemma c44_topBits_val (r n : ℕ) (hrn : r ≤ n) (v : ZMod (2 ^ n)) :
    (topBits r n v).val = v.val / 2 ^ (n - r) := by
  simp only [topBits]
  have : (2 : ℕ) ^ n = 2 ^ r * 2 ^ (n - r) := by rw [← pow_add]; congr 1; omega
  calc 2 ^ r * v.val / 2 ^ n = 2 ^ r * v.val / (2 ^ r * 2 ^ (n - r)) := by rw [← this]
    _ = v.val / 2 ^ (n - r) := Nat.mul_div_mul_left _ _ (by positivity)

/-- A mismatch in block `i` forces the exact block inner product to fall just above a multiple
of `M = 2^{n-r}`, within `s·2^ℓ`, and forces the string to be nonzero. -/
lemma c44_mismatch {r ℓ n L s : ℕ} (hrn : r ≤ n) (y : Coord L s → ZMod (2 ^ n)) (i : Fin L)
    (bi : Fin s → Bool)
    (hne : exactSummary r y (fun c => if c.1 = i then bi c.2 else false) i ≠
      reconSummary r ℓ y (fun c => if c.1 = i then bi c.2 else false) i) :
    (∃ t, bi t = true) ∧
      (∑ t : Fin s, if bi t then y (i, t) else 0).val % 2 ^ (n - r) < s * 2 ^ ℓ := by
  set S := (univ : Finset (Fin s)).filter (fun t => bi t = true) with hS
  set A := ∑ t ∈ S, 2 ^ ℓ * ((y (i, t)).val / 2 ^ ℓ) with hA
  set E := ∑ t ∈ S, (y (i, t)).val % 2 ^ ℓ with hE
  have hv : (∑ t : Fin s, if bi t then y (i, t) else 0) = ((A + E : ℕ) : ZMod (2 ^ n)) := by
    rw [hA, hE, ← Finset.sum_add_distrib, Nat.cast_sum, Finset.sum_ite, Finset.sum_const_zero,
      add_zero]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [Nat.div_add_mod, ZMod.natCast_zmod_val]
  have hrec : (∑ t : Fin s, if bi t then
      (((2 ^ ℓ * (digest ℓ n (y (i, t))).val : ℕ)) : ZMod (2 ^ n)) else 0) =
      ((A : ℕ) : ZMod (2 ^ n)) := by
    rw [hA, Nat.cast_sum, Finset.sum_ite, Finset.sum_const_zero, add_zero]
    rfl
  have hex : exactSummary r y (fun c => if c.1 = i then bi c.2 else false) i =
      topBits r n ((A + E : ℕ) : ZMod (2 ^ n)) := by
    simp only [exactSummary, blockIP, if_true]
    rw [← hv]
  have hre : reconSummary r ℓ y (fun c => if c.1 = i then bi c.2 else false) i =
      topBits r n ((A : ℕ) : ZMod (2 ^ n)) := by
    simp only [reconSummary, if_true]
    rw [← hrec]
  rw [hex, hre] at hne
  have hN : (2 : ℕ) ^ n = 2 ^ r * 2 ^ (n - r) := by rw [← pow_add]; congr 1; omega
  have hlow : ((A + E) % 2 ^ n) % 2 ^ (n - r) < E := by
    by_contra hcon
    apply hne
    apply Fin.ext
    rw [c44_topBits_val r n hrn, c44_topBits_val r n hrn, ZMod.val_natCast, ZMod.val_natCast, hN]
    rw [hN] at hcon
    exact c44_arith A E _ _ (by positivity) (by positivity) (not_lt.1 hcon)
  have hEle : E ≤ s * 2 ^ ℓ := by
    calc E ≤ ∑ t ∈ S, 2 ^ ℓ :=
          Finset.sum_le_sum (fun t _ => (Nat.mod_lt _ (by positivity)).le)
      _ ≤ ∑ t : Fin s, 2 ^ ℓ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ = s * 2 ^ ℓ := by simp
  refine ⟨?_, ?_⟩
  · by_contra hno
    push Not at hno
    have hSe : S = ∅ := by
      rw [hS, Finset.filter_eq_empty_iff]; intro t _; simp [hno t]
    have : E = 0 := by rw [hE, hSe, Finset.sum_empty]
    omega
  · rw [hv, ZMod.val_natCast]; omega

/-- At most `2^r · K` residues `v ∈ ℤ_{2^n}` have `v mod 2^{n-r} < K`. -/
lemma c44_count_low (r n K : ℕ) (hrn : r ≤ n) :
    ((univ : Finset (ZMod (2 ^ n))).filter (fun v => v.val % 2 ^ (n - r) < K)).card ≤
      2 ^ r * K := by
  have hN : (2 : ℕ) ^ n = 2 ^ r * 2 ^ (n - r) := by rw [← pow_add]; congr 1; omega
  have hsub : (univ : Finset (ZMod (2 ^ n))).filter (fun v => v.val % 2 ^ (n - r) < K) ⊆
      (range (2 ^ r) ×ˢ range K).image
        (fun p : ℕ × ℕ => ((p.1 * 2 ^ (n - r) + p.2 : ℕ) : ZMod (2 ^ n))) := by
    intro v hv
    rw [Finset.mem_filter] at hv
    rw [Finset.mem_image]
    refine ⟨(v.val / 2 ^ (n - r), v.val % 2 ^ (n - r)), ?_, ?_⟩
    · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
      refine ⟨?_, hv.2⟩
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← hN]
      exact ZMod.val_lt v
    · simp only
      rw [Nat.div_add_mod', ZMod.natCast_zmod_val]
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ (range (2 ^ r) ×ˢ range K).card := Finset.card_image_le
    _ = 2 ^ r * K := by rw [Finset.card_product, Finset.card_range, Finset.card_range]

/-- For a nonzero string `bi`, the block inner product of a uniform `y` is uniform:
the number of `y` whose block sum satisfies `P` is `#P · N^{m-1}`, here as an upper bound. -/
lemma c44_count_uniform {n L s : ℕ} (i : Fin L) (bi : Fin s → Bool) (t0 : Fin s)
    (ht0 : bi t0 = true) (P : ZMod (2 ^ n) → Prop) [DecidablePred P] :
    ((univ : Finset (Coord L s → ZMod (2 ^ n))).filter
        (fun y => P (∑ t : Fin s, if bi t then y (i, t) else 0))).card * 2 ^ n ≤
      ((univ : Finset (ZMod (2 ^ n))).filter P).card * (2 ^ n) ^ (L * s) := by
  classical
  set c0 : Coord L s := (i, t0) with hc0
  let f : (Coord L s → ZMod (2 ^ n)) → ZMod (2 ^ n) × ({c // c ≠ c0} → ZMod (2 ^ n)) :=
    fun y => (∑ t : Fin s, if bi t then y (i, t) else 0, fun c => y c.1)
  have hinj : Set.InjOn f ((univ : Finset (Coord L s → ZMod (2 ^ n))).filter
        (fun y => P (∑ t : Fin s, if bi t then y (i, t) else 0)) : Set _) := by
    intro y1 _ y2 _ hf
    simp only [f, Prod.mk.injEq] at hf
    obtain ⟨hsum, hrest⟩ := hf
    funext c
    by_cases hc : c = c0
    · subst hc
      rw [← Finset.add_sum_erase _ _ (mem_univ t0), ← Finset.add_sum_erase _ _ (mem_univ t0)]
        at hsum
      have herase : (∑ x ∈ (univ : Finset (Fin s)).erase t0, if bi x then y1 (i, x) else 0) =
          ∑ x ∈ (univ : Finset (Fin s)).erase t0, if bi x then y2 (i, x) else 0 := by
        refine Finset.sum_congr rfl (fun t ht => ?_)
        have htne : (i, t) ≠ (i, t0) := by
          intro h; exact (Finset.mem_erase.1 ht).1 (Prod.mk.inj h).2
        rw [congrFun hrest ⟨(i, t), htne⟩]
      rw [herase] at hsum
      have := add_right_cancel hsum
      simpa [ht0] using this
    · exact congrFun hrest ⟨c, hc⟩
  have hmaps : ∀ y ∈ (univ : Finset (Coord L s → ZMod (2 ^ n))).filter
        (fun y => P (∑ t : Fin s, if bi t then y (i, t) else 0)),
      f y ∈ ((univ : Finset (ZMod (2 ^ n))).filter P) ×ˢ
        (univ : Finset ({c // c ≠ c0} → ZMod (2 ^ n))) := by
    intro y hy
    rw [Finset.mem_filter] at hy
    rw [Finset.mem_product, Finset.mem_filter]
    exact ⟨⟨mem_univ _, hy.2⟩, mem_univ _⟩
  have hcard := Finset.card_le_card_of_injOn f hmaps hinj
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, ZMod.card, c44_card_ne,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hcard
  have hLs : 1 ≤ L * s := Nat.one_le_iff_ne_zero.2
    (Nat.mul_ne_zero (Fin.pos i).ne' (Fin.pos t0).ne')
  calc _ ≤ ((univ : Finset (ZMod (2 ^ n))).filter P).card * (2 ^ n) ^ (L * s - 1) * 2 ^ n :=
        Nat.mul_le_mul_right _ hcard
    _ = _ := by
      rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hLs]

/-- Counting form of Claim 4.4: `#BAD · N ≤ L · 2^s · 2^r · s·2^ℓ · N^m`. -/
lemma c44_count (r ℓ n L s : ℕ) (hrn : r ≤ n) [DecidablePred (· ∈ BAD (n := n) (L := L) (s := s) r ℓ)] :
    ((univ : Finset (Coord L s → ZMod (2 ^ n))).filter (· ∈ BAD r ℓ)).card * 2 ^ n ≤
      L * 2 ^ s * (2 ^ r * (s * 2 ^ ℓ)) * (2 ^ n) ^ (L * s) := by
  classical
  set T : Finset (Fin L × (Fin s → Bool)) :=
    (univ : Finset (Fin L)) ×ˢ (univ : Finset (Fin s → Bool)).filter (fun bi => ∃ t, bi t = true)
    with hT
  set G : Fin L × (Fin s → Bool) → Finset (Coord L s → ZMod (2 ^ n)) := fun p =>
    (univ : Finset (Coord L s → ZMod (2 ^ n))).filter
      (fun y => (∑ t : Fin s, if p.2 t then y (p.1, t) else 0).val % 2 ^ (n - r) < s * 2 ^ ℓ)
    with hG
  have hsub : (univ : Finset (Coord L s → ZMod (2 ^ n))).filter (· ∈ BAD r ℓ) ⊆ T.biUnion G := by
    intro y hy
    rw [Finset.mem_filter] at hy
    obtain ⟨i, bi, hne⟩ := hy.2
    obtain ⟨hnz, hlow⟩ := c44_mismatch hrn y i bi hne
    rw [Finset.mem_biUnion]
    refine ⟨(i, bi), ?_, ?_⟩
    · rw [hT, Finset.mem_product, Finset.mem_filter]
      exact ⟨mem_univ _, mem_univ _, hnz⟩
    · rw [hG, Finset.mem_filter]; exact ⟨mem_univ _, hlow⟩
  have hTcard : T.card ≤ L * 2 ^ s := by
    rw [hT, Finset.card_product, Finset.card_univ, Fintype.card_fin]
    refine Nat.mul_le_mul_left _ ?_
    calc _ ≤ (univ : Finset (Fin s → Bool)).card := Finset.card_filter_le _ _
      _ = 2 ^ s := by simp
  have hterm : ∀ p ∈ T, (G p).card * 2 ^ n ≤ 2 ^ r * (s * 2 ^ ℓ) * (2 ^ n) ^ (L * s) := by
    intro p hp
    rw [hT, Finset.mem_product, Finset.mem_filter] at hp
    obtain ⟨t0, ht0⟩ := hp.2.2
    calc (G p).card * 2 ^ n ≤ ((univ : Finset (ZMod (2 ^ n))).filter
          (fun v => v.val % 2 ^ (n - r) < s * 2 ^ ℓ)).card * (2 ^ n) ^ (L * s) :=
          c44_count_uniform p.1 p.2 t0 ht0 (fun v => v.val % 2 ^ (n - r) < s * 2 ^ ℓ)
      _ ≤ _ := Nat.mul_le_mul_right _ (c44_count_low r n _ hrn)
  calc _ ≤ (T.biUnion G).card * 2 ^ n := Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
    _ ≤ (∑ p ∈ T, (G p).card) * 2 ^ n := Nat.mul_le_mul_right _ Finset.card_biUnion_le
    _ = ∑ p ∈ T, (G p).card * 2 ^ n := Finset.sum_mul _ _ _
    _ ≤ ∑ p ∈ T, 2 ^ r * (s * 2 ^ ℓ) * (2 ^ n) ^ (L * s) := Finset.sum_le_sum hterm
    _ = T.card * (2 ^ r * (s * 2 ^ ℓ) * (2 ^ n) ^ (L * s)) := by
      rw [Finset.sum_const, smul_eq_mul]
    _ ≤ L * 2 ^ s * (2 ^ r * (s * 2 ^ ℓ) * (2 ^ n) ^ (L * s)) := Nat.mul_le_mul_right _ hTcard
    _ = _ := by ring

/-- **Claim 4.4** (p. 10). -/
theorem claim_4_4_main (n L s r ℓ : ℕ) (c : ℝ) (hn : 1 ≤ n) (hr : 2 ^ r ≤ n)
    (hs : (2 : ℝ) ^ s ≤ (n : ℝ) ^ c) :
    badProb r ℓ n L s ≤
      ((L * s : ℕ) : ℝ) * (n : ℝ) ^ (c + 1) * (2 : ℝ) ^ ℓ / (2 : ℝ) ^ n := by
  classical
  have hrn : r ≤ n := by
    have h1 : 2 ^ r < 2 ^ n := lt_of_le_of_lt hr Nat.lt_two_pow_self
    exact ((Nat.pow_lt_pow_iff_right (by norm_num)).1 h1).le
  have key := c44_count r ℓ n L s hrn
  have hkeyR : (((univ : Finset (Coord L s → ZMod (2 ^ n))).filter (· ∈ BAD r ℓ)).card : ℝ) *
      (2 : ℝ) ^ n ≤ ((L : ℝ) * 2 ^ s * (2 ^ r * (s * 2 ^ ℓ))) * ((2 : ℝ) ^ n) ^ (L * s) := by
    exact_mod_cast key
  have hcardR : ((Fintype.card (Coord L s → ZMod (2 ^ n)) : ℕ) : ℝ) = ((2 : ℝ) ^ n) ^ (L * s) := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    push_cast; ring
  have hNpos : (0 : ℝ) < 2 ^ n := by positivity
  have hstep1 : badProb r ℓ n L s ≤ (L : ℝ) * 2 ^ s * (2 ^ r * (s * 2 ^ ℓ)) / 2 ^ n := by
    unfold badProb
    rw [hcardR, div_le_div_iff₀ (by positivity) hNpos]
    convert hkeyR using 1
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hrR : (2 : ℝ) ^ r ≤ n := by exact_mod_cast hr
  have hpow : (n : ℝ) ^ (c + 1) = (n : ℝ) ^ c * n := by
    rw [Real.rpow_add hnR, Real.rpow_one]
  have hprod : (2 : ℝ) ^ s * 2 ^ r ≤ (n : ℝ) ^ c * n :=
    mul_le_mul hs hrR (by positivity) (Real.rpow_nonneg hnR.le c)
  refine le_trans hstep1 (div_le_div_of_nonneg_right ?_ hNpos.le)
  rw [hpow]
  push_cast
  have hLs : (0 : ℝ) ≤ (L : ℝ) * s * 2 ^ ℓ := by positivity
  calc (L : ℝ) * 2 ^ s * (2 ^ r * (s * 2 ^ ℓ)) = ((L : ℝ) * s * 2 ^ ℓ) * (2 ^ s * 2 ^ r) := by ring
    _ ≤ ((L : ℝ) * s * 2 ^ ℓ) * ((n : ℝ) ^ c * n) := mul_le_mul_of_nonneg_left hprod hLs
    _ = (L : ℝ) * s * ((n : ℝ) ^ c * n) * 2 ^ ℓ := by ring

end DCPFourierNoGo

theorem solution (n L s r ℓ : ℕ) (c : ℝ) (hn : 1 ≤ n) (_hℓ : ℓ ≤ n) (hr : 2 ^ r ≤ n)
    (hs : (2 : ℝ) ^ s ≤ (n : ℝ) ^ c) :
    DCPFourierNoGo.badProb r ℓ n L s ≤
      ((L * s : ℕ) : ℝ) * (n : ℝ) ^ (c + 1) * (2 : ℝ) ^ ℓ / (2 : ℝ) ^ n :=
  DCPFourierNoGo.claim_4_4_main n L s r ℓ c hn hr hs
