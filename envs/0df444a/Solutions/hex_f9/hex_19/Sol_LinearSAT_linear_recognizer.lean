-- Prove2me | solution 1 for LinearSAT.linear_recognizer
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-12-19T14:35:34.588047+00:00
-- url     : https://prove2.me/submissions/38c06bb3-f436-4a6d-85a5-bcd4508fcaa7

import Definitions.hex_80.hex_38.Def_LinearSAT_Search
import Mathlib

namespace LinearSATRec

open AtlasA AtlasA.RAM LinearSAT

/-!
Standalone proof of `LinearSAT.linear_recognizer`: `WellFormed ∈ DTIME (fun n => n)`.

We build a 13-state streaming word-RAM recognizer (`factor = 4`, `restricted false false false false false`)
with zero memory accesses, zero multiplication/division, and a single bit-reader loop consuming one bit
of `packed w x` per iteration in `O(1)` instructions using `msbMask = ~~~((~~~0) >>> 1)` and `mask >>> 1`.
-/

private inductive RecRes where
  | ok (st need rem : Nat)
  | done
  | fail
  deriving DecidableEq

private def dfaStep (st need rem : Nat) (b : Bool) : RecRes :=
  match st with
  | 0 => if b then .ok 1 need rem else .fail
  | 1 => if b then .ok 3 need rem else .ok 2 need rem
  | 2 => if b then .ok 9 (need - 1) 1 else .ok 7 (need - 1) 0
  | 3 => if b then .ok 10 need rem else .ok 4 need rem
  | 4 => if b then .ok 5 need rem else .fail
  | 5 => if b then .ok 0 (need + 1) rem else .ok 0 need rem
  | 6 => if b then .fail else .ok 0 (need + 1) rem
  | 7 => if b then .ok 7 need (rem + 1)
         else if rem = 0 then .fail
         else if rem = 1 then .ok 9 need 1
         else .ok 8 need rem
  | 8 => if b then .ok 9 need (rem - 1) else .fail
  | 9 => if rem - 1 = 0 then
           if need = 0 then .done else .ok 0 need 0
         else .ok 9 need (rem - 1)
  | 10 => if b then .fail else .ok 11 need rem
  | 11 => if b then .ok 12 need rem else .fail
  | 12 => if b then .fail else .ok 6 need rem
  | _ => .fail

private def runDFA : RecRes → Bits → Bool
  | .fail, _ => false
  | .done, [] => true
  | .done, _ :: _ => false
  | .ok _ _ _, [] => false
  | .ok st need rem, b :: rest => runDFA (dfaStep st need rem b) rest

/-! ### Part 1: Binary encoding `bin` and `unsigned` round-trip -/

private lemma unsigned_append (xs ys : Bits) :
    unsigned (xs ++ ys) = unsigned xs * 2 ^ ys.length + unsigned ys := by
  have hgen : ∀ (a : Nat) (zs : Bits),
      zs.foldl (fun z b => 2 * z + b.toNat) a = a * 2 ^ zs.length + unsigned zs := by
    intro a zs
    induction zs generalizing a with
    | nil => simp [unsigned]
    | cons b bs ih =>
      simp only [List.foldl_cons, List.length_cons, unsigned]
      rw [ih (2 * a + b.toNat), ih (2 * 0 + b.toNat)]
      ring
  unfold unsigned
  rw [List.foldl_append]
  exact hgen (unsigned xs) ys

private lemma unsigned_lt_two_pow (xs : Bits) : unsigned xs < 2 ^ xs.length := by
  induction xs with
  | nil => simp [unsigned]
  | cons b bs ih =>
    have h1 : unsigned (b :: bs) = b.toNat * 2 ^ bs.length + unsigned bs := by
      have := unsigned_append [b] bs
      simpa [unsigned] using this
    rw [h1, List.length_cons, pow_succ']
    cases b <;> simp <;> omega

private lemma unsigned_testBit (xs : Bits) (j : Nat) (hj : j < xs.length) :
    (unsigned xs).testBit j = xs[xs.length - 1 - j]'(by omega) := by
  induction xs generalizing j with
  | nil => simp at hj
  | cons b bs ih =>
    have h1 : unsigned (b :: bs) = b.toNat * 2 ^ bs.length + unsigned bs := by
      have := unsigned_append [b] bs
      simpa [unsigned] using this
    rw [h1]
    have hlt := unsigned_lt_two_pow bs
    by_cases hjb : j < bs.length
    · have hbit : (b.toNat * 2 ^ bs.length + unsigned bs).testBit j = (unsigned bs).testBit j := by
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
        have hpow : 2 ^ bs.length = 2 ^ j * 2 ^ (bs.length - j) := by
          rw [← pow_add, Nat.add_sub_of_le (le_of_lt hjb)]
        have h2 : 2 ∣ 2 ^ (bs.length - j) := dvd_pow_self 2 (by omega)
        rcases h2 with ⟨t, ht⟩
        have hdiv : (b.toNat * 2 ^ bs.length + unsigned bs) / 2 ^ j =
            b.toNat * (2 * t) + unsigned bs / 2 ^ j := by
          rw [hpow, ht, ← mul_assoc,
              show b.toNat * 2 ^ j * (2 * t) = 2 ^ j * (b.toNat * (2 * t)) by ring]
          rw [Nat.mul_add_div (Nat.two_pow_pos j)]
        rw [hdiv]
        have hmod : (b.toNat * (2 * t) + unsigned bs / 2 ^ j) % 2 = (unsigned bs / 2 ^ j) % 2 := by
          rw [show b.toNat * (2 * t) = 2 * (b.toNat * t) by ring, Nat.mul_add_mod]
        rw [hmod]
      rw [hbit, ih j hjb]
      have hidx : (b :: bs).length - 1 - j = (bs.length - 1 - j) + 1 := by simp; omega
      simp only [hidx, List.getElem_cons_succ]
    · have hjeq : j = bs.length := by simp at hj; omega
      subst hjeq
      have hdiv : (b.toNat * 2 ^ bs.length + unsigned bs) / 2 ^ bs.length = b.toNat := by
        rw [show b.toNat * 2 ^ bs.length = 2 ^ bs.length * b.toNat by ring,
            Nat.mul_add_div (Nat.two_pow_pos bs.length), Nat.div_eq_of_lt hlt, add_zero]
      rw [Nat.testBit_eq_decide_div_mod_eq, hdiv]
      have hidx : (b :: bs).length - 1 - bs.length = 0 := by simp
      simp only [hidx, List.getElem_cons_zero]
      cases b <;> decide

private lemma bin_length_pos (k : Nat) : 1 ≤ (bin k).length := by
  unfold bin; simp

private lemma bin_head_true {k : Nat} (hk : 2 ≤ k) : (bin k).head? = some true := by
  unfold bin
  rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.map_cons, List.head?_cons]
  congr 1
  exact Nat.testBit_log2 (by omega)

private lemma bin_unsigned_eq {bs : Bits} (hlen : 1 ≤ bs.length)
    (hcanon : bs.length = 1 ∨ bs.head? = some true) :
    bin (unsigned bs) = bs := by
  rcases hcanon with h1 | hhd
  · rcases bs with _ | ⟨b, tl⟩
    · simp at h1
    · have htl : tl = [] := List.eq_nil_of_length_eq_zero (by simpa using h1)
      subst htl
      cases b <;> decide
  · rcases bs with _ | ⟨b, tl⟩
    · simp at hhd
    · simp only [List.head?_cons, Option.some.injEq] at hhd
      subst hhd
      have hu : unsigned (true :: tl) = 2 ^ tl.length + unsigned tl := by
        have := unsigned_append [true] tl
        simpa [unsigned] using this
      have hlt := unsigned_lt_two_pow tl
      have hge : 2 ^ tl.length ≤ unsigned (true :: tl) := by omega
      have hlt2 : unsigned (true :: tl) < 2 ^ (tl.length + 1) := by rw [pow_succ']; omega
      have hlog : (unsigned (true :: tl)).log2 = tl.length := by
        have hne : unsigned (true :: tl) ≠ 0 := by
          have : 0 < 2 ^ tl.length := by positivity
          omega
        have h1 := (Nat.le_log2 hne).mpr hge
        have h2 := (Nat.log2_lt hne).mpr hlt2
        omega
      unfold bin
      rw [hlog]
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        have hilt : i < tl.length + 1 := by simp at hi2; omega
        rw [List.getElem_map, List.getElem_reverse]
        simp only [List.length_range, List.getElem_range]
        rw [unsigned_testBit (true :: tl) (tl.length + 1 - 1 - i) (by simp)]
        congr 1
        simp only [List.length_cons]
        omega

/-! ### Part 2: Completeness and soundness of `runDFA` for `WellFormed` -/

private lemma runDFA_ones (need r : Nat) : ∀ (k : Nat) (rest : Bits),
    runDFA (.ok 7 need r) (List.replicate k true ++ rest) = runDFA (.ok 7 need (r + k)) rest
  | 0, rest => by simp
  | k + 1, rest => by
    simp only [List.replicate_succ, List.cons_append, runDFA, dfaStep, ↓reduceIte]
    rw [runDFA_ones need (r + 1) k rest]
    congr 2; omega

private lemma runDFA_payload (need : Nat) : ∀ (bs rest : Bits),
    1 ≤ bs.length →
    runDFA (.ok 9 need bs.length) (bs ++ rest) =
      runDFA (if need = 0 then .done else .ok 0 need 0) rest
  | [], _, h => by simp at h
  | [b], rest, _ => by
    simp only [List.length_singleton, List.singleton_append, runDFA, dfaStep, Nat.sub_self, ↓reduceIte]
  | b1 :: b2 :: bs, rest, _ => by
    simp only [List.length_cons, List.cons_append, runDFA, dfaStep]
    have hne : (bs.length + 1 + 1 - 1) ≠ 0 := by omega
    rw [if_neg hne]
    have hsub : bs.length + 1 + 1 - 1 = (b2 :: bs).length := by simp
    rw [hsub]
    exact runDFA_payload need (b2 :: bs) rest (by simp)

private lemma runDFA_codeNat (k need : Nat) (rest : Bits) :
    runDFA (.ok 7 need 0) (codeNat k ++ rest) =
      runDFA (if need = 0 then .done else .ok 0 need 0) rest := by
  unfold codeNat pack
  rw [List.append_assoc, runDFA_ones need 0 (bin k).length (false :: bin k ++ rest), zero_add]
  simp only [List.cons_append, runDFA, dfaStep, Bool.false_eq_true, ↓reduceIte]
  have hlen := bin_length_pos k
  rw [if_neg (by omega)]
  by_cases h1 : (bin k).length = 1
  · rw [if_pos h1, ← h1]
    exact runDFA_payload need (bin k) rest hlen
  · rw [if_neg h1]
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have : k = 0 ∨ k = 1 := by omega
      rcases this with rfl | rfl <;> exact h1 (by decide)
    have hhd := bin_head_true hk2
    rcases hbin : bin k with _ | ⟨b0, tl⟩
    · rw [hbin] at hlen; simp at hlen
    · rw [hbin] at hhd h1
      simp only [List.head?_cons, Option.some.injEq] at hhd
      subst hhd
      simp only [List.cons_append, runDFA, dfaStep, ↓reduceIte, List.length_cons]
      have htl_pos : 1 ≤ tl.length := by simp only [List.length_cons] at h1; omega
      have hsub : tl.length + 1 - 1 = tl.length := by omega
      rw [hsub]
      exact runDFA_payload need tl rest htl_pos

private lemma runDFA_enc (f : BF) : ∀ (need : Nat) (rest : Bits),
    runDFA (.ok 0 (need + 1) 0) (f.enc ++ rest) =
      runDFA (if need = 0 then .done else .ok 0 need 0) rest := by
  induction f with
  | var i =>
    intro need rest
    have h0 : codeNat 0 = [true, false, false] := by decide
    simp only [BF.enc, h0, List.cons_append, List.nil_append,
               runDFA, dfaStep, ↓reduceIte, Bool.false_eq_true, Nat.add_sub_cancel]
    exact runDFA_codeNat i need rest
  | const b =>
    intro need rest
    have h1 : codeNat 1 = [true, false, true] := by decide
    simp only [BF.enc, h1, List.cons_append, List.nil_append,
               runDFA, dfaStep, ↓reduceIte, Bool.false_eq_true, Nat.add_sub_cancel, Nat.sub_self]
  | neg p ih =>
    intro need rest
    have h2 : codeNat 2 = [true, true, false, true, false] := by decide
    simp only [BF.enc, h2, List.cons_append, List.nil_append,
               runDFA, dfaStep, ↓reduceIte, Bool.false_eq_true]
    exact ih need rest
  | both p q ihp ihq =>
    intro need rest
    have h3 : codeNat 3 = [true, true, false, true, true] := by decide
    simp only [BF.enc, h3, List.append_assoc, List.cons_append, List.nil_append,
               runDFA, dfaStep, ↓reduceIte, Bool.false_eq_true]
    rw [ihp (need + 1) (q.enc ++ rest)]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    exact ihq need rest
  | either p q ihp ihq =>
    intro need rest
    have h4 : codeNat 4 = [true, true, true, false, true, false, false] := by decide
    simp only [BF.enc, h4, List.append_assoc, List.cons_append, List.nil_append,
               runDFA, dfaStep, ↓reduceIte, Bool.false_eq_true]
    rw [ihp (need + 1) (q.enc ++ rest)]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    exact ihq need rest

private lemma runDFA_payload_sound (need : Nat) : ∀ (rem : Nat) (xs : Bits),
    1 ≤ rem → runDFA (.ok 9 need rem) xs = true →
    ∃ (bs rest : Bits), bs.length = rem ∧ xs = bs ++ rest ∧
      runDFA (if need = 0 then .done else .ok 0 need 0) rest = true
  | 0, _, h, _ => by omega
  | 1, [], _, h => by simp [runDFA] at h
  | 1, b :: rest, _, h => by
    simp only [runDFA, dfaStep, Nat.sub_self, ↓reduceIte] at h
    exact ⟨[b], rest, rfl, rfl, h⟩
  | rem + 2, [], _, h => by simp [runDFA] at h
  | rem + 2, b :: rest, _, h => by
    simp only [runDFA, dfaStep] at h
    have hne : rem + 2 - 1 ≠ 0 := by omega
    rw [if_neg hne] at h
    have hsub : rem + 2 - 1 = rem + 1 := by omega
    rw [hsub] at h
    obtain ⟨bs, rest', hlen, hxs, hrun⟩ := runDFA_payload_sound need (rem + 1) rest (by omega) h
    exact ⟨b :: bs, rest', by simp [hlen], by rw [hxs]; rfl, hrun⟩

private lemma runDFA_codeNat_sound (need : Nat) : ∀ (xs : Bits) (r : Nat),
    runDFA (.ok 7 need r) xs = true →
    ∃ (L : Nat) (bs rest : Bits), 1 ≤ r + L ∧ bs.length = r + L ∧
      (r + L = 1 ∨ bs.head? = some true) ∧
      xs = List.replicate L true ++ false :: bs ++ rest ∧
      runDFA (if need = 0 then .done else .ok 0 need 0) rest = true
  | [], _, h => by simp [runDFA] at h
  | true :: xs, r, h => by
    simp only [runDFA, dfaStep, ↓reduceIte] at h
    obtain ⟨L, bs, rest, h1, hlen, hcan, hxs, hrun⟩ := runDFA_codeNat_sound need xs (r + 1) h
    refine ⟨L + 1, bs, rest, by omega, by omega, by rwa [show r + (L + 1) = r + 1 + L by omega], ?_, hrun⟩
    rw [hxs]; simp [List.replicate_succ]
  | false :: xs, r, h => by
    simp only [runDFA, dfaStep, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hr0 : r = 0
    · rw [if_pos hr0] at h; simp [runDFA] at h
    · rw [if_neg hr0] at h
      by_cases hr1 : r = 1
      · rw [if_pos hr1] at h
        obtain ⟨bs, rest, hlen, hxs, hrun⟩ := runDFA_payload_sound need 1 xs (by omega) h
        exact ⟨0, bs, rest, by omega, by omega, Or.inl (by omega), by simp [hxs], hrun⟩
      · rw [if_neg hr1] at h
        rcases xs with _ | ⟨b0, xs'⟩
        · simp [runDFA] at h
        · cases b0 with
          | false => simp [runDFA, dfaStep] at h
          | true =>
            simp only [runDFA, dfaStep, ↓reduceIte] at h
            obtain ⟨bs, rest, hlen, hxs, hrun⟩ := runDFA_payload_sound need (r - 1) xs' (by omega) h
            refine ⟨0, true :: bs, rest, by omega, by simp [hlen]; omega, Or.inr rfl, ?_, hrun⟩
            simp [hxs]

private lemma runDFA_sound : ∀ (n : Nat) (xs : Bits) (need : Nat),
    xs.length ≤ n → 1 ≤ need → runDFA (.ok 0 need 0) xs = true →
    ∃ fs : List BF, fs.length = need ∧ fs.flatMap BF.enc = xs
  | 0, [], _, _, _, h => by simp [runDFA] at h
  | 0, _ :: _, _, hle, _, _ => by simp at hle
  | n + 1, [], _, _, _, h => by simp [runDFA] at h
  | n + 1, false :: _, _, _, _, h => by simp [runDFA, dfaStep] at h
  | n + 1, true :: [], _, _, _, h => by simp [runDFA, dfaStep] at h
  | n + 1, true :: false :: [], _, _, _, h => by simp [runDFA, dfaStep] at h
  | n + 1, true :: false :: false :: rest, need, hle, hneed, h => by
    simp only [runDFA, dfaStep, ↓reduceIte, Bool.false_eq_true] at h
    obtain ⟨L, bs, rest', hL1, hlen, hcan, hrest, hrun⟩ := runDFA_codeNat_sound (need - 1) rest 0 h
    simp only [zero_add] at hL1 hlen hcan
    have hcode : codeNat (unsigned bs) = List.replicate L true ++ false :: bs := by
      unfold codeNat pack
      rw [bin_unsigned_eq (by omega) (by rw [hlen]; exact hcan), hlen]
    have h0 : codeNat 0 = [true, false, false] := by decide
    by_cases h1 : need = 1
    · subst h1
      simp only [Nat.sub_self, ↓reduceIte] at hrun
      have hnil : rest' = [] := by cases rest' with | nil => rfl | cons _ _ => simp [runDFA] at hrun
      subst hnil
      refine ⟨[BF.var (unsigned bs)], rfl, ?_⟩
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, BF.enc, h0, hcode, hrest]
      simp
    · rw [if_neg (by omega)] at hrun
      have hlen_rest' : rest'.length ≤ n := by
        have hlen_r : rest.length = L + 1 + bs.length + rest'.length := by
          rw [hrest]; simp; omega
        simp at hle; omega
      obtain ⟨fs, hfs_len, hfs_enc⟩ := runDFA_sound n rest' (need - 1) hlen_rest' (by omega) hrun
      refine ⟨BF.var (unsigned bs) :: fs, by simp [hfs_len]; omega, ?_⟩
      simp only [List.flatMap_cons, BF.enc, h0, hcode, hfs_enc, hrest]
      simp
  | n + 1, true :: false :: true :: rest, need, hle, hneed, h => by
    simp only [runDFA, dfaStep, ↓reduceIte, Bool.false_eq_true] at h
    rcases rest with _ | ⟨b, rest'⟩
    · simp [runDFA] at h
    · simp only [runDFA, dfaStep, Nat.sub_self, ↓reduceIte] at h
      have h1code : codeNat 1 = [true, false, true] := by decide
      by_cases h1 : need = 1
      · subst h1
        simp only [Nat.sub_self, ↓reduceIte] at h
        have hnil : rest' = [] := by cases rest' with | nil => rfl | cons _ _ => simp [runDFA] at h
        subst hnil
        refine ⟨[BF.const b], rfl, ?_⟩
        simp [BF.enc, h1code]
      · rw [if_neg (by omega)] at h
        have hlen_rest' : rest'.length ≤ n := by simp at hle; omega
        obtain ⟨fs, hfs_len, hfs_enc⟩ := runDFA_sound n rest' (need - 1) hlen_rest' (by omega) h
        refine ⟨BF.const b :: fs, by simp [hfs_len]; omega, ?_⟩
        simp [BF.enc, h1code, hfs_enc]
  | n + 1, true :: true :: [], _, _, _, h => by simp [runDFA, dfaStep] at h
  | n + 1, true :: true :: false :: [], _, _, _, h => by simp [runDFA, dfaStep] at h
  | n + 1, true :: true :: false :: false :: _, _, _, _, h => by simp [runDFA, dfaStep] at h
  | n + 1, true :: true :: false :: true :: [], _, _, _, h => by simp [runDFA, dfaStep] at h
  | n + 1, true :: true :: false :: true :: false :: rest, need, hle, hneed, h => by
    simp only [runDFA, dfaStep, ↓reduceIte, Bool.false_eq_true] at h
    have hlen_rest : rest.length ≤ n := by simp at hle; omega
    obtain ⟨fs, hfs_len, hfs_enc⟩ := runDFA_sound n rest need hlen_rest hneed h
    rcases fs with _ | ⟨p, fs'⟩
    · simp at hfs_len; omega
    · have h2code : codeNat 2 = [true, true, false, true, false] := by decide
      refine ⟨BF.neg p :: fs', by simp at hfs_len ⊢; exact hfs_len, ?_⟩
      simp only [List.flatMap_cons, BF.enc, h2code] at hfs_enc ⊢
      rw [← hfs_enc]; simp
  | n + 1, true :: true :: false :: true :: true :: rest, need, hle, hneed, h => by
    simp only [runDFA, dfaStep, ↓reduceIte, Bool.false_eq_true] at h
    have hlen_rest : rest.length ≤ n := by simp at hle; omega
    obtain ⟨fs, hfs_len, hfs_enc⟩ := runDFA_sound n rest (need + 1) hlen_rest (by omega) h
    rcases fs with _ | ⟨p, _ | ⟨q, fs'⟩⟩
    · simp at hfs_len
    · simp at hfs_len; omega
    · have h3code : codeNat 3 = [true, true, false, true, true] := by decide
      refine ⟨BF.both p q :: fs', by simp at hfs_len ⊢; omega, ?_⟩
      simp only [List.flatMap_cons, BF.enc, h3code] at hfs_enc ⊢
      rw [← hfs_enc]; simp
  | n + 1, true :: true :: true :: [], _, _, _, h => by simp [runDFA, dfaStep] at h
  | n + 1, true :: true :: true :: true :: _, _, _, _, h => by simp [runDFA, dfaStep] at h
  | n + 1, true :: true :: true :: false :: [], _, _, _, h => by simp [runDFA, dfaStep] at h
  | n + 1, true :: true :: true :: false :: false :: _, _, _, _, h => by simp [runDFA, dfaStep] at h
  | n + 1, true :: true :: true :: false :: true :: [], _, _, _, h => by simp [runDFA, dfaStep] at h
  | n + 1, true :: true :: true :: false :: true :: true :: _, _, _, _, h => by simp [runDFA, dfaStep] at h
  | n + 1, true :: true :: true :: false :: true :: false :: [], _, _, _, h => by simp [runDFA, dfaStep] at h
  | n + 1, true :: true :: true :: false :: true :: false :: true :: _, _, _, _, h => by simp [runDFA, dfaStep] at h
  | n + 1, true :: true :: true :: false :: true :: false :: false :: rest, need, hle, hneed, h => by
    simp only [runDFA, dfaStep, ↓reduceIte, Bool.false_eq_true] at h
    have hlen_rest : rest.length ≤ n := by simp at hle; omega
    obtain ⟨fs, hfs_len, hfs_enc⟩ := runDFA_sound n rest (need + 1) hlen_rest (by omega) h
    rcases fs with _ | ⟨p, _ | ⟨q, fs'⟩⟩
    · simp at hfs_len
    · simp at hfs_len; omega
    · have h4code : codeNat 4 = [true, true, true, false, true, false, false] := by decide
      refine ⟨BF.either p q :: fs', by simp at hfs_len ⊢; omega, ?_⟩
      simp only [List.flatMap_cons, BF.enc, h4code] at hfs_enc ⊢
      rw [← hfs_enc]; simp

private lemma runDFA_iff_wellFormed (x : Bits) :
    runDFA (.ok 0 1 0) x = true ↔ WellFormed x := by
  constructor
  · intro h
    obtain ⟨fs, hlen, henc⟩ := runDFA_sound x.length x 1 (le_refl _) (by omega) h
    rcases fs with _ | ⟨f, _ | ⟨_, _⟩⟩
    · simp at hlen
    · refine ⟨f, ?_⟩; simpa using henc
    · simp at hlen
  · rintro ⟨f, rfl⟩
    have h := runDFA_enc f 0 []
    simpa [runDFA] using h

/-! ### Part 3: Word-RAM program implementing `runDFA` in linear time -/

private abbrev L_LOOP : Nat := 7
private abbrev L_ACCEPT : Nat := 42
private abbrev L_REJECT : Nat := 43
private abbrev L_DONE : Nat := 44
private abbrev L_S0 : Nat := 46
private abbrev L_S1 : Nat := 49
private abbrev L_S2 : Nat := 54
private abbrev L_S3 : Nat := 62
private abbrev L_S4 : Nat := 67
private abbrev L_S5 : Nat := 70
private abbrev L_S6 : Nat := 76
private abbrev L_S7 : Nat := 81
private abbrev L_S8 : Nat := 90
private abbrev L_S9 : Nat := 94
private abbrev L_S10 : Nat := 100
private abbrev L_S11 : Nat := 104
private abbrev L_S12 : Nat := 107

private def recProg : Program :=
  [ -- 0..6: startup
    .lit 6 0,                       -- 0
    .lit 7 1,                       -- 1
    .invert 5 6,                    -- 2
    .binary .shr 5 5 7,             -- 3
    .invert 5 5,                    -- 4
    .lit 9 1,                       -- 5
    .lit 11 0,                      -- 6
    -- 7..15: L_LOOP (read next bit; reject on EOF)
    .ifEq 1 0 L_REJECT,             -- 7
    .ifEq 4 6 10,                   -- 8
    .jump 13,                       -- 9
    .input 3 2,                     -- 10
    .binary .add 2 2 7,             -- 11
    .copy 4 5,                      -- 12
    .binary .band 8 3 4,            -- 13
    .binary .shr 4 4 7,             -- 14
    .binary .add 1 1 7,             -- 15
    -- 16..41: dispatch table (13 states)
    .lit 12 0, .ifEq 11 12 L_S0,    -- 16, 17
    .lit 12 1, .ifEq 11 12 L_S1,    -- 18, 19
    .lit 12 2, .ifEq 11 12 L_S2,    -- 20, 21
    .lit 12 3, .ifEq 11 12 L_S3,    -- 22, 23
    .lit 12 4, .ifEq 11 12 L_S4,    -- 24, 25
    .lit 12 5, .ifEq 11 12 L_S5,    -- 26, 27
    .lit 12 6, .ifEq 11 12 L_S6,    -- 28, 29
    .lit 12 7, .ifEq 11 12 L_S7,    -- 30, 31
    .lit 12 8, .ifEq 11 12 L_S8,    -- 32, 33
    .lit 12 9, .ifEq 11 12 L_S9,    -- 34, 35
    .lit 12 10, .ifEq 11 12 L_S10,  -- 36, 37
    .lit 12 11, .ifEq 11 12 L_S11,  -- 38, 39
    .lit 12 12, .ifEq 11 12 L_S12,  -- 40, 41
    -- 42: L_ACCEPT
    .halt true,                     -- 42
    -- 43: L_REJECT
    .halt false,                    -- 43
    -- 44..45: L_DONE
    .ifEq 1 0 L_ACCEPT,             -- 44
    .halt false,                    -- 45
    -- 46..48: L_S0
    .ifEq 8 6 L_REJECT,             -- 46
    .lit 11 1,                      -- 47
    .jump L_LOOP,                   -- 48
    -- 49..53: L_S1
    .ifEq 8 6 52,                   -- 49
    .lit 11 3,                      -- 50
    .jump L_LOOP,                   -- 51
    .lit 11 2,                      -- 52
    .jump L_LOOP,                   -- 53
    -- 54..61: L_S2
    .binary .sub 9 9 7,             -- 54
    .ifEq 8 6 59,                   -- 55
    .lit 10 1,                      -- 56
    .lit 11 9,                      -- 57
    .jump L_LOOP,                   -- 58
    .lit 10 0,                      -- 59
    .lit 11 7,                      -- 60
    .jump L_LOOP,                   -- 61
    -- 62..66: L_S3
    .ifEq 8 6 65,                   -- 62
    .lit 11 10,                     -- 63
    .jump L_LOOP,                   -- 64
    .lit 11 4,                      -- 65
    .jump L_LOOP,                   -- 66
    -- 67..69: L_S4
    .ifEq 8 6 L_REJECT,             -- 67
    .lit 11 5,                      -- 68
    .jump L_LOOP,                   -- 69
    -- 70..75: L_S5
    .ifEq 8 6 74,                   -- 70
    .binary .add 9 9 7,             -- 71
    .lit 11 0,                      -- 72
    .jump L_LOOP,                   -- 73
    .lit 11 0,                      -- 74
    .jump L_LOOP,                   -- 75
    -- 76..80: L_S6
    .ifEq 8 6 78,                   -- 76
    .halt false,                    -- 77
    .binary .add 9 9 7,             -- 78
    .lit 11 0,                      -- 79
    .jump L_LOOP,                   -- 80
    -- 81..89: L_S7
    .ifEq 8 6 84,                   -- 81
    .binary .add 10 10 7,           -- 82
    .jump L_LOOP,                   -- 83
    .ifEq 10 6 L_REJECT,            -- 84
    .ifEq 10 7 88,                  -- 85
    .lit 11 8,                      -- 86
    .jump L_LOOP,                   -- 87
    .lit 11 9,                      -- 88
    .jump L_LOOP,                   -- 89
    -- 90..93: L_S8
    .ifEq 8 6 L_REJECT,             -- 90
    .binary .sub 10 10 7,           -- 91
    .lit 11 9,                      -- 92
    .jump L_LOOP,                   -- 93
    -- 94..99: L_S9
    .binary .sub 10 10 7,           -- 94
    .ifEq 10 6 97,                  -- 95
    .jump L_LOOP,                   -- 96
    .ifEq 9 6 L_DONE,               -- 97
    .lit 11 0,                      -- 98
    .jump L_LOOP,                   -- 99
    -- 100..103: L_S10
    .ifEq 8 6 102,                  -- 100
    .halt false,                    -- 101
    .lit 11 11,                     -- 102
    .jump L_LOOP,                   -- 103
    -- 104..106: L_S11
    .ifEq 8 6 L_REJECT,             -- 104
    .lit 11 12,                     -- 105
    .jump L_LOOP,                   -- 106
    -- 107..110: L_S12
    .ifEq 8 6 109,                  -- 107
    .halt false,                    -- 108
    .lit 11 6,                      -- 109
    .jump L_LOOP                    -- 110
  ]

private def recMachine : Machine where
  prog := recProg
  factor := 4
  positive := by decide
  legal := by simp [restricted, recProg]

private lemma width_bounds (x : Bits) :
    4 ≤ recMachine.width x ∧ x.length + 2 < 2 ^ recMachine.width x ∧ 13 < 2 ^ recMachine.width x := by
  have hclog_ge1 : 1 ≤ clog (x.length + 2) := by
    unfold clog
    rw [if_neg (by omega)]
    omega
  have hpow_ge : x.length + 2 ≤ 2 ^ clog (x.length + 2) := by
    unfold clog
    rw [if_neg (by omega)]
    have hne : x.length + 2 - 1 ≠ 0 := by omega
    have hlt : x.length + 2 - 1 < 2 ^ ((x.length + 2 - 1).log2 + 1) :=
      (Nat.log2_lt hne).mp (Nat.lt_succ_self _)
    omega
  have hw_eq : recMachine.width x = 4 * clog (x.length + 2) := rfl
  have hw4 : 4 ≤ recMachine.width x := by rw [hw_eq]; omega
  have h13 : 13 < 2 ^ recMachine.width x := by
    have : 2 ^ 4 ≤ 2 ^ recMachine.width x := Nat.pow_le_pow_right (by omega) hw4
    omega
  have hlen : x.length + 2 < 2 ^ recMachine.width x := by
    have hge1 : 1 ≤ 2 ^ clog (x.length + 2) := Nat.one_le_pow _ _ (by omega)
    have hmul : 2 ^ recMachine.width x = (2 ^ clog (x.length + 2)) * (2 ^ (3 * clog (x.length + 2))) := by
      rw [← pow_add, hw_eq]; congr 1; omega
    have h8 : 8 ≤ 2 ^ (3 * clog (x.length + 2)) := by
      have : 3 ≤ 3 * clog (x.length + 2) := by omega
      have := Nat.pow_le_pow_right (by omega : 0 < 2) this
      omega
    nlinarith
  exact ⟨hw4, hlen, h13⟩

private lemma msbMask_val {w : Nat} (hw : 2 ≤ w) :
    ~~~((~~~(BitVec.ofNat w 0)).ushiftRight (BitVec.ofNat w 1).toNat) = BitVec.ofNat w (2 ^ (w - 1)) := by
  have h1 : (BitVec.ofNat w 1).toNat = 1 := by
    simp only [BitVec.toNat_ofNat]
    have : 1 < 2 ^ w := by have := Nat.pow_le_pow_right (by omega : 0 < 2) hw; omega
    exact Nat.mod_eq_of_lt this
  rw [h1]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  change (~~~((~~~(BitVec.ofNat w 0)) >>> 1)).getLsbD i = (BitVec.ofNat w (2 ^ (w - 1))).getLsbD i
  rw [BitVec.getLsbD_not, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ofNat]
  rw [decide_eq_true hi, Bool.true_and, Nat.testBit_two_pow]
  by_cases htop : i = w - 1
  · rw [BitVec.getLsbD_not, BitVec.getLsbD_ofNat]
    simp [htop]; omega
  · have hlt : 1 + i < w := by omega
    rw [BitVec.getLsbD_not, BitVec.getLsbD_ofNat]
    simp [hlt, show w - 1 ≠ i by omega]

private lemma packed_getBit {w : Nat} (hw : 1 ≤ w) (x : Bits) (pos : Nat) (hpos : pos < x.length) :
    let q := pos / w
    let k := pos % w
    let word := BitVec.ofNat w ((packed w x).getD q 0)
    (word &&& BitVec.ofNat w (2 ^ (w - 1 - k)) != BitVec.ofNat w 0) = x[pos]'hpos := by
  intro q k word
  have hk : k < w := Nat.mod_lt pos (by omega)
  have hpos_eq : q * w + k = pos := by
    have := Nat.div_add_mod pos w
    dsimp [q, k]; linarith
  have hq_lt : q < (packed w x).length := by
    unfold packed
    rw [List.length_map, List.length_range]
    have hmul : q * w + 1 ≤ x.length := by omega
    have hle : (q + 1) * w ≤ x.length + w - 1 := by
      have : (q + 1) * w = q * w + w := by ring
      omega
    have hdiv := (Nat.le_div_iff_mul_le (by omega : 0 < w)).mpr hle
    omega
  have hword_val : (packed w x).getD q 0 =
      unsigned ((List.range w).map (fun j => x.getD (q * w + j) false)) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq_lt, Option.getD_some]
    simp only [packed, List.getElem_map, List.getElem_range]
  have hbit_eq : word.getLsbD (w - 1 - k) = x[pos]'hpos := by
    dsimp [word]
    rw [hword_val, BitVec.getLsbD_ofNat]
    have hlt_w : w - 1 - k < w := by omega
    rw [decide_eq_true hlt_w, Bool.true_and]
    rw [unsigned_testBit _ (w - 1 - k) (by simp; omega)]
    simp only [List.length_map, List.length_range]
    have hidx : w - 1 - (w - 1 - k) = k := by omega
    rw [List.getElem_map, List.getElem_range]
    simp only [hidx]
    rw [hpos_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpos, Option.getD_some]
  have hand_eq : (word &&& BitVec.ofNat w (2 ^ (w - 1 - k)) != BitVec.ofNat w 0) =
      word.getLsbD (w - 1 - k) := by
    cases hb : word.getLsbD (w - 1 - k) with
    | false =>
      have hz : word &&& BitVec.ofNat w (2 ^ (w - 1 - k)) = BitVec.ofNat w 0 := by
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        rw [BitVec.getLsbD_and]
        by_cases heq : i = w - 1 - k
        · rw [heq, hb]; simp
        · rw [BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat]
          simp [show w - 1 - k ≠ i by omega]
      rw [hz]; simp
    | true =>
      have hne : word &&& BitVec.ofNat w (2 ^ (w - 1 - k)) ≠ BitVec.ofNat w 0 := by
        intro hz
        have hget := congr_arg (fun v : BitVec w => v.getLsbD (w - 1 - k)) hz
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, hb, Bool.true_and,
                   Nat.testBit_two_pow_self] at hget
        have hlt_w : w - 1 - k < w := by omega
        simp [hlt_w] at hget
      rw [bne_iff_ne]; exact hne
  rw [hand_eq, hbit_eq]

private lemma shr_one_pow2 {w j : Nat} (hw : 2 ≤ w) (hj : j < w) :
    (BitVec.ofNat w (2 ^ j)).ushiftRight (BitVec.ofNat w 1).toNat =
      if j = 0 then BitVec.ofNat w 0 else BitVec.ofNat w (2 ^ (j - 1)) := by
  have h1 : (BitVec.ofNat w 1).toNat = 1 := by
    simp only [BitVec.toNat_ofNat]
    have : 1 < 2 ^ w := by have := Nat.pow_le_pow_right (by omega : 0 < 2) hw; omega
    exact Nat.mod_eq_of_lt this
  rw [h1]
  apply BitVec.eq_of_toNat_eq
  change ((BitVec.ofNat w (2 ^ j)) >>> 1).toNat = _
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
  have hpow_lt : 2 ^ j < 2 ^ w := Nat.pow_lt_pow_right (by omega) hj
  rw [Nat.mod_eq_of_lt hpow_lt]
  by_cases hj0 : j = 0
  · subst hj0; simp
  · rw [if_neg hj0, BitVec.toNat_ofNat]
    have hpow_lt2 : 2 ^ (j - 1) < 2 ^ w := Nat.pow_lt_pow_right (by omega) (by omega)
    rw [Nat.mod_eq_of_lt hpow_lt2]
    have hmul : 2 ^ j = 2 ^ (j - 1) * 2 := by rw [← pow_succ]; congr 1; omega
    rw [hmul, Nat.shiftRight_eq_div_pow, Nat.pow_one, Nat.mul_div_cancel _ (by omega)]

/-- Helper for deterministic stepping under `run recProg`. -/
private lemma run_step_go {w : Nat} {t : Nat} {r : Fin (t + 1) → BitVec w} {s u : State w}
    (hstep : step recProg s = .go u) :
    run recProg (t + 1) r s = run recProg t (fun i => r i.succ) u := by
  simp only [run, hstep]

private lemma run_step_halt {w : Nat} {t : Nat} {r : Fin (t + 1) → BitVec w} {s : State w} {b : Bool}
    (hstep : step recProg s = .halt b) :
    run recProg (t + 1) r s = some (b, s.outRev.reverse.map BitVec.toNat) := by
  simp only [run, hstep]


private lemma step_ifEq {w : Nat} {s : State w} {k i j l : Nat}
    (hpc : s.pc = k) (hi : recProg[k]? = some (.ifEq i j l)) :
    step recProg s = .go { s with pc := if (s.reg i == s.reg j) = true then l else k + 1 } := by
  unfold step; rw [hpc, hi]

private lemma step_jump {w : Nat} {s : State w} {k l : Nat}
    (hpc : s.pc = k) (hi : recProg[k]? = some (.jump l)) :
    step recProg s = .go { s with pc := l } := by
  unfold step; rw [hpc, hi]; rfl

private lemma step_lit {w : Nat} {s : State w} {k d v : Nat}
    (hpc : s.pc = k) (hi : recProg[k]? = some (.lit d v)) :
    step recProg s = .go { s with pc := k + 1, reg := fun r => if r = d then BitVec.ofNat w v else s.reg r } := by
  unfold step; rw [hpc, hi]

private lemma step_copy {w : Nat} {s : State w} {k d i : Nat}
    (hpc : s.pc = k) (hi : recProg[k]? = some (.copy d i)) :
    step recProg s = .go { s with pc := k + 1, reg := fun r => if r = d then s.reg i else s.reg r } := by
  unfold step; rw [hpc, hi]

private lemma step_invert {w : Nat} {s : State w} {k d i : Nat}
    (hpc : s.pc = k) (hi : recProg[k]? = some (.invert d i)) :
    step recProg s = .go { s with pc := k + 1, reg := fun r => if r = d then ~~~(s.reg i) else s.reg r } := by
  unfold step; rw [hpc, hi]

private lemma step_input {w : Nat} {s : State w} {k d i : Nat}
    (hpc : s.pc = k) (hi : recProg[k]? = some (.input d i)) :
    step recProg s = .go { s with pc := k + 1, reg := fun r => if r = d then s.input (s.reg i) else s.reg r } := by
  unfold step; rw [hpc, hi]

private lemma step_add {w : Nat} {s : State w} {k d i j : Nat}
    (hpc : s.pc = k) (hi : recProg[k]? = some (.binary .add d i j)) :
    step recProg s = .go { s with pc := k + 1, reg := fun r => if r = d then s.reg i + s.reg j else s.reg r } := by
  unfold step; rw [hpc, hi]; rfl

private lemma step_sub {w : Nat} {s : State w} {k d i j : Nat}
    (hpc : s.pc = k) (hi : recProg[k]? = some (.binary .sub d i j)) :
    step recProg s = .go { s with pc := k + 1, reg := fun r => if r = d then s.reg i - s.reg j else s.reg r } := by
  unfold step; rw [hpc, hi]; rfl

private lemma step_band {w : Nat} {s : State w} {k d i j : Nat}
    (hpc : s.pc = k) (hi : recProg[k]? = some (.binary .band d i j)) :
    step recProg s = .go { s with pc := k + 1, reg := fun r => if r = d then s.reg i &&& s.reg j else s.reg r } := by
  unfold step; rw [hpc, hi]; rfl

private lemma step_shr {w : Nat} {s : State w} {k d i j : Nat}
    (hpc : s.pc = k) (hi : recProg[k]? = some (.binary .shr d i j)) :
    step recProg s = .go { s with pc := k + 1, reg := fun r => if r = d then (if (s.reg j).toNat ≥ w then 0 else (s.reg i).ushiftRight (s.reg j).toNat) else s.reg r } := by
  unfold step; rw [hpc, hi]; rfl

private structure LoopInv (x : Bits) (s : State (recMachine.width x)) (pos st need rem : Nat) : Prop where
  pc_eq : s.pc = L_LOOP
  input_eq : s.input = fun i => BitVec.ofNat (recMachine.width x) ((packed (recMachine.width x) x).getD i.toNat 0)
  r0_eq : s.reg 0 = BitVec.ofNat (recMachine.width x) x.length
  r1_eq : s.reg 1 = BitVec.ofNat (recMachine.width x) pos
  r5_eq : s.reg 5 = BitVec.ofNat (recMachine.width x) (2 ^ (recMachine.width x - 1))
  r6_eq : s.reg 6 = BitVec.ofNat (recMachine.width x) 0
  r7_eq : s.reg 7 = BitVec.ofNat (recMachine.width x) 1
  r9_eq : s.reg 9 = BitVec.ofNat (recMachine.width x) need
  r10_eq : s.reg 10 = BitVec.ofNat (recMachine.width x) rem
  r11_eq : s.reg 11 = BitVec.ofNat (recMachine.width x) st
  pos_le : pos ≤ x.length
  st_le : st ≤ 12
  need_le : need ≤ pos + 1
  rem_le : rem ≤ pos + 1
  need_pos : (st ≤ 6 ∨ 10 ≤ st) → 1 ≤ need
  rem_pos : (st = 8 → 2 ≤ rem) ∧ (st = 9 → 1 ≤ rem)
  stream :
    (s.reg 4 = BitVec.ofNat (recMachine.width x) 0 ∧
      pos % recMachine.width x = 0 ∧
      s.reg 2 = BitVec.ofNat (recMachine.width x) (pos / recMachine.width x)) ∨
    (pos % recMachine.width x ≠ 0 ∧
      s.reg 2 = BitVec.ofNat (recMachine.width x) (pos / recMachine.width x + 1) ∧
      s.reg 3 = BitVec.ofNat (recMachine.width x) ((packed (recMachine.width x) x).getD (pos / recMachine.width x) 0) ∧
      s.reg 4 = BitVec.ofNat (recMachine.width x) (2 ^ (recMachine.width x - 1 - pos % recMachine.width x)))

private lemma bv_eq_iff_nat {w a b : Nat} (ha : a < 2 ^ w) (hb : b < 2 ^ w) :
    (BitVec.ofNat w a == BitVec.ofNat w b) = decide (a = b) := by
  by_cases h : a = b
  · subst h; simp
  · have hne : BitVec.ofNat w a ≠ BitVec.ofNat w b := by
      intro heq
      have ht := congr_arg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at ht
      exact h ht
    simp [hne, h]

private lemma bv_add_ofNat {w a b : Nat} :
    BitVec.ofNat w a + BitVec.ofNat w b = BitVec.ofNat w (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp [Nat.add_mod]

private lemma bv_sub_ofNat {w a b : Nat} (h : b ≤ a) :
    BitVec.ofNat w a - BitVec.ofNat w b = BitVec.ofNat w (a - b) := by
  have hadd : BitVec.ofNat w (a - b) + BitVec.ofNat w b = BitVec.ofNat w a := by
    rw [bv_add_ofNat, Nat.sub_add_cancel h]
  exact eq_sub_of_add_eq hadd |>.symm

private lemma run_done {x : Bits} {s : State (recMachine.width x)} {pos : Nat}
    {t : Nat} (ht : 2 ≤ t)
    (hpc : s.pc = L_DONE)
    (hr0 : s.reg 0 = BitVec.ofNat (recMachine.width x) x.length)
    (hr1 : s.reg 1 = BitVec.ofNat (recMachine.width x) pos)
    (hpos : pos ≤ x.length) :
    ∃ out, run recProg t (fun _ => 0) s = some (decide (pos = x.length), out) := by
  have ⟨_, hlen, _⟩ := width_bounds x
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 2 := ⟨t - 2, by omega⟩
  have heq : (s.reg 1 == s.reg 0) = decide (pos = x.length) := by
    rw [hr1, hr0]
    exact bv_eq_iff_nat (by omega) (by omega)
  have h1 : step recProg s = .go { s with pc := if pos = x.length then L_ACCEPT else 45 } := by
    rw [step_ifEq hpc rfl, heq]; simp
  rw [run_step_go h1]
  by_cases hpe : pos = x.length
  · rw [if_pos hpe]
    have h2 : step recProg { s with pc := L_ACCEPT } = .halt true := rfl
    rw [run_step_halt h2]
    simp only [hpe, decide_true]; exact ⟨_, rfl⟩
  · rw [if_neg hpe]
    have h2 : step recProg { s with pc := 45 } = .halt false := rfl
    rw [run_step_halt h2]
    simp only [hpe, decide_false]; exact ⟨_, rfl⟩

private lemma run_reject {w : Nat} {s : State w} {t : Nat} (ht : 1 ≤ t) (hpc : s.pc = L_REJECT) :
    ∃ out, run recProg t (fun _ => 0) s = some (false, out) := by
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
  have h1 : step recProg s = .halt false := by unfold step; rw [hpc]; rfl
  rw [run_step_halt h1]
  exact ⟨_, rfl⟩

private def targetPC : Nat → Nat
  | 0 => L_S0 | 1 => L_S1 | 2 => L_S2 | 3 => L_S3 | 4 => L_S4
  | 5 => L_S5 | 6 => L_S6 | 7 => L_S7 | 8 => L_S8 | 9 => L_S9
  | 10 => L_S10 | 11 => L_S11 | _ => L_S12

private lemma read_and_dispatch (x : Bits) (remLen pos st need rem : Nat)
    (s : State (recMachine.width x)) (t : Nat)
    (hpos_lt : pos < x.length)
    (hinv : LoopInv x s pos st need rem)
    (ht : 48 * (remLen + 1) + 3 ≤ t) :
    ∃ (sH : State (recMachine.width x)) (tH : Nat),
      run recProg t (fun _ => 0) s = run recProg tH (fun _ => 0) sH ∧
      48 * remLen + 11 ≤ tH ∧
      sH.pc = targetPC st ∧
      sH.reg 0 = BitVec.ofNat (recMachine.width x) x.length ∧
      sH.reg 1 = BitVec.ofNat (recMachine.width x) (pos + 1) ∧
      sH.reg 6 = BitVec.ofNat (recMachine.width x) 0 ∧
      sH.reg 7 = BitVec.ofNat (recMachine.width x) 1 ∧
      sH.reg 9 = BitVec.ofNat (recMachine.width x) need ∧
      sH.reg 10 = BitVec.ofNat (recMachine.width x) rem ∧
      sH.reg 11 = BitVec.ofNat (recMachine.width x) st ∧
      (sH.reg 8 == sH.reg 6) = !(x[pos]'hpos_lt) ∧
      (∀ (sNext : State (recMachine.width x)) (st' need' rem' : Nat),
        sNext.pc = L_LOOP → sNext.input = sH.input →
        (∀ j, j ≤ 7 → sNext.reg j = sH.reg j) →
        sNext.reg 9 = BitVec.ofNat (recMachine.width x) need' →
        sNext.reg 10 = BitVec.ofNat (recMachine.width x) rem' →
        sNext.reg 11 = BitVec.ofNat (recMachine.width x) st' →
        st' ≤ 12 → need' ≤ pos + 2 → rem' ≤ pos + 2 →
        ((st' ≤ 6 ∨ 10 ≤ st') → 1 ≤ need') →
        ((st' = 8 → 2 ≤ rem') ∧ (st' = 9 → 1 ≤ rem')) →
        LoopInv x sNext (pos + 1) st' need' rem') := by
  have ⟨hw4, hlen_lt, h13_lt⟩ := width_bounds x
  have hne_pos_len : (s.reg 1 == s.reg 0) = false := by
    rw [hinv.r1_eq, hinv.r0_eq, bv_eq_iff_nat (by omega) (by omega)]
    simp [Nat.ne_of_lt hpos_lt]
  -- Step 7: ifEq 1 0 L_REJECT -> pc 8
  obtain ⟨t1, rfl⟩ : ∃ t1, t = t1 + 1 := ⟨t - 1, by omega⟩
  have hs7 : step recProg s = .go { s with pc := 8 } := by
    rw [step_ifEq hinv.pc_eq rfl, hne_pos_len]; rfl
  rw [run_step_go hs7]
  -- Steps 8..12: ensure word loaded and mask positioned at bit ((recMachine.width x) - 1 - pos % (recMachine.width x))
  let wordVal := BitVec.ofNat (recMachine.width x) ((packed (recMachine.width x) x).getD (pos / (recMachine.width x)) 0)
  let maskVal := BitVec.ofNat (recMachine.width x) (2 ^ ((recMachine.width x) - 1 - pos % (recMachine.width x)))
  let qNext := pos / (recMachine.width x) + 1
  have hq_lt : pos / (recMachine.width x) < 2 ^ (recMachine.width x) := by
    have : pos / (recMachine.width x) ≤ pos := Nat.div_le_self _ _
    omega
  have hread_prep : ∃ (s13 : State (recMachine.width x)) (d : Nat), d ≤ 5 ∧
      run recProg t1 (fun _ => 0) { s with pc := 8 } = run recProg (t1 - d) (fun _ => 0) s13 ∧
      s13.pc = 13 ∧ s13.input = s.input ∧
      s13.reg 0 = s.reg 0 ∧ s13.reg 1 = s.reg 1 ∧
      s13.reg 2 = BitVec.ofNat (recMachine.width x) qNext ∧ s13.reg 3 = wordVal ∧ s13.reg 4 = maskVal ∧
      s13.reg 5 = s.reg 5 ∧ s13.reg 6 = s.reg 6 ∧ s13.reg 7 = s.reg 7 ∧
      s13.reg 9 = s.reg 9 ∧ s13.reg 10 = s.reg 10 ∧ s13.reg 11 = s.reg 11 := by
    rcases hinv.stream with ⟨hm0, hmod0, hr2⟩ | ⟨hmod_ne, hr2, hr3, hr4⟩
    · -- mask == 0: 8 -> 10 -> 11 -> 12 -> 13 (4 steps)
      obtain ⟨t', ht'⟩ : ∃ t', t1 = t' + 4 := ⟨t1 - 4, by omega⟩
      have hstep8 : step recProg { s with pc := 8 } = .go { s with pc := 10 } := by
        rw [step_ifEq rfl rfl]; simp [hm0, hinv.r6_eq]
      let s11 : State (recMachine.width x) := { s with pc := 11, reg := fun j => if j = 3 then wordVal else s.reg j }
      have hstep10 : step recProg { s with pc := 10 } = .go s11 := by
        rw [step_input rfl rfl]; simp only [s11, hinv.input_eq, hr2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq_lt, wordVal]
      let s12 : State (recMachine.width x) := { s11 with pc := 12, reg := fun j => if j = 2 then BitVec.ofNat (recMachine.width x) qNext else s11.reg j }
      have hstep11 : step recProg s11 = .go s12 := by
        rw [step_add rfl rfl]; simp [s12, s11, hr2, hinv.r7_eq, bv_add_ofNat, qNext]
      let s13 : State (recMachine.width x) := { s12 with pc := 13, reg := fun j => if j = 4 then maskVal else s12.reg j }
      have hstep12 : step recProg s12 = .go s13 := by
        rw [step_copy rfl rfl]; simp [s13, s12, s11, hinv.r5_eq, maskVal, hmod0]
      refine ⟨s13, 4, by omega, ?_, rfl, rfl, by simp [s13, s12, s11], by simp [s13, s12, s11],
              by simp [s13, s12], by simp [s13, s12, s11], by simp [s13],
              by simp [s13, s12, s11], by simp [s13, s12, s11], by simp [s13, s12, s11],
              by simp [s13, s12, s11], by simp [s13, s12, s11], by simp [s13, s12, s11]⟩
      rw [ht', Nat.add_sub_cancel]
      rw [run_step_go hstep8, run_step_go hstep10, run_step_go hstep11, run_step_go hstep12]
    · -- mask != 0: 8 -> 9 -> 13 (2 steps)
      obtain ⟨t', ht'⟩ : ∃ t', t1 = t' + 2 := ⟨t1 - 2, by omega⟩
      have hm_ne0 : s.reg 4 ≠ BitVec.ofNat (recMachine.width x) 0 := by
        rw [hr4]
        intro hz
        have hget := congr_arg (fun v : BitVec (recMachine.width x) => v.getLsbD ((recMachine.width x) - 1 - pos % (recMachine.width x))) hz
        have hk : pos % (recMachine.width x) < (recMachine.width x) := Nat.mod_lt pos (by omega)
        have hlt : (recMachine.width x) - 1 - pos % (recMachine.width x) < (recMachine.width x) := by omega
        have hz0 : (BitVec.ofNat (recMachine.width x) 0).getLsbD ((recMachine.width x) - 1 - pos % (recMachine.width x)) = false := by simp
        rw [hz0] at hget
        simp only [BitVec.getLsbD_ofNat, hlt, decide_true, Bool.true_and, Nat.testBit_two_pow_self] at hget
        cases hget
      have hbeq : (s.reg 4 == s.reg 6) = false := by
        rw [hinv.r6_eq]; simp [hm_ne0]
      have hstep8 : step recProg { s with pc := 8 } = .go { s with pc := 9 } := by
        rw [step_ifEq rfl rfl]; simp [hbeq]
      have hstep9 : step recProg { s with pc := 9 } = .go { s with pc := 13 } := by
        exact step_jump rfl rfl
      refine ⟨{ s with pc := 13 }, 2, by omega, ?_, rfl, rfl, rfl, rfl, hr2, hr3, hr4,
              rfl, rfl, rfl, rfl, rfl, rfl⟩
      rw [ht', Nat.add_sub_cancel]
      rw [run_step_go hstep8, run_step_go hstep9]
  obtain ⟨s13, dprep, hdprep, hrun13, hpc13, hinp13, hr0_13, hr1_13, hr2_13, hr3_13, hr4_13,
          hr5_13, hr6_13, hr7_13, hr9_13, hr10_13, hr11_13⟩ := hread_prep
  rw [hrun13]
  -- Steps 13, 14, 15: bit := curWord &&& mask; mask := mask >>> 1; pos := pos + 1
  let b := x[pos]'hpos_lt
  let bitVal := wordVal &&& maskVal
  have hbit_nz : (bitVal != BitVec.ofNat (recMachine.width x) 0) = b :=
    packed_getBit (by omega) x pos hpos_lt
  have hbit_eq0 : (bitVal == BitVec.ofNat (recMachine.width x) 0) = !b := by
    cases hb : b
    · rw [hb] at hbit_nz; simp only [bne_iff_ne, ne_eq, Bool.not_false] at hbit_nz ⊢
      simpa using hbit_nz
    · rw [hb] at hbit_nz; simp only [bne_iff_ne, ne_eq, Bool.not_true] at hbit_nz ⊢
      simpa using hbit_nz
  let maskNext := maskVal.ushiftRight (BitVec.ofNat (recMachine.width x) 1).toNat
  have hmask_next : maskNext =
      if (recMachine.width x) - 1 - pos % (recMachine.width x) = 0 then BitVec.ofNat (recMachine.width x) 0
      else BitVec.ofNat (recMachine.width x) (2 ^ ((recMachine.width x) - 1 - pos % (recMachine.width x) - 1)) :=
    shr_one_pow2 (by omega) (by have := Nat.mod_lt pos (by omega : 0 < recMachine.width x); omega)
  have hstream_next :
      (maskNext = BitVec.ofNat (recMachine.width x) 0 ∧
        (pos + 1) % (recMachine.width x) = 0 ∧
        BitVec.ofNat (recMachine.width x) qNext = BitVec.ofNat (recMachine.width x) ((pos + 1) / (recMachine.width x))) ∨
      ((pos + 1) % (recMachine.width x) ≠ 0 ∧
        BitVec.ofNat (recMachine.width x) qNext = BitVec.ofNat (recMachine.width x) ((pos + 1) / (recMachine.width x) + 1) ∧
        wordVal = BitVec.ofNat (recMachine.width x) ((packed (recMachine.width x) x).getD ((pos + 1) / (recMachine.width x)) 0) ∧
        maskNext = BitVec.ofNat (recMachine.width x) (2 ^ ((recMachine.width x) - 1 - (pos + 1) % (recMachine.width x)))) := by
    have hk : pos % (recMachine.width x) < (recMachine.width x) := Nat.mod_lt pos (by omega)
    have hdiv_mod := Nat.div_add_mod pos (recMachine.width x)
    by_cases hlast : pos % (recMachine.width x) + 1 = (recMachine.width x)
    · left
      have h0 : (recMachine.width x) - 1 - pos % (recMachine.width x) = 0 := by omega
      have hmod : (pos + 1) % (recMachine.width x) = 0 := by
        have : pos + 1 = (pos / (recMachine.width x) + 1) * (recMachine.width x) := by nlinarith
        rw [this, Nat.mul_mod_left]
      have hdiv : (pos + 1) / (recMachine.width x) = qNext := by
        have : pos + 1 = qNext * (recMachine.width x) := by dsimp [qNext]; nlinarith
        rw [this, Nat.mul_div_cancel _ (by omega)]
      rw [hmask_next, if_pos h0, hdiv]
      exact ⟨rfl, hmod, rfl⟩
    · right
      have hne0 : (recMachine.width x) - 1 - pos % (recMachine.width x) ≠ 0 := by omega
      have hmod : (pos + 1) % (recMachine.width x) = pos % (recMachine.width x) + 1 := by
        have h1 : pos + 1 = (recMachine.width x) * (pos / (recMachine.width x)) + (pos % (recMachine.width x) + 1) := by omega
        rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hdiv : (pos + 1) / (recMachine.width x) = pos / (recMachine.width x) := by
        have h1 : pos + 1 = (pos % (recMachine.width x) + 1) + (recMachine.width x) * (pos / (recMachine.width x)) := by omega
        rw [h1, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
      have hexp : (recMachine.width x) - 1 - pos % (recMachine.width x) - 1 = (recMachine.width x) - 1 - (pos + 1) % (recMachine.width x) := by omega
      rw [hmask_next, if_neg hne0, hdiv, hexp]
      exact ⟨by omega, rfl, rfl, rfl⟩
  obtain ⟨t2, ht2⟩ : ∃ t2, t1 - dprep = t2 + 3 := ⟨t1 - dprep - 3, by omega⟩
  let s14 : State (recMachine.width x) := { s13 with pc := 14, reg := fun j => if j = 8 then bitVal else s13.reg j }
  have hstep13 : step recProg s13 = .go s14 := by
    rw [step_band hpc13 rfl]; simp only [s14, hr3_13, hr4_13, bitVal]
  let s15 : State (recMachine.width x) := { s14 with pc := 15, reg := fun j => if j = 4 then maskNext else s14.reg j }
  have hstep14 : step recProg s14 = .go s15 := by
    rw [step_shr rfl rfl]
    have h1lt : (BitVec.ofNat (recMachine.width x) 1).toNat < recMachine.width x := by
      simp only [BitVec.toNat_ofNat]
      have : 1 < 2 ^ recMachine.width x := by have := Nat.pow_le_pow_right (by omega : 0 < 2) hw4; omega
      rw [Nat.mod_eq_of_lt this]; omega
    have hnge : ¬ recMachine.width x ≤ 1 % 2 ^ recMachine.width x := by
      have : 1 % 2 ^ recMachine.width x ≤ 1 := Nat.mod_le _ _
      omega
    simp [s15, s14, hr4_13, hr7_13, hinv.r7_eq, maskNext, hnge]
  let s16 : State (recMachine.width x) := { s15 with pc := 16, reg := fun j => if j = 1 then BitVec.ofNat (recMachine.width x) (pos + 1) else s15.reg j }
  have hstep15 : step recProg s15 = .go s16 := by
    rw [step_add rfl rfl]; simp [s16, s15, s14, hr1_13, hinv.r1_eq, hr7_13, hinv.r7_eq, bv_add_ofNat]
  rw [ht2, run_step_go hstep13, run_step_go hstep14, run_step_go hstep15]
  -- Helper: dispatch from pc 16 to L_s for s = st ≤ 12 takes 2*st + 2 ≤ 26 steps!
  have hinv_base : ∀ (sNext : State (recMachine.width x)) (st' need' rem' : Nat),
      sNext.pc = L_LOOP → sNext.input = s16.input →
      sNext.reg 0 = s16.reg 0 → sNext.reg 1 = s16.reg 1 →
      sNext.reg 2 = s16.reg 2 → sNext.reg 3 = s16.reg 3 → sNext.reg 4 = s16.reg 4 →
      sNext.reg 5 = s16.reg 5 → sNext.reg 6 = s16.reg 6 → sNext.reg 7 = s16.reg 7 →
      sNext.reg 9 = BitVec.ofNat (recMachine.width x) need' → sNext.reg 10 = BitVec.ofNat (recMachine.width x) rem' →
      sNext.reg 11 = BitVec.ofNat (recMachine.width x) st' →
      st' ≤ 12 → need' ≤ pos + 2 → rem' ≤ pos + 2 →
      ((st' ≤ 6 ∨ 10 ≤ st') → 1 ≤ need') →
      ((st' = 8 → 2 ≤ rem') ∧ (st' = 9 → 1 ≤ rem')) →
      LoopInv x sNext (pos + 1) st' need' rem' := by
    intro sNext st' need' rem' hpc' hinp' h0' h1' h2' h3' h4' h5' h6' h7' h9' h10' h11' hst' hnd' hrm' hnp' hrp'
    refine ⟨hpc', by rw [hinp']; exact hinp13.trans hinv.input_eq,
            by rw [h0']; simp [s16, s15, s14, hr0_13, hinv.r0_eq],
            by rw [h1']; simp [s16],
            by rw [h5']; simp [s16, s15, s14, hr5_13, hinv.r5_eq],
            by rw [h6']; simp [s16, s15, s14, hr6_13, hinv.r6_eq],
            by rw [h7']; simp [s16, s15, s14, hr7_13, hinv.r7_eq],
            h9', h10', h11', by omega, hst', hnd', hrm', hnp', hrp', ?_⟩
    rw [h2', h3', h4']
    simp only [s16, s15, s14, hr2_13, hr3_13]
    exact hstream_next
  -- General dispatch step lemma: from pc = 16 + 2*k with k ≤ st, advances to pc = 16 + 2*(k+1) if k < st, or jumps to label if k = st
  have hdisp_ne : ∀ (k : Nat) (lbl : Nat) (stCur : State (recMachine.width x)) (tCur : Nat),
      k < st → 2 ≤ tCur →
      stCur.pc = 16 + 2 * k →
      recProg[16 + 2 * k]? = some (.lit 12 k) →
      recProg[16 + 2 * k + 1]? = some (.ifEq 11 12 lbl) →
      stCur.reg 11 = BitVec.ofNat (recMachine.width x) st →
      ∃ stNext : State (recMachine.width x),
        run recProg tCur (fun _ => 0) stCur = run recProg (tCur - 2) (fun _ => 0) stNext ∧
        stNext.pc = 16 + 2 * (k + 1) ∧ stNext.input = stCur.input ∧
        (∀ j, j ≠ 12 → stNext.reg j = stCur.reg j) := by
    intro k lbl stCur tCur hkst htCur hpcI hl1 hl2 hr11
    obtain ⟨t', ht'⟩ : ∃ t', tCur = t' + 2 := ⟨tCur - 2, by omega⟩
    let stMid : State (recMachine.width x) := { stCur with pc := 16 + 2 * k + 1, reg := fun j => if j = 12 then BitVec.ofNat (recMachine.width x) k else stCur.reg j }
    have h1 : step recProg stCur = .go stMid := by
      unfold step; rw [hpcI, hl1]
    have hne : (stMid.reg 11 == stMid.reg 12) = false := by
      simp only [stMid, show (11 : Nat) ≠ 12 by decide, ↓reduceIte, hr11]
      rw [bv_eq_iff_nat (by have := hinv.st_le; omega) (by have := hinv.st_le; omega)]
      simp [Nat.ne_of_gt hkst]
    let stNext : State (recMachine.width x) := { stMid with pc := 16 + 2 * (k + 1) }
    have h2 : step recProg stMid = .go stNext := by
      rw [step_ifEq rfl hl2, hne]
      simp only [Bool.false_eq_true, ↓reduceIte, stNext, stMid]
      rfl
    refine ⟨stNext, ?_, rfl, rfl, fun j hj => by simp [stNext, stMid, hj]⟩
    rw [ht', Nat.add_sub_cancel, run_step_go h1, run_step_go h2]
  have hdisp_eq : ∀ (k : Nat) (lbl : Nat) (stCur : State (recMachine.width x)) (tCur : Nat),
      k = st → 2 ≤ tCur →
      stCur.pc = 16 + 2 * k →
      recProg[16 + 2 * k]? = some (.lit 12 k) →
      recProg[16 + 2 * k + 1]? = some (.ifEq 11 12 lbl) →
      stCur.reg 11 = BitVec.ofNat (recMachine.width x) st →
      ∃ stNext : State (recMachine.width x),
        run recProg tCur (fun _ => 0) stCur = run recProg (tCur - 2) (fun _ => 0) stNext ∧
        stNext.pc = lbl ∧ stNext.input = stCur.input ∧
        (∀ j, j ≠ 12 → stNext.reg j = stCur.reg j) := by
    intro k lbl stCur tCur hkst htCur hpcI hl1 hl2 hr11
    subst hkst
    obtain ⟨t', ht'⟩ : ∃ t', tCur = t' + 2 := ⟨tCur - 2, by omega⟩
    let stMid : State (recMachine.width x) := { stCur with pc := 16 + 2 * k + 1, reg := fun j => if j = 12 then BitVec.ofNat (recMachine.width x) k else stCur.reg j }
    have h1 : step recProg stCur = .go stMid := by
      unfold step; rw [hpcI, hl1]
    have heq : (stMid.reg 11 == stMid.reg 12) = true := by
      simp only [stMid, show (11 : Nat) ≠ 12 by decide, ↓reduceIte, hr11, beq_self_eq_true]
    let stNext : State (recMachine.width x) := { stMid with pc := lbl }
    have h2 : step recProg stMid = .go stNext := by
      rw [step_ifEq rfl hl2, heq]; rfl
    refine ⟨stNext, ?_, rfl, rfl, fun j hj => by simp [stNext, stMid, hj]⟩
    rw [ht', Nat.add_sub_cancel, run_step_go h1, run_step_go h2]
  -- Dispatch to target label L_s in 2 * st + 2 steps!
  have hdisp : ∃ (sH : State (recMachine.width x)),
      run recProg t2 (fun _ => 0) s16 = run recProg (t2 - (2 * st + 2)) (fun _ => 0) sH ∧
      sH.pc = targetPC st ∧ sH.input = s16.input ∧
      (∀ j, j ≠ 12 → sH.reg j = s16.reg j) := by
    have hr11_16 : s16.reg 11 = BitVec.ofNat (recMachine.width x) st := by simp [s16, s15, s14, hr11_13, hinv.r11_eq]
    have hst_le := hinv.st_le
    have ht2_ge : 2 * st + 2 ≤ t2 := by omega
    have hstep_chain : ∀ (k : Nat), k ≤ st →
        ∃ sK : State (recMachine.width x),
          run recProg t2 (fun _ => 0) s16 = run recProg (t2 - 2 * k) (fun _ => 0) sK ∧
          sK.pc = 16 + 2 * k ∧ sK.input = s16.input ∧
          (∀ j, j ≠ 12 → sK.reg j = s16.reg j) := by
      intro k hk
      induction k with
      | zero => exact ⟨s16, by simp, rfl, rfl, fun _ _ => rfl⟩
      | succ k ihk =>
        obtain ⟨sK, hrunK, hpcK, hinpK, hregK⟩ := ihk (Nat.le_of_succ_le hk)
        have hk_lt : k < st := Nat.lt_of_succ_le hk
        have htbl : recProg[16 + 2 * k]? = some (.lit 12 k) ∧
            recProg[16 + 2 * k + 1]? = some (.ifEq 11 12 (targetPC k)) := by
          have hk11 : k ≤ 11 := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hk_lt hst_le)
          interval_cases k <;> exact ⟨rfl, rfl⟩
        have ht2k : 2 ≤ t2 - 2 * k := Nat.le_sub_of_add_le (by linarith)
        obtain ⟨sK', hrunK', hpcK', hinpK', hregK'⟩ :=
          hdisp_ne k (targetPC k) sK (t2 - 2 * k) hk_lt ht2k hpcK htbl.1 htbl.2
            (by rw [hregK 11 (by decide), hr11_16])
        refine ⟨sK', ?_, hpcK', hinpK'.trans hinpK, fun j hj => (hregK' j hj).trans (hregK j hj)⟩
        have hteq : t2 - 2 * k - 2 = t2 - 2 * (k + 1) := by
          rw [Nat.sub_sub, show 2 * k + 2 = 2 * (k + 1) by ring]
        rw [hrunK, hrunK', hteq]
    obtain ⟨sK, hrunK, hpcK, hinpK, hregK⟩ := hstep_chain st (le_refl st)
    have htbl : recProg[16 + 2 * st]? = some (.lit 12 st) ∧
        recProg[16 + 2 * st + 1]? = some (.ifEq 11 12 (targetPC st)) := by
      interval_cases st <;> exact ⟨rfl, rfl⟩
    obtain ⟨sH, hrunH, hpcH, hinpH, hregH⟩ :=
      hdisp_eq st (targetPC st) sK (t2 - 2 * st) rfl (by omega) hpcK htbl.1 htbl.2
        (by rw [hregK 11 (by decide), hr11_16])
    refine ⟨sH, ?_, hpcH, hinpH.trans hinpK, fun j hj => (hregH j hj).trans (hregK j hj)⟩
    have hteq : t2 - 2 * st - 2 = t2 - (2 * st + 2) := by omega
    rw [hrunK, hrunH, hteq]
  obtain ⟨sH, hrunH, hpcH, hinpH, hregH⟩ := hdisp
  rw [hrunH]
  set tH := t2 - (2 * st + 2)
  have htH_ge : 48 * remLen + 11 ≤ tH := by have := hinv.st_le; omega
  have hH6 : sH.reg 6 = BitVec.ofNat (recMachine.width x) 0 := by rw [hregH 6 (by decide)]; simp [s16, s15, s14, hr6_13, hinv.r6_eq]
  have hH7 : sH.reg 7 = BitVec.ofNat (recMachine.width x) 1 := by rw [hregH 7 (by decide)]; simp [s16, s15, s14, hr7_13, hinv.r7_eq]
  have hH8 : sH.reg 8 = bitVal := by rw [hregH 8 (by decide)]; simp [s16, s15, s14]
  have hH9 : sH.reg 9 = BitVec.ofNat (recMachine.width x) need := by rw [hregH 9 (by decide)]; simp [s16, s15, s14, hr9_13, hinv.r9_eq]
  have hH10 : sH.reg 10 = BitVec.ofNat (recMachine.width x) rem := by rw [hregH 10 (by decide)]; simp [s16, s15, s14, hr10_13, hinv.r10_eq]
  have hH11 : sH.reg 11 = BitVec.ofNat (recMachine.width x) st := by rw [hregH 11 (by decide)]; simp [s16, s15, s14, hr11_13, hinv.r11_eq]
  have hH8_eq6 : (sH.reg 8 == sH.reg 6) = !b := by rw [hH8, hH6]; exact hbit_eq0
  have hinv_H : ∀ (sNext : State (recMachine.width x)) (st' need' rem' : Nat),
      sNext.pc = L_LOOP → sNext.input = sH.input →
      (∀ j, j ≤ 7 → sNext.reg j = sH.reg j) →
      sNext.reg 9 = BitVec.ofNat (recMachine.width x) need' → sNext.reg 10 = BitVec.ofNat (recMachine.width x) rem' →
      sNext.reg 11 = BitVec.ofNat (recMachine.width x) st' →
      st' ≤ 12 → need' ≤ pos + 2 → rem' ≤ pos + 2 →
      ((st' ≤ 6 ∨ 10 ≤ st') → 1 ≤ need') →
      ((st' = 8 → 2 ≤ rem') ∧ (st' = 9 → 1 ≤ rem')) →
      LoopInv x sNext (pos + 1) st' need' rem' := by
    intro sNext st' need' rem' hpc' hinp' hlow h9' h10' h11' hst' hnd' hrm' hnp' hrp'
    exact hinv_base sNext st' need' rem' hpc' (hinp'.trans hinpH)
      ((hlow 0 (by omega)).trans (hregH 0 (by decide)))
      ((hlow 1 (by omega)).trans (hregH 1 (by decide)))
      ((hlow 2 (by omega)).trans (hregH 2 (by decide)))
      ((hlow 3 (by omega)).trans (hregH 3 (by decide)))
      ((hlow 4 (by omega)).trans (hregH 4 (by decide)))
      ((hlow 5 (by omega)).trans (hregH 5 (by decide)))
      ((hlow 6 (by omega)).trans (hregH 6 (by decide)))
      ((hlow 7 (by omega)).trans (hregH 7 (by decide)))
      h9' h10' h11' hst' hnd' hrm' hnp' hrp'
  have hH0 : sH.reg 0 = BitVec.ofNat (recMachine.width x) x.length := by
    rw [hregH 0 (by decide)]; simp [s16, s15, s14, hr0_13, hinv.r0_eq]
  have hH1 : sH.reg 1 = BitVec.ofNat (recMachine.width x) (pos + 1) := by
    rw [hregH 1 (by decide)]; simp [s16]
  exact ⟨sH, tH, rfl, htH_ge, hpcH, hH0, hH1, hH6, hH7, hH9, hH10, hH11, hH8_eq6, hinv_H⟩

/-- Single loop iteration simulation: consumes 1 bit and advances by at most 48 steps. -/
private lemma loop_sim (x : Bits) :
    ∀ (remLen : Nat) (pos st need rem : Nat) (s : State (recMachine.width x)) (t : Nat),
      x.length - pos = remLen →
      LoopInv x s pos st need rem →
      48 * remLen + 3 ≤ t →
      ∃ out, run recProg t (fun _ => 0) s = some (runDFA (.ok st need rem) (x.drop pos), out) := by
  intro remLen
  induction remLen with
  | zero =>
    intro pos st need rem s t hrem hinv ht
    have hpe : pos = x.length := by have := hinv.pos_le; omega
    have hdrop : x.drop pos = [] := List.drop_eq_nil_iff.mpr (by omega)
    rw [hdrop]
    simp only [runDFA]
    have ⟨_, hlen, _⟩ := width_bounds x
    obtain ⟨t', rfl⟩ : ∃ t', t = t' + 2 := ⟨t - 2, by omega⟩
    have h1 : step recProg s = .go { s with pc := L_REJECT } := by
      rw [step_ifEq hinv.pc_eq rfl, hinv.r1_eq, hinv.r0_eq, hpe]; simp
    rw [run_step_go h1]
    exact run_reject (by omega) rfl
  | succ remLen ih =>
    intro pos st need rem s t hrem hinv ht
    have hpos_lt : pos < x.length := by omega
    have hdrop : x.drop pos = x[pos]'hpos_lt :: x.drop (pos + 1) := List.drop_eq_getElem_cons hpos_lt
    rw [hdrop]
    simp only [runDFA]
    obtain ⟨sH, tH, hrunH, htH_ge, hpcH, hH0, hH1, hH6, hH7, hH9, hH10, hH11, hH8_eq6, hinv_H⟩ :=
      read_and_dispatch x remLen pos st need rem s t hpos_lt hinv ht
    rw [hrunH]
    have ⟨hw4, hlen_lt, h13_lt⟩ := width_bounds x
    have hneed_le := hinv.need_le
    have hrem_le := hinv.rem_le
    have hneed_pos := hinv.need_pos
    have hrem_pos := hinv.rem_pos
    have hst_le := hinv.st_le
    -- Execute each of the 13 state handlers (0..12)!
    interval_cases hst : st
    · -- st = 0: L_S0 = 46
      have hnp0 : 1 ≤ need := hneed_pos (Or.inl (by omega))
      simp only [dfaStep, targetPC] at hpcH ⊢
      cases hb : x[pos]'hpos_lt
      · rw [hb] at hH8_eq6; simp only [Bool.not_false] at hH8_eq6; simp only [Bool.false_eq_true, ↓reduceIte, runDFA]
        obtain ⟨t', ht'⟩ : ∃ t', tH = t' + 1 := ⟨tH - 1, by omega⟩
        have hs1 : step recProg sH = .go { sH with pc := L_REJECT } := by
          rw [step_ifEq hpcH rfl, hH8_eq6]; rfl
        rw [ht', run_step_go hs1]; exact run_reject (by omega) rfl
      · rw [hb] at hH8_eq6; simp only [Bool.not_true] at hH8_eq6; simp only [↓reduceIte, runDFA]
        obtain ⟨t', ht'⟩ : ∃ t', tH = t' + 3 := ⟨tH - 3, by omega⟩
        have hs1 : step recProg sH = .go { sH with pc := 47 } := by
          rw [step_ifEq hpcH rfl, hH8_eq6]; rfl
        let s48 : State (recMachine.width x) := { sH with pc := 48, reg := fun j => if j = 11 then BitVec.ofNat (recMachine.width x) 1 else sH.reg j }
        have hs2 : step recProg { sH with pc := 47 } = .go s48 := rfl
        have hs3 : step recProg s48 = .go { s48 with pc := L_LOOP } := rfl
        rw [ht', run_step_go hs1, run_step_go hs2, run_step_go hs3]
        refine ih (pos + 1) 1 need rem { s48 with pc := L_LOOP } t' (by omega) ?_ (by omega)
        exact hinv_H _ 1 need rem rfl rfl (fun j hj => by simp [s48, show j ≠ 11 by omega])
          (by simp [s48, hH9]) (by simp [s48, hH10]) (by simp [s48])
          (by omega) (by omega) (by omega) (fun _ => hnp0) ⟨by omega, by omega⟩
    · -- st = 1: L_S1 = 49
      have hnp1 : 1 ≤ need := hneed_pos (Or.inl (by omega))
      simp only [dfaStep, targetPC] at hpcH ⊢
      cases hb : x[pos]'hpos_lt
      · rw [hb] at hH8_eq6; simp only [Bool.not_false] at hH8_eq6; simp only [Bool.false_eq_true, ↓reduceIte, runDFA]
        obtain ⟨t', ht'⟩ : ∃ t', tH = t' + 3 := ⟨tH - 3, by omega⟩
        have hs1 : step recProg sH = .go { sH with pc := 52 } := by
          rw [step_ifEq hpcH rfl, hH8_eq6]; rfl
        let s53 : State (recMachine.width x) := { sH with pc := 53, reg := fun j => if j = 11 then BitVec.ofNat (recMachine.width x) 2 else sH.reg j }
        have hs2 : step recProg { sH with pc := 52 } = .go s53 := rfl
        have hs3 : step recProg s53 = .go { s53 with pc := L_LOOP } := rfl
        rw [ht', run_step_go hs1, run_step_go hs2, run_step_go hs3]
        refine ih (pos + 1) 2 need rem { s53 with pc := L_LOOP } t' (by omega) ?_ (by omega)
        exact hinv_H _ 2 need rem rfl rfl (fun j hj => by simp [s53, show j ≠ 11 by omega])
          (by simp [s53, hH9]) (by simp [s53, hH10]) (by simp [s53])
          (by omega) (by omega) (by omega) (fun _ => hnp1) ⟨by omega, by omega⟩
      · rw [hb] at hH8_eq6; simp only [Bool.not_true] at hH8_eq6; simp only [↓reduceIte, runDFA]
        obtain ⟨t', ht'⟩ : ∃ t', tH = t' + 3 := ⟨tH - 3, by omega⟩
        have hs1 : step recProg sH = .go { sH with pc := 50 } := by
          rw [step_ifEq hpcH rfl, hH8_eq6]; rfl
        let s51 : State (recMachine.width x) := { sH with pc := 51, reg := fun j => if j = 11 then BitVec.ofNat (recMachine.width x) 3 else sH.reg j }
        have hs2 : step recProg { sH with pc := 50 } = .go s51 := rfl
        have hs3 : step recProg s51 = .go { s51 with pc := L_LOOP } := rfl
        rw [ht', run_step_go hs1, run_step_go hs2, run_step_go hs3]
        refine ih (pos + 1) 3 need rem { s51 with pc := L_LOOP } t' (by omega) ?_ (by omega)
        exact hinv_H _ 3 need rem rfl rfl (fun j hj => by simp [s51, show j ≠ 11 by omega])
          (by simp [s51, hH9]) (by simp [s51, hH10]) (by simp [s51])
          (by omega) (by omega) (by omega) (fun _ => hnp1) ⟨by omega, by omega⟩
    · -- st = 2: L_S2 = 54
      have hnp2 : 1 ≤ need := hneed_pos (Or.inl (by omega))
      simp only [dfaStep, targetPC] at hpcH ⊢
      let s55 : State (recMachine.width x) := { sH with pc := 55, reg := fun j => if j = 9 then BitVec.ofNat (recMachine.width x) (need - 1) else sH.reg j }
      have hs54 : step recProg sH = .go s55 := by
        rw [step_sub hpcH rfl]
        simp only [s55, hH9, hH7, bv_sub_ofNat hnp2]
      cases hb : x[pos]'hpos_lt
      · rw [hb] at hH8_eq6; simp only [Bool.not_false] at hH8_eq6; simp only [Bool.false_eq_true, ↓reduceIte, runDFA]
        obtain ⟨t', ht'⟩ : ∃ t', tH = t' + 5 := ⟨tH - 5, by omega⟩
        have hs55 : step recProg s55 = .go { s55 with pc := 59 } := by
          rw [step_ifEq rfl rfl]
          simp [s55, hH8_eq6]
        let s60 : State (recMachine.width x) := { s55 with pc := 60, reg := fun j => if j = 10 then BitVec.ofNat (recMachine.width x) 0 else s55.reg j }
        have hs59 : step recProg { s55 with pc := 59 } = .go s60 := rfl
        let s61 : State (recMachine.width x) := { s60 with pc := 61, reg := fun j => if j = 11 then BitVec.ofNat (recMachine.width x) 7 else s60.reg j }
        have hs60 : step recProg s60 = .go s61 := rfl
        have hs61 : step recProg s61 = .go { s61 with pc := L_LOOP } := rfl
        rw [ht', run_step_go hs54, run_step_go hs55, run_step_go hs59, run_step_go hs60, run_step_go hs61]
        refine ih (pos + 1) 7 (need - 1) 0 { s61 with pc := L_LOOP } t' (by omega) ?_ (by omega)
        exact hinv_H _ 7 (need - 1) 0 rfl rfl
          (fun j hj => by simp [s61, s60, s55, show j ≠ 9 by omega, show j ≠ 10 by omega, show j ≠ 11 by omega])
          (by simp [s61, s60, s55]) (by simp [s61, s60]) (by simp [s61])
          (by omega) (by omega) (by omega) (by omega) ⟨by omega, by omega⟩
      · rw [hb] at hH8_eq6; simp only [Bool.not_true] at hH8_eq6; simp only [↓reduceIte, runDFA]
        obtain ⟨t', ht'⟩ : ∃ t', tH = t' + 5 := ⟨tH - 5, by omega⟩
        have hs55 : step recProg s55 = .go { s55 with pc := 56 } := by
          rw [step_ifEq rfl rfl]
          simp [s55, hH8_eq6]
        let s57 : State (recMachine.width x) := { s55 with pc := 57, reg := fun j => if j = 10 then BitVec.ofNat (recMachine.width x) 1 else s55.reg j }
        have hs56 : step recProg { s55 with pc := 56 } = .go s57 := rfl
        let s58 : State (recMachine.width x) := { s57 with pc := 58, reg := fun j => if j = 11 then BitVec.ofNat (recMachine.width x) 9 else s57.reg j }
        have hs57 : step recProg s57 = .go s58 := rfl
        have hs58 : step recProg s58 = .go { s58 with pc := L_LOOP } := rfl
        rw [ht', run_step_go hs54, run_step_go hs55, run_step_go hs56, run_step_go hs57, run_step_go hs58]
        refine ih (pos + 1) 9 (need - 1) 1 { s58 with pc := L_LOOP } t' (by omega) ?_ (by omega)
        exact hinv_H _ 9 (need - 1) 1 rfl rfl
          (fun j hj => by simp [s58, s57, s55, show j ≠ 9 by omega, show j ≠ 10 by omega, show j ≠ 11 by omega])
          (by simp [s58, s57, s55]) (by simp [s58, s57]) (by simp [s58])
          (by omega) (by omega) (by omega) (by omega) ⟨by omega, by omega⟩
    · -- st = 3: L_S3 = 62
      have hnp3 : 1 ≤ need := hneed_pos (Or.inl (by omega))
      simp only [dfaStep, targetPC] at hpcH ⊢
      cases hb : x[pos]'hpos_lt
      · rw [hb] at hH8_eq6; simp only [Bool.not_false] at hH8_eq6; simp only [Bool.false_eq_true, ↓reduceIte, runDFA]
        obtain ⟨t', ht'⟩ : ∃ t', tH = t' + 3 := ⟨tH - 3, by omega⟩
        have hs1 : step recProg sH = .go { sH with pc := 65 } := by
          rw [step_ifEq hpcH rfl, hH8_eq6]; rfl
        let s66 : State (recMachine.width x) := { sH with pc := 66, reg := fun j => if j = 11 then BitVec.ofNat (recMachine.width x) 4 else sH.reg j }
        have hs2 : step recProg { sH with pc := 65 } = .go s66 := rfl
        have hs3 : step recProg s66 = .go { s66 with pc := L_LOOP } := rfl
        rw [ht', run_step_go hs1, run_step_go hs2, run_step_go hs3]
        refine ih (pos + 1) 4 need rem { s66 with pc := L_LOOP } t' (by omega) ?_ (by omega)
        exact hinv_H _ 4 need rem rfl rfl (fun j hj => by simp [s66, show j ≠ 11 by omega])
          (by simp [s66, hH9]) (by simp [s66, hH10]) (by simp [s66])
          (by omega) (by omega) (by omega) (fun _ => hnp3) ⟨by omega, by omega⟩
      · rw [hb] at hH8_eq6; simp only [Bool.not_true] at hH8_eq6; simp only [↓reduceIte, runDFA]
        obtain ⟨t', ht'⟩ : ∃ t', tH = t' + 3 := ⟨tH - 3, by omega⟩
        have hs1 : step recProg sH = .go { sH with pc := 63 } := by
          rw [step_ifEq hpcH rfl, hH8_eq6]; rfl
        let s64 : State (recMachine.width x) := { sH with pc := 64, reg := fun j => if j = 11 then BitVec.ofNat (recMachine.width x) 10 else sH.reg j }
        have hs2 : step recProg { sH with pc := 63 } = .go s64 := rfl
        have hs3 : step recProg s64 = .go { s64 with pc := L_LOOP } := rfl
        rw [ht', run_step_go hs1, run_step_go hs2, run_step_go hs3]
        refine ih (pos + 1) 10 need rem { s64 with pc := L_LOOP } t' (by omega) ?_ (by omega)
        exact hinv_H _ 10 need rem rfl rfl (fun j hj => by simp [s64, show j ≠ 11 by omega])
          (by simp [s64, hH9]) (by simp [s64, hH10]) (by simp [s64])
          (by omega) (by omega) (by omega) (fun _ => hnp3) ⟨by omega, by omega⟩
    · -- st = 4: L_S4 = 67
      have hnp4 : 1 ≤ need := hneed_pos (Or.inl (by omega))
      simp only [dfaStep, targetPC] at hpcH ⊢
      cases hb : x[pos]'hpos_lt
      · rw [hb] at hH8_eq6; simp only [Bool.not_false] at hH8_eq6; simp only [Bool.false_eq_true, ↓reduceIte, runDFA]
        obtain ⟨t', ht'⟩ : ∃ t', tH = t' + 1 := ⟨tH - 1, by omega⟩
        have hs1 : step recProg sH = .go { sH with pc := L_REJECT } := by
          rw [step_ifEq hpcH rfl, hH8_eq6]; rfl
        rw [ht', run_step_go hs1]; exact run_reject (by omega) rfl
      · rw [hb] at hH8_eq6; simp only [Bool.not_true] at hH8_eq6; simp only [↓reduceIte, runDFA]
        obtain ⟨t', ht'⟩ : ∃ t', tH = t' + 3 := ⟨tH - 3, by omega⟩
        have hs1 : step recProg sH = .go { sH with pc := 68 } := by
          rw [step_ifEq hpcH rfl, hH8_eq6]; rfl
        let s69 : State (recMachine.width x) := { sH with pc := 69, reg := fun j => if j = 11 then BitVec.ofNat (recMachine.width x) 5 else sH.reg j }
        have hs2 : step recProg { sH with pc := 68 } = .go s69 := rfl
        have hs3 : step recProg s69 = .go { s69 with pc := L_LOOP } := rfl
        rw [ht', run_step_go hs1, run_step_go hs2, run_step_go hs3]
        refine ih (pos + 1) 5 need rem { s69 with pc := L_LOOP } t' (by omega) ?_ (by omega)
        exact hinv_H _ 5 need rem rfl rfl (fun j hj => by simp [s69, show j ≠ 11 by omega])
          (by simp [s69, hH9]) (by simp [s69, hH10]) (by simp [s69])
          (by omega) (by omega) (by omega) (fun _ => hnp4) ⟨by omega, by omega⟩
    · -- st = 5: L_S5 = 70
      have hnp5 : 1 ≤ need := hneed_pos (Or.inl (by omega))
      simp only [dfaStep, targetPC] at hpcH ⊢
      cases hb : x[pos]'hpos_lt
      · rw [hb] at hH8_eq6; simp only [Bool.not_false] at hH8_eq6; simp only [Bool.false_eq_true, ↓reduceIte, runDFA]
        obtain ⟨t', ht'⟩ : ∃ t', tH = t' + 3 := ⟨tH - 3, by omega⟩
        have hs1 : step recProg sH = .go { sH with pc := 74 } := by
          rw [step_ifEq hpcH rfl, hH8_eq6]; rfl
        let s75 : State (recMachine.width x) := { sH with pc := 75, reg := fun j => if j = 11 then BitVec.ofNat (recMachine.width x) 0 else sH.reg j }
        have hs2 : step recProg { sH with pc := 74 } = .go s75 := rfl
        have hs3 : step recProg s75 = .go { s75 with pc := L_LOOP } := rfl
        rw [ht', run_step_go hs1, run_step_go hs2, run_step_go hs3]
        refine ih (pos + 1) 0 need rem { s75 with pc := L_LOOP } t' (by omega) ?_ (by omega)
        exact hinv_H _ 0 need rem rfl rfl (fun j hj => by simp [s75, show j ≠ 11 by omega])
          (by simp [s75, hH9]) (by simp [s75, hH10]) (by simp [s75])
          (by omega) (by omega) (by omega) (fun _ => hnp5) ⟨by omega, by omega⟩
      · rw [hb] at hH8_eq6; simp only [Bool.not_true] at hH8_eq6; simp only [↓reduceIte, runDFA]
        obtain ⟨t', ht'⟩ : ∃ t', tH = t' + 4 := ⟨tH - 4, by omega⟩
        have hs1 : step recProg sH = .go { sH with pc := 71 } := by
          rw [step_ifEq hpcH rfl, hH8_eq6]; rfl
        let s72 : State (recMachine.width x) := { sH with pc := 72, reg := fun j => if j = 9 then BitVec.ofNat (recMachine.width x) (need + 1) else sH.reg j }
        have hs2 : step recProg { sH with pc := 71 } = .go s72 := by
          rw [step_add rfl rfl]
          simp only [s72, hH9, hH7, bv_add_ofNat]
        let s73 : State (recMachine.width x) := { s72 with pc := 73, reg := fun j => if j = 11 then BitVec.ofNat (recMachine.width x) 0 else s72.reg j }
        have hs3 : step recProg s72 = .go s73 := rfl
        have hs4 : step recProg s73 = .go { s73 with pc := L_LOOP } := rfl
        rw [ht', run_step_go hs1, run_step_go hs2, run_step_go hs3, run_step_go hs4]
        refine ih (pos + 1) 0 (need + 1) rem { s73 with pc := L_LOOP } t' (by omega) ?_ (by omega)
        exact hinv_H _ 0 (need + 1) rem rfl rfl
          (fun j hj => by simp [s73, s72, show j ≠ 9 by omega, show j ≠ 11 by omega])
          (by simp [s73, s72]) (by simp [s73, s72, hH10]) (by simp [s73])
          (by omega) (by omega) (by omega) (by omega) ⟨by omega, by omega⟩
    · -- st = 6: L_S6 = 76
      simp only [dfaStep, targetPC] at hpcH ⊢
      cases hb : x[pos]'hpos_lt
      · rw [hb] at hH8_eq6; simp only [Bool.not_false] at hH8_eq6; simp only [Bool.false_eq_true, ↓reduceIte, runDFA]
        obtain ⟨t', ht'⟩ : ∃ t', tH = t' + 4 := ⟨tH - 4, by omega⟩
        have hs1 : step recProg sH = .go { sH with pc := 78 } := by
          rw [step_ifEq hpcH rfl, hH8_eq6]; rfl
        let s79 : State (recMachine.width x) := { sH with pc := 79, reg := fun j => if j = 9 then BitVec.ofNat (recMachine.width x) (need + 1) else sH.reg j }
        have hs2 : step recProg { sH with pc := 78 } = .go s79 := by
          rw [step_add rfl rfl]
          simp only [s79, hH9, hH7, bv_add_ofNat]
        let s80 : State (recMachine.width x) := { s79 with pc := 80, reg := fun j => if j = 11 then BitVec.ofNat (recMachine.width x) 0 else s79.reg j }
        have hs3 : step recProg s79 = .go s80 := rfl
        have hs4 : step recProg s80 = .go { s80 with pc := L_LOOP } := rfl
        rw [ht', run_step_go hs1, run_step_go hs2, run_step_go hs3, run_step_go hs4]
        refine ih (pos + 1) 0 (need + 1) rem { s80 with pc := L_LOOP } t' (by omega) ?_ (by omega)
        exact hinv_H _ 0 (need + 1) rem rfl rfl
          (fun j hj => by simp [s80, s79, show j ≠ 9 by omega, show j ≠ 11 by omega])
          (by simp [s80, s79]) (by simp [s80, s79, hH10]) (by simp [s80])
          (by omega) (by omega) (by omega) (by omega) ⟨by omega, by omega⟩
      · rw [hb] at hH8_eq6; simp only [Bool.not_true] at hH8_eq6; simp only [↓reduceIte, runDFA]
        obtain ⟨t', ht'⟩ : ∃ t', tH = t' + 2 := ⟨tH - 2, by omega⟩
        have hs1 : step recProg sH = .go { sH with pc := 77 } := by
          rw [step_ifEq hpcH rfl, hH8_eq6]; rfl
        have hs2 : step recProg { sH with pc := 77 } = .halt false := rfl
        rw [ht', run_step_go hs1, run_step_halt hs2]
        exact ⟨_, rfl⟩
    · -- st = 7: L_S7 = 81
      simp only [dfaStep, targetPC] at hpcH ⊢
      cases hb : x[pos]'hpos_lt
      · rw [hb] at hH8_eq6; simp only [Bool.not_false] at hH8_eq6; simp only [Bool.false_eq_true, ↓reduceIte, runDFA]
        have hrem_eq0 : (sH.reg 10 == sH.reg 6) = decide (rem = 0) := by
          rw [hH10, hH6]; exact bv_eq_iff_nat (by omega) (by omega)
        by_cases hr0 : rem = 0
        · simp only [hr0, ↓reduceIte, runDFA]
          obtain ⟨t', ht'⟩ : ∃ t', tH = t' + 2 := ⟨tH - 2, by omega⟩
          have hs1 : step recProg sH = .go { sH with pc := 84 } := by
            rw [step_ifEq hpcH rfl, hH8_eq6]; rfl
          have hs2 : step recProg { sH with pc := 84 } = .go { sH with pc := L_REJECT } := by
            rw [step_ifEq rfl rfl]
            simp [hrem_eq0, hr0]
          rw [ht', run_step_go hs1, run_step_go hs2]; exact run_reject (by omega) rfl
        · simp only [hr0, ↓reduceIte]
          have hrem_eq1 : (sH.reg 10 == sH.reg 7) = decide (rem = 1) := by
            rw [hH10, hH7]; exact bv_eq_iff_nat (by omega) (by omega)
          by_cases hr1 : rem = 1
          · simp only [hr1, ↓reduceIte]
            obtain ⟨t', ht'⟩ : ∃ t', tH = t' + 5 := ⟨tH - 5, by omega⟩
            have hs1 : step recProg sH = .go { sH with pc := 84 } := by
              rw [step_ifEq hpcH rfl, hH8_eq6]; rfl
            have hs2 : step recProg { sH with pc := 84 } = .go { sH with pc := 85 } := by
              rw [step_ifEq rfl rfl]
              simp [hrem_eq0, hr0]
            have hs3 : step recProg { sH with pc := 85 } = .go { sH with pc := 88 } := by
              rw [step_ifEq rfl rfl]
              simp [hrem_eq1, hr1]
            let s89 : State (recMachine.width x) := { sH with pc := 89, reg := fun j => if j = 11 then BitVec.ofNat (recMachine.width x) 9 else sH.reg j }
            have hs4 : step recProg { sH with pc := 88 } = .go s89 := rfl
            have hs5 : step recProg s89 = .go { s89 with pc := L_LOOP } := rfl
            rw [ht', run_step_go hs1, run_step_go hs2, run_step_go hs3, run_step_go hs4, run_step_go hs5]
            refine ih (pos + 1) 9 need 1 { s89 with pc := L_LOOP } t' (by omega) ?_ (by omega)
            exact hinv_H _ 9 need 1 rfl rfl (fun j hj => by simp [s89, show j ≠ 11 by omega])
              (by simp [s89, hH9]) (by simp [s89, hH10, hr1]) (by simp [s89])
              (by omega) (by omega) (by omega) (by omega) ⟨by omega, by omega⟩
          · simp only [hr1, ↓reduceIte]
            obtain ⟨t', ht'⟩ : ∃ t', tH = t' + 5 := ⟨tH - 5, by omega⟩
            have hs1 : step recProg sH = .go { sH with pc := 84 } := by
              rw [step_ifEq hpcH rfl, hH8_eq6]; rfl
            have hs2 : step recProg { sH with pc := 84 } = .go { sH with pc := 85 } := by
              rw [step_ifEq rfl rfl]
              simp [hrem_eq0, hr0]
            have hs3 : step recProg { sH with pc := 85 } = .go { sH with pc := 86 } := by
              rw [step_ifEq rfl rfl]
              simp [hrem_eq1, hr1]
            let s87 : State (recMachine.width x) := { sH with pc := 87, reg := fun j => if j = 11 then BitVec.ofNat (recMachine.width x) 8 else sH.reg j }
            have hs4 : step recProg { sH with pc := 86 } = .go s87 := rfl
            have hs5 : step recProg s87 = .go { s87 with pc := L_LOOP } := rfl
            rw [ht', run_step_go hs1, run_step_go hs2, run_step_go hs3, run_step_go hs4, run_step_go hs5]
            refine ih (pos + 1) 8 need rem { s87 with pc := L_LOOP } t' (by omega) ?_ (by omega)
            exact hinv_H _ 8 need rem rfl rfl (fun j hj => by simp [s87, show j ≠ 11 by omega])
              (by simp [s87, hH9]) (by simp [s87, hH10]) (by simp [s87])
              (by omega) (by omega) (by omega) (by omega) ⟨by omega, by omega⟩
      · rw [hb] at hH8_eq6; simp only [Bool.not_true] at hH8_eq6; simp only [↓reduceIte, runDFA]
        obtain ⟨t', ht'⟩ : ∃ t', tH = t' + 3 := ⟨tH - 3, by omega⟩
        have hs1 : step recProg sH = .go { sH with pc := 82 } := by
          rw [step_ifEq hpcH rfl, hH8_eq6]; rfl
        let s83 : State (recMachine.width x) := { sH with pc := 83, reg := fun j => if j = 10 then BitVec.ofNat (recMachine.width x) (rem + 1) else sH.reg j }
        have hs2 : step recProg { sH with pc := 82 } = .go s83 := by
          rw [step_add rfl rfl]
          simp only [s83, hH10, hH7, bv_add_ofNat]
        have hs3 : step recProg s83 = .go { s83 with pc := L_LOOP } := rfl
        rw [ht', run_step_go hs1, run_step_go hs2, run_step_go hs3]
        refine ih (pos + 1) 7 need (rem + 1) { s83 with pc := L_LOOP } t' (by omega) ?_ (by omega)
        exact hinv_H _ 7 need (rem + 1) rfl rfl (fun j hj => by simp [s83, show j ≠ 10 by omega])
          (by simp [s83, hH9]) (by simp [s83]) (by simp [s83, hH11, hst])
          (by omega) (by omega) (by omega) (by omega) ⟨by omega, by omega⟩
    · -- st = 8: L_S8 = 90
      have hrp8 : 2 ≤ rem := hrem_pos.1 rfl
      simp only [dfaStep, targetPC] at hpcH ⊢
      cases hb : x[pos]'hpos_lt
      · rw [hb] at hH8_eq6; simp only [Bool.not_false] at hH8_eq6; simp only [Bool.false_eq_true, ↓reduceIte, runDFA]
        obtain ⟨t', ht'⟩ : ∃ t', tH = t' + 1 := ⟨tH - 1, by omega⟩
        have hs1 : step recProg sH = .go { sH with pc := L_REJECT } := by
          rw [step_ifEq hpcH rfl, hH8_eq6]; rfl
        rw [ht', run_step_go hs1]; exact run_reject (by omega) rfl
      · rw [hb] at hH8_eq6; simp only [Bool.not_true] at hH8_eq6; simp only [↓reduceIte, runDFA]
        obtain ⟨t', ht'⟩ : ∃ t', tH = t' + 4 := ⟨tH - 4, by omega⟩
        have hs1 : step recProg sH = .go { sH with pc := 91 } := by
          rw [step_ifEq hpcH rfl, hH8_eq6]; rfl
        let s92 : State (recMachine.width x) := { sH with pc := 92, reg := fun j => if j = 10 then BitVec.ofNat (recMachine.width x) (rem - 1) else sH.reg j }
        have hs2 : step recProg { sH with pc := 91 } = .go s92 := by
          rw [step_sub rfl rfl]
          simp only [s92, hH10, hH7, bv_sub_ofNat (by omega : 1 ≤ rem)]
        let s93 : State (recMachine.width x) := { s92 with pc := 93, reg := fun j => if j = 11 then BitVec.ofNat (recMachine.width x) 9 else s92.reg j }
        have hs3 : step recProg s92 = .go s93 := rfl
        have hs4 : step recProg s93 = .go { s93 with pc := L_LOOP } := rfl
        rw [ht', run_step_go hs1, run_step_go hs2, run_step_go hs3, run_step_go hs4]
        refine ih (pos + 1) 9 need (rem - 1) { s93 with pc := L_LOOP } t' (by omega) ?_ (by omega)
        exact hinv_H _ 9 need (rem - 1) rfl rfl
          (fun j hj => by simp [s93, s92, show j ≠ 10 by omega, show j ≠ 11 by omega])
          (by simp [s93, s92, hH9]) (by simp [s93, s92]) (by simp [s93])
          (by omega) (by omega) (by omega) (by omega) ⟨by omega, by omega⟩
    · -- st = 9: L_S9 = 94
      have hrp9 : 1 ≤ rem := hrem_pos.2 rfl
      simp only [dfaStep, targetPC] at hpcH ⊢
      let s95 : State (recMachine.width x) := { sH with pc := 95, reg := fun j => if j = 10 then BitVec.ofNat (recMachine.width x) (rem - 1) else sH.reg j }
      have hs94 : step recProg sH = .go s95 := by
        rw [step_sub hpcH rfl]
        simp only [s95, hH10, hH7, bv_sub_ofNat hrp9]
      have hrem1_eq0 : (s95.reg 10 == s95.reg 6) = decide (rem - 1 = 0) := by
        simp only [s95, show (6 : Nat) ≠ 10 by decide, ↓reduceIte, hH6]
        exact bv_eq_iff_nat (by omega) (by omega)
      by_cases hrm0 : rem - 1 = 0
      · simp only [hrm0, ↓reduceIte]
        have hnd_eq0 : (s95.reg 9 == s95.reg 6) = decide (need = 0) := by
          simp only [s95, show (9 : Nat) ≠ 10 by decide, show (6 : Nat) ≠ 10 by decide, ↓reduceIte, hH9, hH6]
          exact bv_eq_iff_nat (by omega) (by omega)
        by_cases hnd0 : need = 0
        · simp only [hnd0, ↓reduceIte]
          obtain ⟨t', ht'⟩ : ∃ t', tH = t' + 3 := ⟨tH - 3, by omega⟩
          have hs95 : step recProg s95 = .go { s95 with pc := 97 } := by
            rw [step_ifEq rfl rfl]
            simp [hrem1_eq0, hrm0]
          have hs97 : step recProg { s95 with pc := 97 } = .go { s95 with pc := L_DONE } := by
            rw [step_ifEq rfl rfl]
            simp [hnd_eq0, hnd0]
          rw [ht', run_step_go hs94, run_step_go hs95, run_step_go hs97]
          have hdone_eq : decide (pos + 1 = x.length) = runDFA .done (x.drop (pos + 1)) := by
            by_cases hpe : pos + 1 = x.length
            · simp [hpe, List.drop_eq_nil_iff.mpr (le_of_eq hpe.symm), runDFA]
            · have hlt : pos + 1 < x.length := by omega
              rw [List.drop_eq_getElem_cons hlt]; simp [hpe, runDFA]
          rw [← hdone_eq]
          exact run_done (by omega) rfl
            (by simp [s95, hH0])
            (by simp [s95, hH1]) (by omega)
        · simp only [hnd0, ↓reduceIte]
          obtain ⟨t', ht'⟩ : ∃ t', tH = t' + 5 := ⟨tH - 5, by omega⟩
          have hs95 : step recProg s95 = .go { s95 with pc := 97 } := by
            rw [step_ifEq rfl rfl]
            simp [hrem1_eq0, hrm0]
          have hs97 : step recProg { s95 with pc := 97 } = .go { s95 with pc := 98 } := by
            rw [step_ifEq rfl rfl]
            simp [hnd_eq0, hnd0]
          let s99 : State (recMachine.width x) := { s95 with pc := 99, reg := fun j => if j = 11 then BitVec.ofNat (recMachine.width x) 0 else s95.reg j }
          have hs98 : step recProg { s95 with pc := 98 } = .go s99 := rfl
          have hs99 : step recProg s99 = .go { s99 with pc := L_LOOP } := rfl
          rw [ht', run_step_go hs94, run_step_go hs95, run_step_go hs97, run_step_go hs98, run_step_go hs99]
          refine ih (pos + 1) 0 need 0 { s99 with pc := L_LOOP } t' (by omega) ?_ (by omega)
          exact hinv_H _ 0 need 0 rfl rfl
            (fun j hj => by simp [s99, s95, show j ≠ 10 by omega, show j ≠ 11 by omega])
            (by simp [s99, s95, hH9]) (by simp [s99, s95, hrm0]) (by simp [s99])
            (by omega) (by omega) (by omega) (fun _ => by omega) ⟨by omega, by omega⟩
      · simp only [hrm0, ↓reduceIte]
        obtain ⟨t', ht'⟩ : ∃ t', tH = t' + 3 := ⟨tH - 3, by omega⟩
        have hs95 : step recProg s95 = .go { s95 with pc := 96 } := by
          rw [step_ifEq (k := 95) rfl rfl, hrem1_eq0]
          simp [hrm0]
        have hs96 : step recProg { s95 with pc := 96 } = .go { s95 with pc := L_LOOP } := rfl
        rw [ht', run_step_go hs94, run_step_go hs95, run_step_go hs96]
        refine ih (pos + 1) 9 need (rem - 1) { s95 with pc := L_LOOP } t' (by omega) ?_ (by omega)
        exact hinv_H _ 9 need (rem - 1) rfl rfl (fun j hj => by simp [s95, show j ≠ 10 by omega])
          (by simp [s95, hH9]) (by simp [s95]) (by simp [s95, hH11, hst])
          (by omega) (by omega) (by omega) (by omega) ⟨by omega, by omega⟩
    · -- st = 10: L_S10 = 100
      have hnp10 : 1 ≤ need := hneed_pos (Or.inr (by omega))
      simp only [dfaStep, targetPC] at hpcH ⊢
      cases hb : x[pos]'hpos_lt
      · rw [hb] at hH8_eq6; simp only [Bool.not_false] at hH8_eq6; simp only [Bool.false_eq_true, ↓reduceIte, runDFA]
        obtain ⟨t', ht'⟩ : ∃ t', tH = t' + 3 := ⟨tH - 3, by omega⟩
        have hs1 : step recProg sH = .go { sH with pc := 102 } := by
          rw [step_ifEq hpcH rfl, hH8_eq6]; rfl
        let s103 : State (recMachine.width x) := { sH with pc := 103, reg := fun j => if j = 11 then BitVec.ofNat (recMachine.width x) 11 else sH.reg j }
        have hs2 : step recProg { sH with pc := 102 } = .go s103 := rfl
        have hs3 : step recProg s103 = .go { s103 with pc := L_LOOP } := rfl
        rw [ht', run_step_go hs1, run_step_go hs2, run_step_go hs3]
        refine ih (pos + 1) 11 need rem { s103 with pc := L_LOOP } t' (by omega) ?_ (by omega)
        exact hinv_H _ 11 need rem rfl rfl (fun j hj => by simp [s103, show j ≠ 11 by omega])
          (by simp [s103, hH9]) (by simp [s103, hH10]) (by simp [s103])
          (by omega) (by omega) (by omega) (fun _ => hnp10) ⟨by omega, by omega⟩
      · rw [hb] at hH8_eq6; simp only [Bool.not_true] at hH8_eq6; simp only [↓reduceIte, runDFA]
        obtain ⟨t', ht'⟩ : ∃ t', tH = t' + 2 := ⟨tH - 2, by omega⟩
        have hs1 : step recProg sH = .go { sH with pc := 101 } := by
          rw [step_ifEq hpcH rfl, hH8_eq6]; rfl
        have hs2 : step recProg { sH with pc := 101 } = .halt false := rfl
        rw [ht', run_step_go hs1, run_step_halt hs2]
        exact ⟨_, rfl⟩
    · -- st = 11: L_S11 = 104
      have hnp11 : 1 ≤ need := hneed_pos (Or.inr (by omega))
      simp only [dfaStep, targetPC] at hpcH ⊢
      cases hb : x[pos]'hpos_lt
      · rw [hb] at hH8_eq6; simp only [Bool.not_false] at hH8_eq6; simp only [Bool.false_eq_true, ↓reduceIte, runDFA]
        obtain ⟨t', ht'⟩ : ∃ t', tH = t' + 1 := ⟨tH - 1, by omega⟩
        have hs1 : step recProg sH = .go { sH with pc := L_REJECT } := by
          rw [step_ifEq hpcH rfl, hH8_eq6]; rfl
        rw [ht', run_step_go hs1]; exact run_reject (by omega) rfl
      · rw [hb] at hH8_eq6; simp only [Bool.not_true] at hH8_eq6; simp only [↓reduceIte, runDFA]
        obtain ⟨t', ht'⟩ : ∃ t', tH = t' + 3 := ⟨tH - 3, by omega⟩
        have hs1 : step recProg sH = .go { sH with pc := 105 } := by
          rw [step_ifEq hpcH rfl, hH8_eq6]; rfl
        let s106 : State (recMachine.width x) := { sH with pc := 106, reg := fun j => if j = 11 then BitVec.ofNat (recMachine.width x) 12 else sH.reg j }
        have hs2 : step recProg { sH with pc := 105 } = .go s106 := rfl
        have hs3 : step recProg s106 = .go { s106 with pc := L_LOOP } := rfl
        rw [ht', run_step_go hs1, run_step_go hs2, run_step_go hs3]
        refine ih (pos + 1) 12 need rem { s106 with pc := L_LOOP } t' (by omega) ?_ (by omega)
        exact hinv_H _ 12 need rem rfl rfl (fun j hj => by simp [s106, show j ≠ 11 by omega])
          (by simp [s106, hH9]) (by simp [s106, hH10]) (by simp [s106])
          (by omega) (by omega) (by omega) (fun _ => hnp11) ⟨by omega, by omega⟩
    · -- st = 12: L_S12 = 107
      have hnp12 : 1 ≤ need := hneed_pos (Or.inr (by omega))
      simp only [dfaStep, targetPC] at hpcH ⊢
      cases hb : x[pos]'hpos_lt
      · rw [hb] at hH8_eq6; simp only [Bool.not_false] at hH8_eq6; simp only [Bool.false_eq_true, ↓reduceIte, runDFA]
        obtain ⟨t', ht'⟩ : ∃ t', tH = t' + 3 := ⟨tH - 3, by omega⟩
        have hs1 : step recProg sH = .go { sH with pc := 109 } := by
          rw [step_ifEq hpcH rfl, hH8_eq6]; rfl
        let s110 : State (recMachine.width x) := { sH with pc := 110, reg := fun j => if j = 11 then BitVec.ofNat (recMachine.width x) 6 else sH.reg j }
        have hs2 : step recProg { sH with pc := 109 } = .go s110 := rfl
        have hs3 : step recProg s110 = .go { s110 with pc := L_LOOP } := rfl
        rw [ht', run_step_go hs1, run_step_go hs2, run_step_go hs3]
        refine ih (pos + 1) 6 need rem { s110 with pc := L_LOOP } t' (by omega) ?_ (by omega)
        exact hinv_H _ 6 need rem rfl rfl (fun j hj => by simp [s110, show j ≠ 11 by omega])
          (by simp [s110, hH9]) (by simp [s110, hH10]) (by simp [s110])
          (by omega) (by omega) (by omega) (fun _ => hnp12) ⟨by omega, by omega⟩
      · rw [hb] at hH8_eq6; simp only [Bool.not_true] at hH8_eq6; simp only [↓reduceIte, runDFA]
        obtain ⟨t', ht'⟩ : ∃ t', tH = t' + 2 := ⟨tH - 2, by omega⟩
        have hs1 : step recProg sH = .go { sH with pc := 108 } := by
          rw [step_ifEq hpcH rfl, hH8_eq6]; rfl
        have hs2 : step recProg { sH with pc := 108 } = .halt false := rfl
        rw [ht', run_step_go hs1, run_step_halt hs2]
        exact ⟨_, rfl⟩

/-- Startup simulation: 7 steps from `recMachine.start x` reach `L_LOOP` satisfying `LoopInv`. -/
private lemma startup_sim (x : Bits) (t : Nat) (ht : 48 * x.length + 10 ≤ t) :
    ∃ out, recMachine.exec x t = some (runDFA (.ok 0 1 0) x, out) := by
  have ⟨hw4, hlen_lt, _⟩ := width_bounds x
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 7 := ⟨t - 7, by omega⟩
  unfold Machine.exec Machine.start
  let s0 : State (recMachine.width x) := init (recMachine.width x) (packed (recMachine.width x) x) [x.length]
  let s1 : State (recMachine.width x) := { s0 with pc := 1, reg := fun j => if j = 6 then BitVec.ofNat (recMachine.width x) 0 else s0.reg j }
  let s2 : State (recMachine.width x) := { s1 with pc := 2, reg := fun j => if j = 7 then BitVec.ofNat (recMachine.width x) 1 else s1.reg j }
  let s3 : State (recMachine.width x) := { s2 with pc := 3, reg := fun j => if j = 5 then ~~~(BitVec.ofNat (recMachine.width x) 0) else s2.reg j }
  let s4 : State (recMachine.width x) := { s3 with pc := 4, reg := fun j => if j = 5 then (~~~(BitVec.ofNat (recMachine.width x) 0)).ushiftRight (BitVec.ofNat (recMachine.width x) 1).toNat else s3.reg j }
  let s5 : State (recMachine.width x) := { s4 with pc := 5, reg := fun j => if j = 5 then BitVec.ofNat (recMachine.width x) (2 ^ ((recMachine.width x) - 1)) else s4.reg j }
  let s6 : State (recMachine.width x) := { s5 with pc := 6, reg := fun j => if j = 9 then BitVec.ofNat (recMachine.width x) 1 else s5.reg j }
  let s7 : State (recMachine.width x) := { s6 with pc := L_LOOP, reg := fun j => if j = 11 then BitVec.ofNat (recMachine.width x) 0 else s6.reg j }
  have h1lt : (BitVec.ofNat (recMachine.width x) 1).toNat < (recMachine.width x) := by
    simp only [BitVec.toNat_ofNat]
    have : 1 < 2 ^ (recMachine.width x) := by have := Nat.pow_le_pow_right (by omega : 0 < 2) hw4; omega
    rw [Nat.mod_eq_of_lt this]; omega
  have hs0 : step recProg s0 = .go s1 := rfl
  have hs1 : step recProg s1 = .go s2 := rfl
  have hs2 : step recProg s2 = .go s3 := by
    rw [step_invert rfl rfl]; simp [s3, s2, s1]
  have hs3 : step recProg s3 = .go s4 := by
    have hnge : ¬ recMachine.width x ≤ 1 % 2 ^ recMachine.width x := by
      have : 1 % 2 ^ recMachine.width x ≤ 1 := Nat.mod_le _ _
      omega
    rw [step_shr rfl rfl]; simp [s4, s3, s2, hnge]
  have hs4 : step recProg s4 = .go s5 := by
    rw [step_invert rfl rfl]
    simp only [s5, s4, ↓reduceIte, msbMask_val (by omega : 2 ≤ recMachine.width x)]
  have hs5 : step recProg s5 = .go s6 := rfl
  have hs6 : step recProg s6 = .go s7 := rfl
  change ∃ out, run recProg (t' + 7) (fun _ => 0) s0 = _
  rw [run_step_go hs0, run_step_go hs1, run_step_go hs2, run_step_go hs3,
      run_step_go hs4, run_step_go hs5, run_step_go hs6]
  have hinv7 : LoopInv x s7 0 0 1 0 := by
    refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by omega, by omega, by omega, by omega,
            by omega, ⟨by omega, by omega⟩, Or.inl ⟨?_, by simp, ?_⟩⟩
    · simp [s7, s6, s5, s4, s3, s2, s1, s0, init]
    · simp [s7, s6, s5, s4, s3, s2, s1, s0, init]
    · simp [s7, s6, s5]
    · simp [s7, s6, s5, s4, s3, s2, s1]
    · simp [s7, s6, s5, s4, s3, s2]
    · simp [s7, s6]
    · simp [s7, s6, s5, s4, s3, s2, s1, s0, init]
    · simp [s7]
    · simp [s7, s6, s5, s4, s3, s2, s1, s0, init]
    · simp [s7, s6, s5, s4, s3, s2, s1, s0, init]
  have hloop := loop_sim x x.length 0 0 1 0 s7 t' (by omega) hinv7 (by omega)
  simpa using hloop

theorem _root_.solution :
    WellFormed ∈ DTIME (fun n => n) := by
  refine ⟨recMachine, 60, by decide, fun x => ?_⟩
  obtain ⟨out, hexec⟩ := startup_sim x (60 * (x.length + 1)) (by omega)
  exact ⟨runDFA (.ok 0 1 0) x, out, hexec, runDFA_iff_wellFormed x⟩

end LinearSATRec
