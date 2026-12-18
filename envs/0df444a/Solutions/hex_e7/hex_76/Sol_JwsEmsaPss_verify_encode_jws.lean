-- Prove2me | solution 1 for JwsEmsaPss.verify_encode_jws
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-17T21:38:35.697756+00:00
-- url     : https://prove2.me/submissions/d89ff10f-f2a9-4c2a-a1c0-173ffbbe03f9

import Mathlib
import Definitions.hex_aa.hex_68.Def_JwsEmsaPss

namespace JwsEmsaPss

/-! ## Octet-level lemmas -/

lemma uint8_and_xor (x y m : UInt8) : (x ^^^ y) &&& m = (x &&& m) ^^^ (y &&& m) := by
  apply UInt8.toBitVec_inj.mp
  simp only [UInt8.toBitVec_and, UInt8.toBitVec_xor]
  ext i hi
  simp
  generalize x.toBitVec[i] = a
  generalize y.toBitVec[i] = b
  generalize m.toBitVec[i] = c
  cases a <;> cases b <;> cases c <;> rfl

lemma clearLeft_xor (z : ℕ) (a b : UInt8) :
    clearLeft z (a ^^^ b) = clearLeft z a ^^^ clearLeft z b := uint8_and_xor a b (lowMask z)

lemma clearLeft_idem (z : ℕ) (a : UInt8) : clearLeft z (clearLeft z a) = clearLeft z a := by
  unfold clearLeft; rw [UInt8.and_assoc, UInt8.and_self]

lemma clearLeft_unmask (z : ℕ) (a b : UInt8) :
    clearLeft z (clearLeft z (a ^^^ b) ^^^ b) = clearLeft z a := by
  rw [clearLeft_xor z (clearLeft z (a ^^^ b)) b, clearLeft_idem, clearLeft_xor z a b,
    xor_cancel_right]

lemma clearLeft_leftBitsZero (z : ℕ) (a : UInt8) : leftBitsZero z (clearLeft z a) = true := by
  unfold leftBitsZero clearLeft
  rw [UInt8.and_assoc]
  simp

lemma clearLeft_one (z : ℕ) (hz : z < 8) : clearLeft z 1 = 1 := by
  unfold clearLeft lowMask
  interval_cases z <;> decide

lemma clearLeft_zero (z : ℕ) : clearLeft z 0 = 0 := by
  unfold clearLeft; exact UInt8.zero_and

/-! ## Octet-string lemmas -/

lemma xorOct_length (a b : Octets) : (xorOct a b).length = min a.length b.length := by
  unfold xorOct; simp

lemma xorOct_cancel : ∀ (a b : Octets), a.length = b.length → xorOct (xorOct a b) b = a
  | [], [], _ => by simp [xorOct]
  | x :: a, y :: b, h => by
      have := xorOct_cancel a b (by simpa using h)
      simp only [xorOct, List.zipWith_cons_cons] at this ⊢
      rw [xor_cancel_right, this]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

lemma clearLeftHead_length (z : ℕ) (l : Octets) : (clearLeftHead z l).length = l.length := by
  cases l <;> simp [clearLeftHead]

lemma clearLeftHead_headZero (z : ℕ) (l : Octets) :
    headLeftBitsZero z (clearLeftHead z l) = true := by
  cases l with
  | nil => simp [clearLeftHead, headLeftBitsZero]
  | cons b t => simpa [clearLeftHead, headLeftBitsZero] using clearLeft_leftBitsZero z b

lemma clearLeftHead_unmask (z : ℕ) :
    ∀ (a b : Octets), a.length = b.length →
      clearLeftHead z (xorOct (clearLeftHead z (xorOct a b)) b) = clearLeftHead z a
  | [], [], _ => by simp [clearLeftHead, xorOct]
  | x :: a, y :: b, h => by
      have h1 := xorOct_cancel a b (by simpa using h)
      simp only [xorOct, List.zipWith_cons_cons] at h1 ⊢
      simp only [clearLeftHead, List.zipWith_cons_cons, h1, clearLeft_unmask]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

lemma clearLeftHead_db (z : ℕ) (hz : z < 8) (k : ℕ) (salt : Octets) :
    clearLeftHead z (zeroOctets k ++ [0x01] ++ salt) = zeroOctets k ++ [0x01] ++ salt := by
  cases k with
  | zero => simp [zeroOctets, clearLeftHead, clearLeft_one z hz]
  | succ k => simp [zeroOctets, List.replicate_succ, clearLeftHead, clearLeft_zero]

lemma zeroBits_lt (emBits : ℕ) : zeroBits emBits < 8 := by
  unfold zeroBits emLen; omega


/-! ## EMSA-PSS-VERIFY accepts EMSA-PSS-ENCODE -/

/-- RFC 8017 §9.1: for any hash `Hash` with `hLen`-octet outputs and any mask generation function `MGF`
returning the requested number of octets (at the one length used), whenever `emLen ≥ hLen + sLen + 2`
and the message passes the hash input limit, EMSA-PSS-ENCODE with a salt of `sLen` octets succeeds
and EMSA-PSS-VERIFY outputs "consistent" on its result. -/
theorem verify_encode (Hash : Octets → Octets) (MGF : Octets → ℕ → Octets)
    (hLen sLen inputLimit : ℕ)
    (hHash : ∀ x, (Hash x).length = hLen)
    (emBits : ℕ)
    (hMGF : ∀ s, (MGF s (emLen emBits - hLen - 1)).length = emLen emBits - hLen - 1)
    (hlen : hLen + sLen + 2 ≤ emLen emBits)
    (M salt : Octets) (hM : M.length ≤ inputLimit) (hsalt : salt.length = sLen) :
    ∃ em, encode Hash MGF hLen sLen inputLimit M salt emBits = .ok em ∧
      em.length = emLen emBits ∧
      headLeftBitsZero (zeroBits emBits) em = true ∧
      verify Hash MGF hLen sLen inputLimit M em emBits = true := by
  set L := emLen emBits with hL
  set z := zeroBits emBits with hz
  have hz8 : z < 8 := zeroBits_lt emBits
  set Hm := Hash (zeroOctets 8 ++ Hash M ++ salt) with hHm
  set DB : Octets := zeroOctets (L - sLen - hLen - 2) ++ [0x01] ++ salt with hDB
  have hDBlen : DB.length = L - hLen - 1 := by
    simp [hDB, zeroOctets, hsalt]; omega
  have hHmlen : Hm.length = hLen := hHash _
  have hxlen : (xorOct DB (MGF Hm (L - hLen - 1))).length = L - hLen - 1 := by
    rw [xorOct_length, hDBlen, hMGF]; simp
  set mdb := clearLeftHead z (xorOct DB (MGF Hm (L - hLen - 1))) with hmdb
  have hmdblen : mdb.length = L - hLen - 1 := by rw [hmdb, clearLeftHead_length, hxlen]
  have hnot : ¬ inputLimit < M.length := by omega
  have hnot2 : ¬ L < hLen + sLen + 2 := by omega
  have henc : encode Hash MGF hLen sLen inputLimit M salt emBits = .ok (mdb ++ Hm ++ [0xbc]) := by
    simp only [encode, ← hL, ← hz, hnot, hnot2, if_false]
    rfl
  refine ⟨mdb ++ Hm ++ [0xbc], henc, ?_, ?_, ?_⟩
  · simp [hmdblen, hHmlen]; omega
  · have h6 : headLeftBitsZero z mdb = true := clearLeftHead_headZero z _
    cases hmd : mdb with
    | nil => rw [hmd] at hmdblen; simp at hmdblen; omega
    | cons b t => rw [hmd] at h6; simpa [headLeftBitsZero] using h6
  · have htake : (mdb ++ Hm ++ [0xbc]).take (L - hLen - 1) = mdb := by
      rw [List.append_assoc, List.take_left' hmdblen]
    have hdrop : ((mdb ++ Hm ++ [0xbc]).drop (L - hLen - 1)).take hLen = Hm := by
      rw [List.append_assoc, List.drop_left' hmdblen, List.take_left' hHmlen]
    have hlast : (mdb ++ Hm ++ [0xbc]).getLast? = some 0xbc := by simp
    have hstep6 : headLeftBitsZero z mdb = true := clearLeftHead_headZero z _
    have hDB' : clearLeftHead z (xorOct mdb (MGF Hm (L - hLen - 1))) = DB := by
      rw [hmdb, clearLeftHead_unmask z _ _ (by rw [hDBlen, hMGF]), hDB, clearLeftHead_db z hz8]
    have hn2 : ¬ L < hLen + sLen + 2 := hnot2
    have hdbtake : DB.take (L - hLen - sLen - 2) = zeroOctets (L - hLen - sLen - 2) := by
      have : L - sLen - hLen - 2 = L - hLen - sLen - 2 := by omega
      rw [hDB, this, List.append_assoc, List.take_left']
      simp [zeroOctets]
    have hdbsep : DB[L - hLen - sLen - 2]? = some 0x01 := by
      have : L - sLen - hLen - 2 = L - hLen - sLen - 2 := by omega
      rw [hDB, this]
      simp [zeroOctets]
    have hsaltd : DB.drop (DB.length - sLen) = salt := by
      have e : DB.length - sLen = (zeroOctets (L - sLen - hLen - 2) ++ [0x01]).length := by
        rw [hDBlen]; simp [zeroOctets]; omega
      rw [e, hDB]
      exact List.drop_left' rfl
    simp only [verify, ← hL, ← hz, hnot, hn2, hlast, htake, hdrop, hstep6, hDB', hdbtake, hdbsep, hsaltd]
    simp [hHm, List.append_assoc]


/-! ## MGF1 has the output length the abstract hypothesis requires -/

/-- RFC 8017 §B.2.1: MGF1 over a hash with `hLen > 0` octet outputs returns exactly `maskLen` octets
for every `maskLen ≤ 2^32 * hLen` (it is the "mask too long" error beyond that). -/
theorem mgf1_length (Hash : Octets → Octets) (hLen : ℕ)
    (hHash : ∀ x, (Hash x).length = hLen) (hpos : 0 < hLen)
    (seed : Octets) (maskLen : ℕ) (hbound : maskLen ≤ 2 ^ 32 * hLen) :
    ∃ mask, mgf1 Hash hLen seed maskLen = some mask ∧ mask.length = maskLen := by
  have hnot : ¬ 2 ^ 32 * hLen < maskLen := by omega
  have hdef : mgf1 Hash hLen seed maskLen = some (((List.range ((maskLen + hLen - 1) / hLen)).flatMap
      (fun counter => Hash (seed ++ i2osp counter 4))).take maskLen) := by
    simp only [mgf1, hnot, if_false]
  refine ⟨_, hdef, ?_⟩
  set c := (maskLen + hLen - 1) / hLen with hc
  have hdm := Nat.div_add_mod (maskLen + hLen - 1) hLen
  have hlt := Nat.mod_lt (maskLen + hLen - 1) hpos
  have hge : maskLen ≤ hLen * c := by
    generalize hLen * c = P at hdm
    omega
  have hflat : ((List.range c).flatMap
      (fun counter => Hash (seed ++ i2osp counter 4))).length = hLen * c := by
    rw [List.length_flatMap]
    simp [hHash]
    ring
  rw [List.length_take, hflat]
  exact Nat.min_eq_left hge


lemma mgf1Total_length (Hash : Octets → Octets) (hLen : ℕ)
    (hHash : ∀ x, (Hash x).length = hLen) (hpos : 0 < hLen) (s : Octets) (maskLen : ℕ)
    (hbound : maskLen ≤ 2 ^ 32 * hLen) : (mgf1Total Hash hLen s maskLen).length = maskLen := by
  obtain ⟨mask, hm, hl⟩ := mgf1_length Hash hLen hHash hpos s maskLen hbound
  simp only [mgf1Total, hm, Option.getD_some]
  exact hl


/-! ## JWS instance: sLen = hLen, MGF1 with the same hash, emBits = modBits - 1 -/

/-- JWS PS256/PS384/PS512 (RFC 7518 §3.5): `sLen = hLen`, MGF1 with the same hash,
`emBits = modBits - 1` for a modulus of at least 2048 bits: EMSA-PSS-VERIFY accepts EMSA-PSS-ENCODE. -/
theorem verify_encode_jws (Hash : Octets → Octets) (hLen inputLimit modBits : ℕ)
    (hHash : ∀ x, (Hash x).length = hLen) (hh : hLen = 32 ∨ hLen = 48 ∨ hLen = 64)
    (hmod : 2048 ≤ modBits)
    (hbig : emLen (modBits - 1) - hLen - 1 ≤ 2 ^ 32 * hLen)
    (M salt : Octets) (hM : M.length ≤ inputLimit) (hsalt : salt.length = hLen) :
    ∃ em, encode Hash (mgf1Total Hash hLen) hLen hLen inputLimit M salt (modBits - 1) = .ok em ∧
      em.length = emLen (modBits - 1) ∧
      headLeftBitsZero (zeroBits (modBits - 1)) em = true ∧
      verify Hash (mgf1Total Hash hLen) hLen hLen inputLimit M em (modBits - 1) = true := by
  have hpos : 0 < hLen := by omega
  have hE : 256 ≤ emLen (modBits - 1) := by unfold emLen; omega
  refine verify_encode Hash (mgf1Total Hash hLen) hLen hLen inputLimit hHash (modBits - 1) ?_
    (by omega) M salt hM hsalt
  intro s
  exact mgf1Total_length Hash hLen hHash hpos s _ hbig

end JwsEmsaPss

open JwsEmsaPss

/-- JWS PS256/PS384/PS512 (RFC 7518 §3.5): `sLen = hLen`, MGF1 with the same hash,
`emBits = modBits - 1` for a modulus of at least 2048 bits: EMSA-PSS-VERIFY accepts EMSA-PSS-ENCODE. -/
theorem solution (Hash : Octets → Octets) (hLen inputLimit modBits : ℕ)
    (hHash : ∀ x, (Hash x).length = hLen) (hh : hLen = 32 ∨ hLen = 48 ∨ hLen = 64)
    (hmod : 2048 ≤ modBits)
    (hbig : emLen (modBits - 1) - hLen - 1 ≤ 2 ^ 32 * hLen)
    (M salt : Octets) (hM : M.length ≤ inputLimit) (hsalt : salt.length = hLen) :
    ∃ em, encode Hash (mgf1Total Hash hLen) hLen hLen inputLimit M salt (modBits - 1) = .ok em ∧
      em.length = emLen (modBits - 1) ∧
      headLeftBitsZero (zeroBits (modBits - 1)) em = true ∧
      verify Hash (mgf1Total Hash hLen) hLen hLen inputLimit M em (modBits - 1) = true := by
  apply JwsEmsaPss.verify_encode_jws <;> assumption
