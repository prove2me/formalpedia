-- Prove2me | solution 1 for AeadNoLeaksBoringssl.internalOkAll_CRYPTO_poly1305_init_bsslPolyRep
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-11T01:22:47.166797+00:00
-- url     : https://prove2.me/submissions/1497cb19-3fb8-4db8-a95b-14e2c21bf2a7

import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Definitions.hex_bc.hex_7f.Def_Poly1305Boringssl_Rfc8439
import Definitions.hex_46.hex_11.Def_AeadNoLeaksBoringssl_Spec
import Mathlib.Tactic.IntervalCases
import Theorems.hex_ab.hex_37.Thm_Arm64Facts_steps_codeLoaded_v2
import Mathlib.Data.List.Induction
import Definitions.hex_2e.hex_e4.Def_ChachaPolyBoringssl_AeadSpecV2
import Mathlib.Tactic.ClearExcept
import Mathlib.Tactic.Linarith
import Definitions.hex_88.hex_d4.Def_ChachaPolyBoringssl_PolyRepV2

section
/-! # `CRYPTO_poly1305_init`: the five masked radix-`2^26` limbs are the clamped `r` -/

namespace AeadNoLeaksK7.Init

open Poly1305Boringssl

theorem and_split (n a b c d : Nat) (ha : a < 2 ^ n) (hc : c < 2 ^ n) :
    (2 ^ n * b + a) &&& (2 ^ n * d + c) = 2 ^ n * (b &&& d) + (a &&& c) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow_mul_add _ ha, Nat.testBit_two_pow_mul_add _ hc,
    Nat.testBit_two_pow_mul_add _ (Nat.and_lt_two_pow a hc)]
  split <;> simp [Nat.testBit_and]

theorem split_at (n x : Nat) : x = 2 ^ n * (x / 2 ^ n) + x % 2 ^ n := (Nat.div_add_mod x (2 ^ n)).symm

theorem and_low (x k : Nat) : x &&& (2 ^ k - 1) = x % 2 ^ k := Nat.and_two_pow_sub_one_eq_mod x k

/-- `k &&& 0x0ffffffc` for a 32-bit `k`. -/
theorem and_fffffc (k : Nat) : k &&& 0x0ffffffc = 4 * (k / 4 % 2 ^ 26) := by
  have e := and_split 2 (k % 2 ^ 2) (k / 2 ^ 2) 0 (2 ^ 26 - 1) (Nat.mod_lt _ (by norm_num)) (by norm_num)
  rw [← split_at 2 k, and_low, Nat.and_zero] at e
  rw [show (0x0ffffffc : Nat) = 2 ^ 2 * (2 ^ 26 - 1) + 0 by norm_num, e]
  norm_num

theorem clamp_eq (k0 k1 k2 k3 : Nat) (h0 : k0 < 2 ^ 32) (h1 : k1 < 2 ^ 32) (h2 : k2 < 2 ^ 32) :
    clamp (k0 + 2 ^ 32 * k1 + 2 ^ 64 * k2 + 2 ^ 96 * k3) =
      k0 % 2 ^ 28 + 2 ^ 32 * (4 * (k1 / 4 % 2 ^ 26)) + 2 ^ 64 * (4 * (k2 / 4 % 2 ^ 26)) +
        2 ^ 96 * (4 * (k3 / 4 % 2 ^ 26)) := by
  unfold clamp
  have e : k0 + 2 ^ 32 * k1 + 2 ^ 64 * k2 + 2 ^ 96 * k3 =
      2 ^ 32 * (2 ^ 32 * (2 ^ 32 * k3 + k2) + k1) + k0 := by ring
  rw [e, show (0x0ffffffc0ffffffc0ffffffc0fffffff : Nat) =
      2 ^ 32 * (2 ^ 32 * (2 ^ 32 * 0x0ffffffc + 0x0ffffffc) + 0x0ffffffc) + (2 ^ 28 - 1) by norm_num,
    and_split 32 _ _ _ _ h0 (by norm_num), and_split 32 _ _ _ _ h1 (by norm_num),
    and_split 32 _ _ _ _ h2 (by norm_num), and_low, and_fffffc, and_fffffc, and_fffffc]
  ring

/-- `x &&& 0xffffff03` for `x < 2^26`. -/
theorem and_m1 (x : Nat) (hx : x < 2 ^ 26) : x &&& 0xffffff03 = x % 4 + 2 ^ 8 * (x / 2 ^ 8) := by
  have e := and_split 8 (x % 2 ^ 8) (x / 2 ^ 8) (2 ^ 2 - 1) (2 ^ 24 - 1) (Nat.mod_lt _ (by norm_num)) (by norm_num)
  rw [← split_at 8 x, and_low, and_low] at e
  rw [show (0xffffff03 : Nat) = 2 ^ 8 * (2 ^ 24 - 1) + (2 ^ 2 - 1) by norm_num, e]
  omega

/-- `x &&& 0xffffc0ff` for `x < 2^26`. -/
theorem and_m2 (x : Nat) (hx : x < 2 ^ 26) : x &&& 0xffffc0ff = x % 2 ^ 8 + 2 ^ 14 * (x / 2 ^ 14) := by
  have e1 := and_split 6 (x / 2 ^ 8 % 2 ^ 6) (x / 2 ^ 8 / 2 ^ 6) 0 (2 ^ 18 - 1) (Nat.mod_lt _ (by norm_num)) (by norm_num)
  rw [← split_at 6 (x / 2 ^ 8), and_low, Nat.and_zero] at e1
  have e := and_split 8 (x % 2 ^ 8) (x / 2 ^ 8) (2 ^ 8 - 1) (2 ^ 6 * (2 ^ 18 - 1) + 0) (Nat.mod_lt _ (by norm_num)) (by norm_num)
  rw [← split_at 8 x, and_low, e1] at e
  rw [show (0xffffc0ff : Nat) = 2 ^ 8 * (2 ^ 6 * (2 ^ 18 - 1) + 0) + (2 ^ 8 - 1) by norm_num, e]
  omega

/-- `x &&& 0xfff03fff` for `x < 2^26`. -/
theorem and_m3 (x : Nat) (hx : x < 2 ^ 26) : x &&& 0xfff03fff = x % 2 ^ 14 + 2 ^ 20 * (x / 2 ^ 20) := by
  have e1 := and_split 6 (x / 2 ^ 14 % 2 ^ 6) (x / 2 ^ 14 / 2 ^ 6) 0 (2 ^ 12 - 1) (Nat.mod_lt _ (by norm_num)) (by norm_num)
  rw [← split_at 6 (x / 2 ^ 14), and_low, Nat.and_zero] at e1
  have e := and_split 14 (x % 2 ^ 14) (x / 2 ^ 14) (2 ^ 14 - 1) (2 ^ 6 * (2 ^ 12 - 1) + 0) (Nat.mod_lt _ (by norm_num)) (by norm_num)
  rw [← split_at 14 x, and_low, e1] at e
  rw [show (0xfff03fff : Nat) = 2 ^ 14 * (2 ^ 6 * (2 ^ 12 - 1) + 0) + (2 ^ 14 - 1) by norm_num, e]
  omega

/-- The limbs `init` computes from the key words `k0..k3`. -/
def iR0 (k0 : Nat) : Nat := k0 % 2 ^ 26
def iR1 (k0 k1 : Nat) : Nat := ((k0 / 2 ^ 26 + k1 * 2 ^ 6) % 2 ^ 26) &&& 0xffffff03
def iR2 (k1 k2 : Nat) : Nat := ((k1 / 2 ^ 20 + k2 * 2 ^ 12) % 2 ^ 26) &&& 0xffffc0ff
def iR3 (k2 k3 : Nat) : Nat := ((k2 / 2 ^ 14 + k3 * 2 ^ 18) % 2 ^ 26) &&& 0xfff03fff
def iR4 (k3 : Nat) : Nat := k3 / 2 ^ 8 % 2 ^ 20

theorem divmod_ex (k n : Nat) (hn : 0 < n) : ∃ q r, r < n ∧ k = r + n * q :=
  ⟨k / n, k % n, Nat.mod_lt _ hn, (Nat.mod_add_div k n).symm⟩

theorem chunk3 (k : Nat) (hk : k < 2 ^ 32) : ∃ A B C, A < 2 ^ 26 ∧ B < 4 ∧ C < 16 ∧
    k = A + 2 ^ 26 * B + 2 ^ 28 * C := by
  obtain ⟨q1, r1, h1, rfl⟩ := divmod_ex k (2 ^ 26) (by norm_num)
  obtain ⟨q2, r2, h2, rfl⟩ := divmod_ex q1 4 (by norm_num)
  exact ⟨r1, r2, q2, h1, h2, by omega, by ring⟩

theorem chunk4 (k a b c : Nat) (hk : k < 2 ^ 32) (habc : 2 ^ a * 2 ^ b * 2 ^ c = 2 ^ 28) :
    ∃ x y z w, x < 2 ^ a ∧ y < 2 ^ b ∧ z < 2 ^ c ∧ w < 16 ∧
      k = x + 2 ^ a * y + 2 ^ a * 2 ^ b * z + 2 ^ 28 * w := by
  obtain ⟨q1, r1, h1, rfl⟩ := divmod_ex k (2 ^ a) (by positivity)
  obtain ⟨q2, r2, h2, rfl⟩ := divmod_ex q1 (2 ^ b) (by positivity)
  obtain ⟨q3, r3, h3, rfl⟩ := divmod_ex q2 (2 ^ c) (by positivity)
  refine ⟨r1, r2, r3, q3, h1, h2, h3, ?_, by rw [← habc]; ring⟩
  have e : r1 + 2 ^ a * (r2 + 2 ^ b * (r3 + 2 ^ c * q3)) =
      r1 + 2 ^ a * r2 + 2 ^ a * 2 ^ b * r3 + 2 ^ 28 * q3 := by rw [← habc]; ring
  rw [e] at hk
  have : 2 ^ 28 * q3 < 2 ^ 28 * 16 := by omega
  exact Nat.lt_of_mul_lt_mul_left this

theorem chunk4a (k : Nat) (hk : k < 2 ^ 32) : ∃ D E G H, D < 4 ∧ E < 2 ^ 18 ∧ G < 2 ^ 8 ∧ H < 16 ∧
    k = D + 4 * E + 2 ^ 20 * G + 2 ^ 28 * H := chunk4 k 2 18 8 hk (by norm_num)

theorem chunk4b (k : Nat) (hk : k < 2 ^ 32) : ∃ I J L M, I < 4 ∧ J < 2 ^ 12 ∧ L < 2 ^ 14 ∧ M < 16 ∧
    k = I + 4 * J + 2 ^ 14 * L + 2 ^ 28 * M := chunk4 k 2 12 14 hk (by norm_num)

theorem chunk4c (k : Nat) (hk : k < 2 ^ 32) : ∃ N P U T, N < 4 ∧ P < 2 ^ 6 ∧ U < 2 ^ 20 ∧ T < 16 ∧
    k = N + 4 * P + 2 ^ 8 * U + 2 ^ 28 * T := chunk4 k 2 6 20 hk (by norm_num)

set_option maxHeartbeats 4000000 in
theorem init_limbs (k0 k1 k2 k3 : Nat) (h0 : k0 < 2 ^ 32) (h1 : k1 < 2 ^ 32) (h2 : k2 < 2 ^ 32)
    (h3 : k3 < 2 ^ 32) :
    iR0 k0 ≤ 0x3ffffff ∧ iR1 k0 k1 ≤ 0x3ffff03 ∧ iR2 k1 k2 ≤ 0x3ffc0ff ∧ iR3 k2 k3 ≤ 0x3f03fff ∧
      iR4 k3 ≤ 0x00fffff ∧
      iR0 k0 + 2 ^ 26 * iR1 k0 k1 + 2 ^ 52 * iR2 k1 k2 + 2 ^ 78 * iR3 k2 k3 + 2 ^ 104 * iR4 k3 =
        clamp (k0 + 2 ^ 32 * k1 + 2 ^ 64 * k2 + 2 ^ 96 * k3) := by
  rw [clamp_eq k0 k1 k2 k3 h0 h1 h2]
  simp only [iR0, iR1, iR2, iR3, iR4]
  rw [and_m1 _ (Nat.mod_lt _ (by norm_num)), and_m2 _ (Nat.mod_lt _ (by norm_num)),
    and_m3 _ (Nat.mod_lt _ (by norm_num))]
  obtain ⟨A, B, C, hA, hB, hC, rfl⟩ := chunk3 k0 h0
  obtain ⟨D, E, G, H, hD, hE, hG, hH, rfl⟩ := chunk4a k1 h1
  obtain ⟨I, J, L, M, hI, hJ, hL, hM, rfl⟩ := chunk4b k2 h2
  obtain ⟨N, P, U, T, hN, hP, hU, hT, rfl⟩ := chunk4c k3 h3
  -- the 26-bit windows the code extracts
  have x1 : ((A + 2 ^ 26 * B + 2 ^ 28 * C) / 2 ^ 26 + (D + 4 * E + 2 ^ 20 * G + 2 ^ 28 * H) * 2 ^ 6) % 2 ^ 26 =
      B + 4 * C + 2 ^ 6 * D + 2 ^ 8 * E := by
    rw [show (A + 2 ^ 26 * B + 2 ^ 28 * C) / 2 ^ 26 = B + 4 * C by omega]
    rw [show B + 4 * C + (D + 4 * E + 2 ^ 20 * G + 2 ^ 28 * H) * 2 ^ 6 =
      (B + 4 * C + 2 ^ 6 * D + 2 ^ 8 * E) + 2 ^ 26 * (G + 2 ^ 8 * H) by ring]
    omega
  have x2 : ((D + 4 * E + 2 ^ 20 * G + 2 ^ 28 * H) / 2 ^ 20 + (I + 4 * J + 2 ^ 14 * L + 2 ^ 28 * M) * 2 ^ 12) % 2 ^ 26 =
      G + 2 ^ 8 * H + 2 ^ 12 * I + 2 ^ 14 * J := by
    rw [show (D + 4 * E + 2 ^ 20 * G + 2 ^ 28 * H) / 2 ^ 20 = G + 2 ^ 8 * H by omega]
    rw [show G + 2 ^ 8 * H + (I + 4 * J + 2 ^ 14 * L + 2 ^ 28 * M) * 2 ^ 12 =
      (G + 2 ^ 8 * H + 2 ^ 12 * I + 2 ^ 14 * J) + 2 ^ 26 * (L + 2 ^ 14 * M) by ring]
    omega
  have x3 : ((I + 4 * J + 2 ^ 14 * L + 2 ^ 28 * M) / 2 ^ 14 + (N + 4 * P + 2 ^ 8 * U + 2 ^ 28 * T) * 2 ^ 18) % 2 ^ 26 =
      L + 2 ^ 14 * M + 2 ^ 18 * N + 2 ^ 20 * P := by
    rw [show (I + 4 * J + 2 ^ 14 * L + 2 ^ 28 * M) / 2 ^ 14 = L + 2 ^ 14 * M by omega]
    rw [show L + 2 ^ 14 * M + (N + 4 * P + 2 ^ 8 * U + 2 ^ 28 * T) * 2 ^ 18 =
      (L + 2 ^ 14 * M + 2 ^ 18 * N + 2 ^ 20 * P) + 2 ^ 26 * (U + 2 ^ 20 * T) by ring]
    omega
  rw [x1, x2, x3]
  clear x1 x2 x3
  have c1 : (B + 4 * C + 2 ^ 6 * D + 2 ^ 8 * E) % 4 + 2 ^ 8 * ((B + 4 * C + 2 ^ 6 * D + 2 ^ 8 * E) / 2 ^ 8) =
      B + 2 ^ 8 * E := by omega
  have c2 : (G + 2 ^ 8 * H + 2 ^ 12 * I + 2 ^ 14 * J) % 2 ^ 8 +
      2 ^ 14 * ((G + 2 ^ 8 * H + 2 ^ 12 * I + 2 ^ 14 * J) / 2 ^ 14) = G + 2 ^ 14 * J := by omega
  have c3 : (L + 2 ^ 14 * M + 2 ^ 18 * N + 2 ^ 20 * P) % 2 ^ 14 +
      2 ^ 20 * ((L + 2 ^ 14 * M + 2 ^ 18 * N + 2 ^ 20 * P) / 2 ^ 20) = L + 2 ^ 20 * P := by omega
  have c0 : (A + 2 ^ 26 * B + 2 ^ 28 * C) % 2 ^ 26 = A := by omega
  have c4 : (N + 4 * P + 2 ^ 8 * U + 2 ^ 28 * T) / 2 ^ 8 % 2 ^ 20 = U := by omega
  have d0 : (A + 2 ^ 26 * B + 2 ^ 28 * C) % 2 ^ 28 = A + 2 ^ 26 * B := by omega
  have d1 : (D + 4 * E + 2 ^ 20 * G + 2 ^ 28 * H) / 4 % 2 ^ 26 = E + 2 ^ 18 * G := by omega
  have d2 : (I + 4 * J + 2 ^ 14 * L + 2 ^ 28 * M) / 4 % 2 ^ 26 = J + 2 ^ 12 * L := by omega
  have d3 : (N + 4 * P + 2 ^ 8 * U + 2 ^ 28 * T) / 4 % 2 ^ 26 = P + 2 ^ 6 * U := by omega
  rw [c0, c1, c2, c3, c4, d0, d1, d2, d3]
  refine ⟨by omega, by omega, by omega, by omega, by omega, ?_⟩
  ring

end AeadNoLeaksK7.Init
end

section
/-! # Separation-logic heap algebra

Ported from google-deepmind/code-verification @ 8c8d371f (Apache-2.0),
`arm64-semantics/ProofLib/CoreLemmas.lean` and `ProofLib/SepLogic/Model.lean`: the plain lemmas
about `Heap.Disjoint`, `Heap.union`, `Heap.Matches` and `sepConj`, with ProofLib's custom simp
attributes removed. -/

set_option autoImplicit false

namespace Arm64

namespace SepProp
theorem satisfies_iff {P : SepProp} {m : Memory} :
    (m ⊨ P) ↔ ∃ h : Heap, P.holds h ∧ h.Matches m := Iff.rfl
theorem holds_emp_iff {h : Heap} : (emp : SepProp).holds h ↔ h = Heap.empty := Iff.rfl
theorem holds_sepConj_iff {P Q : SepProp} {h : Heap} :
    (P ∗ Q).holds h ↔
      ∃ h₁ h₂ : Heap, h₁.Disjoint h₂ ∧ h = h₁.union h₂ ∧ P.holds h₁ ∧ Q.holds h₂ := Iff.rfl
theorem holds_sepExists_iff {α : Sort _} {P : α → SepProp} {h : Heap} :
    (sepExists P).holds h ↔ ∃ x, (P x).holds h := Iff.rfl
end SepProp

theorem holds_pointsTo8_iff {a : BitVec 64} {v : BitVec 8} {h : Heap} :
    (pointsTo8 a v).holds h ↔ h = Heap.singleton a v := Iff.rfl
theorem holds_pointsTo8RO_iff {a : BitVec 64} {v : BitVec 8} {h : Heap} :
    (pointsTo8RO a v).holds h ↔ h = Heap.singletonRO a v := Iff.rfl

namespace Heap

theorem Disjoint.symm {h₁ h₂ : Heap} (hd : h₁.Disjoint h₂) : h₂.Disjoint h₁ := by
  refine ⟨fun a => ?_, fun γ k => (hd.2.1 γ k).symm, fun γ k => (hd.2.2.1 γ k).symm,
    fun γ k oa v h => hd.2.2.2.1 γ k oa v h.symm, fun a => (hd.2.2.2.2 a).symm⟩
  rcases hd.1 a with h1 | h2 | ⟨b, h1, h2⟩
  · exact Or.inr (Or.inl h1)
  · exact Or.inl h2
  · exact Or.inr (Or.inr ⟨b, h2, h1⟩)

theorem Disjoint.of_phys_left {h₁ h₂ : Heap}
    (ha : h₁.auth = fun _ _ => none := by rfl)
    (hf : h₁.frag = fun _ _ => none := by rfl)
    (hp : ∀ a, h₁.phys a = none ∨ h₂.phys a = none ∨
      ∃ b, h₁.phys a = some (.ro b) ∧ h₂.phys a = some (.ro b))
    (hm : h₁.mapped = fun _ => false := by rfl) :
    h₁.Disjoint h₂ := by
  refine ⟨hp, fun γ k => Or.inl (congrFun (congrFun ha γ) k),
    fun γ k => Or.inl (congrFun (congrFun hf γ) k), fun γ k oa v h => ?_,
    fun a => Or.inl (congrFun hm a)⟩
  rcases h with ⟨h1, _⟩ | ⟨_, h1⟩
  · rw [congrFun (congrFun ha γ) k] at h1; contradiction
  · rw [congrFun (congrFun hf γ) k] at h1; contradiction

@[simp]
theorem disjoint_empty_left (h : Heap) : Heap.empty.Disjoint h :=
  Disjoint.of_phys_left rfl rfl (fun _ => Or.inl rfl)

@[simp]
theorem disjoint_empty_right (h : Heap) : h.Disjoint Heap.empty :=
  (disjoint_empty_left h).symm

@[simp]
theorem union_empty_left (h : Heap) : Heap.empty.union h = h := by
  cases h; rfl

@[simp]
theorem union_empty_right (h : Heap) : h.union Heap.empty = h := by
  apply Heap.ext
  · funext a; dsimp [union, empty]; cases h.phys a <;> rfl
  · funext γ k; dsimp [union, empty]; cases h.auth γ k <;> rfl
  · funext γ k; dsimp [union, empty]; cases h.frag γ k <;> rfl
  · funext a; dsimp [union, empty]; cases h.mapped a <;> rfl

theorem union_comm_of_disjoint {h₁ h₂ : Heap} (hd : h₁.Disjoint h₂) :
    h₁.union h₂ = h₂.union h₁ := by
  apply Heap.ext
  · funext a; dsimp [union]
    rcases hd.1 a with h1 | h2 | ⟨b, h1, h2⟩
    · rw [h1]; cases h₂.phys a <;> rfl
    · rw [h2]; cases h₁.phys a <;> rfl
    · rw [h1, h2]
  · funext γ k; dsimp [union]
    rcases hd.2.1 γ k with h1 | h2
    · rw [h1]; cases h₂.auth γ k <;> rfl
    · rw [h2]; cases h₁.auth γ k <;> rfl
  · funext γ k; dsimp [union]
    rcases hd.2.2.1 γ k with h1 | h2
    · rw [h1]; cases h₂.frag γ k <;> rfl
    · rw [h2]; cases h₁.frag γ k <;> rfl
  · funext a; dsimp [union]
    rcases hd.2.2.2.2 a with h1 | h2
    · rw [h1]; cases h₂.mapped a <;> rfl
    · rw [h2]; cases h₁.mapped a <;> rfl

theorem union_assoc (h₁ h₂ h₃ : Heap) :
    (h₁.union h₂).union h₃ = h₁.union (h₂.union h₃) := by
  apply Heap.ext
  · funext a; dsimp [union]; cases h₁.phys a <;> rfl
  · funext γ k; dsimp [union]; cases h₁.auth γ k <;> rfl
  · funext γ k; dsimp [union]; cases h₁.frag γ k <;> rfl
  · funext a; dsimp [union]; cases h₁.mapped a <;> rfl

theorem disjoint_union_left {h₁ h₂ h₃ : Heap} (hd12 : h₁.Disjoint h₂) :
    (h₁.union h₂).Disjoint h₃ ↔ h₁.Disjoint h₃ ∧ h₂.Disjoint h₃ := by
  constructor
  · intro hd
    have hphys1 : ∀ a, h₁.phys a = none ∨ h₃.phys a = none ∨
        ∃ b, h₁.phys a = some (.ro b) ∧ h₃.phys a = some (.ro b) := by
      intro a
      rcases hd.1 a with hu | h3 | ⟨b, hu, h3⟩
      · dsimp [union] at hu; cases h : h₁.phys a <;> simp_all
      · exact Or.inr (Or.inl h3)
      · dsimp [union] at hu
        cases h : h₁.phys a with
        | none => exact Or.inl rfl
        | some c => rw [h] at hu; exact Or.inr (Or.inr ⟨b, hu, h3⟩)
    have hphys2 : ∀ a, h₂.phys a = none ∨ h₃.phys a = none ∨
        ∃ b, h₂.phys a = some (.ro b) ∧ h₃.phys a = some (.ro b) := by
      intro a
      rcases hd.1 a with hu | h3 | ⟨b, hu, h3⟩
      · dsimp [union] at hu; cases h : h₁.phys a <;> simp_all
      · exact Or.inr (Or.inl h3)
      · dsimp [union] at hu
        cases h : h₁.phys a with
        | none => rw [h] at hu; exact Or.inr (Or.inr ⟨b, hu, h3⟩)
        | some c =>
          rw [h] at hu
          rcases hd12.1 a with h1 | h2 | ⟨b', h1, h2⟩
          · rw [h] at h1; contradiction
          · exact Or.inl h2
          · rw [h1] at h; cases h; cases hu; exact Or.inr (Or.inr ⟨b, h2, h3⟩)
    have hauth1 : ∀ γ k, h₁.auth γ k = none ∨ h₃.auth γ k = none := by
      intro γ k
      rcases hd.2.1 γ k with hu | h3
      · dsimp [union] at hu; cases h : h₁.auth γ k <;> simp_all
      · exact Or.inr h3
    have hauth2 : ∀ γ k, h₂.auth γ k = none ∨ h₃.auth γ k = none := by
      intro γ k
      rcases hd.2.1 γ k with hu | h3
      · dsimp [union] at hu; cases h : h₁.auth γ k <;> simp_all
      · exact Or.inr h3
    have hfrag1 : ∀ γ k, h₁.frag γ k = none ∨ h₃.frag γ k = none := by
      intro γ k
      rcases hd.2.2.1 γ k with hu | h3
      · dsimp [union] at hu; cases h : h₁.frag γ k <;> simp_all
      · exact Or.inr h3
    have hfrag2 : ∀ γ k, h₂.frag γ k = none ∨ h₃.frag γ k = none := by
      intro γ k
      rcases hd.2.2.1 γ k with hu | h3
      · dsimp [union] at hu; cases h : h₁.frag γ k <;> simp_all
      · exact Or.inr h3
    have hcompat1 : ∀ γ k oa v,
        ((h₁.auth γ k = some oa ∧ h₃.frag γ k = some v) ∨
         (h₃.auth γ k = some oa ∧ h₁.frag γ k = some v)) → oa = some v := by
      intro γ k oa v h
      apply hd.2.2.2.1 γ k oa v
      rcases h with ⟨ha, hf⟩ | ⟨ha, hf⟩
      ·exact Or.inl ⟨by dsimp [union]; rw [ha], hf⟩
      · exact Or.inr ⟨ha, by dsimp [union]; rw [hf]⟩
    have hcompat2 : ∀ γ k oa v,
        ((h₂.auth γ k = some oa ∧ h₃.frag γ k = some v) ∨
         (h₃.auth γ k = some oa ∧ h₂.frag γ k = some v)) → oa = some v := by
      intro γ k oa v h
      apply hd.2.2.2.1 γ k oa v
      rcases h with ⟨ha, hf⟩ | ⟨ha, hf⟩
      · rcases hd12.2.1 γ k with h1 | h2
        · exact Or.inl ⟨by dsimp [union]; rw [h1, ha], hf⟩
        · rw [ha] at h2; contradiction
      · rcases hd12.2.2.1 γ k with h1 | h2
        · exact Or.inr ⟨ha, by dsimp [union]; rw [h1, hf]⟩
        · rw [hf] at h2; contradiction
    have hmapped1 : ∀ a, h₁.mapped a = false ∨ h₃.mapped a = false := by
      intro a
      rcases hd.2.2.2.2 a with hu | h3
      · dsimp [union] at hu; cases h : h₁.mapped a <;> simp_all
      · exact Or.inr h3
    have hmapped2 : ∀ a, h₂.mapped a = false ∨ h₃.mapped a = false := by
      intro a
      rcases hd.2.2.2.2 a with hu | h3
      · dsimp [union] at hu; cases h : h₁.mapped a <;> simp_all
      · exact Or.inr h3
    exact ⟨⟨hphys1, hauth1, hfrag1, hcompat1, hmapped1⟩, ⟨hphys2, hauth2, hfrag2, hcompat2, hmapped2⟩⟩
  · rintro ⟨hd1, hd2⟩
    refine ⟨fun a => ?_, fun γ k => ?_, fun γ k => ?_, fun γ k oa v h => ?_, fun a => ?_⟩
    · dsimp [union]
      cases h : h₁.phys a with
      | none => exact hd2.1 a
      | some c =>
        rcases hd1.1 a with h1 | h3 | ⟨b, h1, h3⟩
        · rw [h] at h1; contradiction
        · exact Or.inr (Or.inl h3)
        · rw [h] at h1; exact Or.inr (Or.inr ⟨b, h1, h3⟩)
    · dsimp [union]
      cases h : h₁.auth γ k with
      | none => exact hd2.2.1 γ k
      | some oa =>
        rcases hd1.2.1 γ k with h1 | h3
        · rw [h] at h1; contradiction
        · exact Or.inr h3
    · dsimp [union]
      cases h : h₁.frag γ k with
      | none => exact hd2.2.2.1 γ k
      | some v =>
        rcases hd1.2.2.1 γ k with h1 | h3
        · rw [h] at h1; contradiction
        · exact Or.inr h3
    · rcases h with ⟨ha, hf⟩ | ⟨ha, hf⟩
      · dsimp [union] at ha
        cases h1 : h₁.auth γ k with
        | none =>
          rw [h1] at ha
          exact hd2.2.2.2.1 γ k oa v (Or.inl ⟨ha, hf⟩)
        | some oa' =>
          rw [h1] at ha; cases ha
          exact hd1.2.2.2.1 γ k oa v (Or.inl ⟨h1, hf⟩)
      · dsimp [union] at hf
        cases h1 : h₁.frag γ k with
        | none =>
          rw [h1] at hf
          exact hd2.2.2.2.1 γ k oa v (Or.inr ⟨ha, hf⟩)
        | some v' =>
          rw [h1] at hf; cases hf
          exact hd1.2.2.2.1 γ k oa v (Or.inr ⟨ha, h1⟩)
    · dsimp [union]
      cases h : h₁.mapped a with
      | false => exact hd2.2.2.2.2 a
      | true =>
        rcases hd1.2.2.2.2 a with h1 | h3
        · rw [h] at h1; contradiction
        · exact Or.inr h3

theorem disjoint_union_right {h₁ h₂ h₃ : Heap} (hd23 : h₂.Disjoint h₃) :
    h₁.Disjoint (h₂.union h₃) ↔ h₁.Disjoint h₂ ∧ h₁.Disjoint h₃ := by
  constructor
  · intro hd
    have hd' := (disjoint_union_left hd23).mp hd.symm
    exact ⟨hd'.1.symm, hd'.2.symm⟩
  · rintro ⟨hd1, hd2⟩
    exact ((disjoint_union_left hd23).mpr ⟨hd1.symm, hd2.symm⟩).symm

theorem GhostValid.of_union_left {h₁ h₂ : Heap} (hv : (h₁.union h₂).GhostValid) :
    h₁.GhostValid := by
  rcases hv with ⟨b, hb⟩
  refine ⟨b, fun γ hγ k => ?_⟩
  have ⟨hau, hfu⟩ := hb γ hγ k
  dsimp [Heap.union] at hau hfu
  constructor
  · cases h : h₁.auth γ k with
    | none => rfl
    | some _ => rw [h] at hau; contradiction
  · cases h : h₁.frag γ k with
    | none => rfl
    | some _ => rw [h] at hfu; contradiction

theorem Matches.of_union_left {h₁ h₂ : Heap} {m : Memory}
    (hm : (h₁.union h₂).Matches m) :
    h₁.Matches m :=
  ⟨fun a c h1 => hm.1 a c (by dsimp [Heap.union]; rw [h1]),
    GhostValid.of_union_left hm.2.1,
    fun a h1 => hm.2.2 a (by dsimp [Heap.union]; rw [h1, Bool.true_or])⟩

end Heap











theorem sepConj_comm (P Q : SepProp) : (P ∗ Q) = (Q ∗ P) := by
  ext h
  simp only [SepProp.holds_sepConj_iff]
  constructor
  · rintro ⟨h₁, h₂, hd, rfl, hp, hq⟩
    exact ⟨h₂, h₁, hd.symm, Heap.union_comm_of_disjoint hd, hq, hp⟩
  · rintro ⟨h₁, h₂, hd, rfl, hq, hp⟩
    exact ⟨h₂, h₁, hd.symm, Heap.union_comm_of_disjoint hd, hp, hq⟩



@[simp]
theorem sepConj_assoc (P Q R : SepProp) : ((P ∗ Q) ∗ R) = (P ∗ (Q ∗ R)) := by
  ext h
  simp only [SepProp.holds_sepConj_iff]
  constructor
  · rintro ⟨h₁₂, h₃, hd12_3, rfl, ⟨h₁, h₂, hd1_2, rfl, hp, hq⟩, hr⟩
    have ⟨hd1_3, hd2_3⟩ := (Heap.disjoint_union_left hd1_2).mp hd12_3
    exact ⟨h₁, h₂.union h₃, (Heap.disjoint_union_right hd2_3).mpr ⟨hd1_2, hd1_3⟩,
      Heap.union_assoc h₁ h₂ h₃, hp, ⟨h₂, h₃, hd2_3, rfl, hq, hr⟩⟩
  · rintro ⟨h₁, h₂₃, hd1_23, rfl, hp, ⟨h₂, h₃, hd2_3, rfl, hq, hr⟩⟩
    have ⟨hd1_2, hd1_3⟩ := (Heap.disjoint_union_right hd2_3).mp hd1_23
    exact ⟨h₁.union h₂, h₃, (Heap.disjoint_union_left hd1_2).mpr ⟨hd1_3, hd2_3⟩,
      (Heap.union_assoc h₁ h₂ h₃).symm, ⟨h₁, h₂, hd1_2, rfl, hp, hq⟩, hr⟩

instance instAssociativeSepConj : Std.Associative SepProp.sepConj where
  assoc := sepConj_assoc

instance instCommutativeSepConj : Std.Commutative SepProp.sepConj where
  comm := sepConj_comm

theorem Satisfies.of_eq {P Q : SepProp} {m : Memory}
    (h : m ⊨ P) (heq : P = Q := by ac_rfl) : m ⊨ Q :=
  heq ▸ h

@[simp]
theorem emp_sepConj (P : SepProp) : (SepProp.emp ∗ P) = P := by
  ext h
  simp only [SepProp.holds_sepConj_iff, SepProp.holds_emp_iff]
  constructor
  · rintro ⟨h₁, h₂, _, rfl, rfl, hp⟩
    simpa using hp
  · intro hp
    exact ⟨Heap.empty, h, Heap.disjoint_empty_left h, (Heap.union_empty_left h).symm, rfl, hp⟩

@[simp]
theorem sepConj_emp (P : SepProp) : (P ∗ SepProp.emp) = P := by
  rw [sepConj_comm, emp_sepConj]


end Arm64
end

section
/-! # Byte-slice ownership: reads, writes, splits

Plain-Lean replacements for the parts of DeepMind's ProofLib (google-deepmind/code-verification
@ 8c8d371f, Apache-2.0, `ProofLib/SepLogic/Bytes.lean`) that the x25519 ladder proofs use:
`a ↦ₛ bs` owns `bs` at `a`; a store to an owned byte updates the list; `pointsTo64` and `memRegion`
are byte slices. -/

set_option autoImplicit false

namespace Arm64

theorem pointsToBytes_cons (a : BitVec 64) (b : BitVec 8) (bs : List (BitVec 8)) :
    (a ↦ₛ (b :: bs)) = (a ↦₈ b) ∗ ((a + 1#64) ↦ₛ bs) := rfl
theorem pointsToBytes_nil (a : BitVec 64) : (a ↦ₛ ([] : List (BitVec 8))) = emp := rfl

namespace Heap

/-- `h` with the cell at `x` replaced by `c`. -/
def upd (h : Heap) (x : BitVec 64) (c : HeapCell) : Heap :=
  { h with phys := fun y => if y = x then some c else h.phys y }

theorem upd_union_left (h₁ h₂ : Heap) (x : BitVec 64) (c : HeapCell) :
    (h₁.union h₂).upd x c = (h₁.upd x c).union h₂ := by
  apply Heap.ext
  · funext y; by_cases hy : y = x <;> simp [upd, union, hy]
  · rfl
  · rfl
  · rfl

theorem upd_union_right (h₁ h₂ : Heap) (x : BitVec 64) (c : HeapCell) (hx : h₁.phys x = none) :
    (h₁.union h₂).upd x c = h₁.union (h₂.upd x c) := by
  apply Heap.ext
  · funext y; by_cases hy : y = x
    · subst hy; simp [upd, union, hx]
    · simp [upd, union, hy]
  · rfl
  · rfl
  · rfl

theorem Disjoint.upd_left {h₁ h₂ : Heap} (hd : h₁.Disjoint h₂) {x : BitVec 64} (c : HeapCell)
    (hx : h₂.phys x = none) : (h₁.upd x c).Disjoint h₂ := by
  refine ⟨fun y => ?_, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2⟩
  by_cases hy : y = x
  · subst hy; exact Or.inr (Or.inl hx)
  · simp only [upd, hy, if_false]; exact hd.1 y

theorem Disjoint.upd_right {h₁ h₂ : Heap} (hd : h₁.Disjoint h₂) {x : BitVec 64} (c : HeapCell)
    (hx : h₁.phys x = none) : h₁.Disjoint (h₂.upd x c) :=
  (hd.symm.upd_left c hx).symm

theorem rw_phys_right_none {h₁ h₂ : Heap} (hd : h₁.Disjoint h₂) {x : BitVec 64} {b : BitVec 8}
    (hx : h₁.phys x = some (.rw b)) : h₂.phys x = none := by
  rcases hd.1 x with h | h | ⟨b', h1, _⟩
  · rw [hx] at h; cases h
  · exact h
  · rw [hx] at h1; cases h1

theorem rw_phys_left_none {h₁ h₂ : Heap} (hd : h₁.Disjoint h₂) {x : BitVec 64} {b : BitVec 8}
    (hx : h₂.phys x = some (.rw b)) : h₁.phys x = none :=
  rw_phys_right_none hd.symm hx

end Heap

/-! ## Memory facts about `write8` -/

namespace Memory

theorem read8_write8_same' (m : Memory) (x : BitVec 64) (v : BitVec 8) :
    (m.write8 x v).read8 x = v := by
  simp [write8, read8]

theorem read8_write8_ne' (m : Memory) {x y : BitVec 64} (v : BitVec 8) (h : y ≠ x) :
    (m.write8 x v).read8 y = m.read8 y := by
  simp [write8, read8, h]

theorem perm_write8' (m : Memory) (x y : BitVec 64) (v : BitVec 8) :
    (m.write8 x v).perm y = m.perm y := by
  by_cases h : y = x
  · subst h; simp only [write8, perm, rawPerm, if_true]
    cases hc : m.cells y with
    | none => rfl
    | some c => obtain ⟨p, b⟩ := c; cases p <;> rfl
  · simp [write8, perm, h]

theorem isAnon_write8' (m : Memory) (x y : BitVec 64) (v : BitVec 8) :
    (m.write8 x v).isAnon y = m.isAnon y := by
  by_cases h : y = x
  · subst h; simp only [write8, isAnon, rawPerm, if_true]
    cases hc : m.cells y with
    | none => rfl
    | some c => obtain ⟨p, b⟩ := c; cases p <;> rfl
  · simp [write8, isAnon, h]

theorem isLazyFree_write8_same' (m : Memory) (x : BitVec 64) (v : BitVec 8) :
    (m.write8 x v).isLazyFree x = false := by
  simp only [write8, isLazyFree, rawPerm, if_true]
  cases hc : m.cells x with
  | none => rfl
  | some c => obtain ⟨p, b⟩ := c; cases p <;> rfl

theorem isLazyFree_write8_ne' (m : Memory) {x y : BitVec 64} (v : BitVec 8) (h : y ≠ x) :
    (m.write8 x v).isLazyFree y = m.isLazyFree y := by
  simp [write8, isLazyFree, h]

end Memory

namespace Heap

theorem Matches.upd_write {h : Heap} {m : Memory} (hm : h.Matches m) {x : BitVec 64} {b : BitVec 8}
    (hx : h.phys x = some (.rw b)) (v : BitVec 8) :
    (h.upd x (.rw v)).Matches (m.write8 x v) := by
  refine ⟨fun y c hy => ?_, hm.2.1, fun y hy => ?_⟩
  · by_cases hyx : y = x
    · subst hyx
      simp only [upd, if_true, Option.some.injEq] at hy
      subst hy
      have h0 := hm.1 y _ hx
      simp only at h0
      refine ⟨Memory.read8_write8_same' _ _ _, ?_, Memory.isLazyFree_write8_same' _ _ _⟩
      rw [Memory.perm_write8']; exact h0.2.1
    · simp only [upd, hyx, if_false] at hy
      have h0 := hm.1 y c hy
      rw [Memory.read8_write8_ne' _ _ hyx, Memory.perm_write8', Memory.isLazyFree_write8_ne' _ _ hyx]
      exact h0
  · have h0 := hm.2.2 y hy
    rw [Memory.perm_write8', Memory.isAnon_write8']; exact h0

end Heap

/-! ## Byte slices as heaps -/

theorem bytes_phys : ∀ {a : BitVec 64} {bs : List (BitVec 8)} {h : Heap},
    (a ↦ₛ bs).holds h → ∀ (j : Nat) (hj : j < bs.length),
      h.phys (a + BitVec.ofNat 64 j) = some (.rw bs[j])
  | _, [], _, _, j, hj => by simp at hj
  | a, b :: bs, h, hh, j, hj => by
    obtain ⟨h1, h2, hd, rfl, h1e, h2h⟩ := SepProp.holds_sepConj_iff.mp hh
    rw [holds_pointsTo8_iff] at h1e; subst h1e
    cases j with
    | zero => simp [Heap.union, Heap.singleton]
    | succ j =>
      have ih := bytes_phys h2h j (by simp at hj; omega)
      have ha : a + BitVec.ofNat 64 (j + 1) = a + 1#64 + BitVec.ofNat 64 j := by
        rw [BitVec.add_assoc]; congr 1; bv_omega
      have hne : a + 1#64 + BitVec.ofNat 64 j ≠ a := by
        intro he
        have := Heap.rw_phys_left_none hd ih
        rw [he] at this; simp [Heap.singleton] at this
      rw [ha]
      simp only [Heap.union, Heap.singleton, hne, if_false, ih, List.getElem_cons_succ]

theorem bytesRO_phys : ∀ {a : BitVec 64} {bs : List (BitVec 8)} {h : Heap},
    (a ↦ᵣ bs).holds h → ∀ (j : Nat) (hj : j < bs.length),
      h.phys (a + BitVec.ofNat 64 j) = some (.ro bs[j])
  | _, [], _, _, j, hj => by simp at hj
  | a, b :: bs, h, hh, j, hj => by
    obtain ⟨h1, h2, hd, rfl, h1e, h2h⟩ := SepProp.holds_sepConj_iff.mp hh
    rw [holds_pointsTo8RO_iff] at h1e; subst h1e
    cases j with
    | zero => simp [Heap.union, Heap.singletonRO]
    | succ j =>
      have ih := bytesRO_phys h2h j (by simp at hj; omega)
      have ha : a + BitVec.ofNat 64 (j + 1) = a + 1#64 + BitVec.ofNat 64 j := by
        rw [BitVec.add_assoc]; congr 1; bv_omega
      rw [ha]
      by_cases hne : a + 1#64 + BitVec.ofNat 64 j = a
      · -- both sides own the same read-only cell: the values agree by disjointness
        rcases hd.1 a with h0 | h0 | ⟨c, h1c, h2c⟩
        · simp [Heap.singletonRO] at h0
        · rw [← hne] at h0; rw [ih] at h0; cases h0
        · simp only [Heap.singletonRO, if_true, Option.some.injEq, HeapCell.ro.injEq] at h1c
          rw [← hne] at h2c; rw [ih] at h2c
          simp only [Option.some.injEq, HeapCell.ro.injEq] at h2c
          simp only [Heap.union, Heap.singletonRO, hne, if_true, List.getElem_cons_succ]
          rw [h1c, h2c]
      · simp only [Heap.union, Heap.singletonRO, hne, if_false, ih, List.getElem_cons_succ]

theorem bytes_upd : ∀ {a : BitVec 64} {bs : List (BitVec 8)} {h : Heap},
    (a ↦ₛ bs).holds h → ∀ (j : Nat) (hj : j < bs.length) (v : BitVec 8),
      (a ↦ₛ bs.set j v).holds (h.upd (a + BitVec.ofNat 64 j) (.rw v))
  | _, [], _, _, j, hj, _ => by simp at hj
  | a, b :: bs, h, hh, j, hj, v => by
    obtain ⟨h1, h2, hd, rfl, h1e, h2h⟩ := SepProp.holds_sepConj_iff.mp hh
    rw [holds_pointsTo8_iff] at h1e; subst h1e
    have h2a : h2.phys a = none :=
      Heap.rw_phys_right_none hd (b := b) (by simp [Heap.singleton])
    cases j with
    | zero =>
      simp only [List.set_cons_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero]
      rw [Heap.upd_union_left]
      refine SepProp.holds_sepConj_iff.mpr ⟨Heap.singleton a v, h2, ?_, ?_, rfl, h2h⟩
      · exact Heap.Disjoint.of_phys_left rfl rfl (fun y => by
          by_cases hy : y = a
          · subst hy; exact Or.inr (Or.inl h2a)
          · exact Or.inl (by simp [Heap.singleton, hy])) rfl
      · apply Heap.ext
        · funext y; by_cases hy : y = a <;> simp [Heap.upd, Heap.union, Heap.singleton, hy]
        · rfl
        · rfl
        · rfl
    | succ j =>
      have hj' : j < bs.length := by simp at hj; omega
      have ih := bytes_upd h2h j hj' v
      have ha : a + BitVec.ofNat 64 (j + 1) = a + 1#64 + BitVec.ofNat 64 j := by
        rw [BitVec.add_assoc]; congr 1; bv_omega
      have hph := bytes_phys h2h j hj'
      have hne : a + 1#64 + BitVec.ofNat 64 j ≠ a := by
        intro he; rw [he] at hph; rw [h2a] at hph; cases hph
      have h1x : (Heap.singleton a b).phys (a + 1#64 + BitVec.ofNat 64 j) = none := by
        simp [Heap.singleton, hne]
      rw [ha, Heap.upd_union_right _ _ _ _ h1x, List.set_cons_succ]
      exact SepProp.holds_sepConj_iff.mpr ⟨_, _, hd.upd_right _ h1x, rfl, rfl, ih⟩

/-! ## Satisfaction-level reads and writes -/

theorem sat_bytes_read {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (a ↦ₛ bs) ∗ F) (j : Nat) (hj : j < bs.length) :
    m.read8 (a + BitVec.ofNat 64 j) = bs[j] ∧ m.perm (a + BitVec.ofNat 64 j) = some Perm.rw ∧
      m.isLazyFree (a + BitVec.ofNat 64 j) = false := by
  obtain ⟨h, hh, hm⟩ := SepProp.satisfies_iff.mp hs
  obtain ⟨h1, h2, hd, rfl, h1h, _⟩ := SepProp.holds_sepConj_iff.mp hh
  have hp := bytes_phys h1h j hj
  have := (Heap.Matches.of_union_left hm).1 _ _ hp
  exact this

theorem sat_bytesRO_read {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (a ↦ᵣ bs) ∗ F) (j : Nat) (hj : j < bs.length) :
    m.read8 (a + BitVec.ofNat 64 j) = bs[j] ∧ (m.perm (a + BitVec.ofNat 64 j)).r = true ∧
      m.isLazyFree (a + BitVec.ofNat 64 j) = false := by
  obtain ⟨h, hh, hm⟩ := SepProp.satisfies_iff.mp hs
  obtain ⟨h1, h2, hd, rfl, h1h, _⟩ := SepProp.holds_sepConj_iff.mp hh
  have hp := bytesRO_phys h1h j hj
  have := (Heap.Matches.of_union_left hm).1 _ _ hp
  exact this

theorem sat_bytes_write {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (a ↦ₛ bs) ∗ F) (j : Nat) (hj : j < bs.length) (v : BitVec 8) :
    (m.write8 (a + BitVec.ofNat 64 j) v) ⊨ (a ↦ₛ bs.set j v) ∗ F := by
  obtain ⟨h, hh, hm⟩ := SepProp.satisfies_iff.mp hs
  obtain ⟨h1, h2, hd, rfl, h1h, h2h⟩ := SepProp.holds_sepConj_iff.mp hh
  have hp := bytes_phys h1h j hj
  refine SepProp.satisfies_iff.mpr ⟨(h1.upd (a + BitVec.ofNat 64 j) (.rw v)).union h2, ?_, ?_⟩
  · exact SepProp.holds_sepConj_iff.mpr ⟨_, _, hd.upd_left _ (Heap.rw_phys_right_none hd hp), rfl,
      bytes_upd h1h j hj v, h2h⟩
  · rw [← Heap.upd_union_left]
    exact hm.upd_write (b := bs[j]) (by simp [Heap.union, hp]) v

/-! ## Splitting byte slices -/

theorem pointsToBytes_append (a : BitVec 64) (xs ys : List (BitVec 8)) :
    (a ↦ₛ (xs ++ ys)) = (a ↦ₛ xs) ∗ ((a + BitVec.ofNat 64 xs.length) ↦ₛ ys) := by
  induction xs generalizing a with
  | nil => simp [pointsToBytes_nil]
  | cons x xs ih =>
    rw [List.cons_append, pointsToBytes_cons, pointsToBytes_cons, ih, sepConj_assoc]
    have e : a + 1#64 + BitVec.ofNat 64 xs.length = a + BitVec.ofNat 64 (x :: xs).length := by
      simp only [List.length_cons]; rw [BitVec.add_assoc]; congr 1; bv_omega
    rw [e]

theorem pointsToBytes_split (a : BitVec 64) (bs : List (BitVec 8)) (n : Nat) (hn : n ≤ bs.length) :
    (a ↦ₛ bs) = (a ↦ₛ bs.take n) ∗ ((a + BitVec.ofNat 64 n) ↦ₛ bs.drop n) := by
  have h := pointsToBytes_append a (bs.take n) (bs.drop n)
  rw [List.take_append_drop, List.length_take_of_le hn] at h
  exact h

/-- Unpack a 64-bit word into its 8 little-endian bytes. -/
def unpack64 (v : BitVec 64) : List (BitVec 8) :=
  [v.extractLsb' 0 8, v.extractLsb' 8 8, v.extractLsb' 16 8, v.extractLsb' 24 8,
   v.extractLsb' 32 8, v.extractLsb' 40 8, v.extractLsb' 48 8, v.extractLsb' 56 8]

@[simp] theorem unpack64_length (v : BitVec 64) : (unpack64 v).length = 8 := rfl

theorem pointsTo64_eq_bytes (a : BitVec 64) (v : BitVec 64) :
    (a ↦₆₄ v) = (a ↦ₛ unpack64 v) := by
  simp only [pointsTo64, unpack64, pointsToBytes_cons, pointsToBytes_nil, sepConj_emp,
    BitVec.add_zero]
  have h2 : a + 1#64 + 1#64 = a + 2#64 := by bv_omega
  have h3 : a + 2#64 + 1#64 = a + 3#64 := by bv_omega
  have h4 : a + 3#64 + 1#64 = a + 4#64 := by bv_omega
  have h5 : a + 4#64 + 1#64 = a + 5#64 := by bv_omega
  have h6 : a + 5#64 + 1#64 = a + 6#64 := by bv_omega
  have h7 : a + 6#64 + 1#64 = a + 7#64 := by bv_omega
  rw [h2, h3, h4, h5, h6, h7]

end Arm64
end

section
/-! # Regions, existentials and pure facts

`memRegion a n` (a stack frame) is a byte slice of length `n` with unknown contents; pure
assertions and separating existentials move in and out of `⊨`. -/

set_option autoImplicit false

namespace Arm64

theorem pure_sepConj_holds {φ : Prop} {P : SepProp} {h : Heap} :
    (⌜φ⌝ ∗ P).holds h ↔ φ ∧ P.holds h := by
  constructor
  · intro hh
    obtain ⟨h₁, h₂, _, rfl, ⟨rfl, hφ⟩, hp⟩ := SepProp.holds_sepConj_iff.mp hh
    exact ⟨hφ, by rw [Heap.union_empty_left]; exact hp⟩
  · rintro ⟨hφ, hp⟩
    exact SepProp.holds_sepConj_iff.mpr ⟨Heap.empty, h, Heap.disjoint_empty_left h,
      (Heap.union_empty_left h).symm, ⟨rfl, hφ⟩, hp⟩

theorem sat_pure_sep {m : Memory} {φ : Prop} {P : SepProp} : (m ⊨ ⌜φ⌝ ∗ P) ↔ φ ∧ (m ⊨ P) := by
  constructor
  · intro hs
    obtain ⟨h, hh, hm⟩ := SepProp.satisfies_iff.mp hs
    have := pure_sepConj_holds.mp hh
    exact ⟨this.1, SepProp.satisfies_iff.mpr ⟨h, this.2, hm⟩⟩
  · rintro ⟨hφ, hs⟩
    obtain ⟨h, hh, hm⟩ := SepProp.satisfies_iff.mp hs
    exact SepProp.satisfies_iff.mpr ⟨h, pure_sepConj_holds.mpr ⟨hφ, hh⟩, hm⟩

theorem sepExists_sepConj {α : Sort _} (P : α → SepProp) (Q : SepProp) :
    ((∃∗ x, P x) ∗ Q) = ∃∗ x, (P x ∗ Q) := by
  ext h
  simp only [SepProp.holds_sepConj_iff, SepProp.holds_sepExists_iff]
  constructor
  · rintro ⟨h₁, h₂, hd, rfl, ⟨x, hp⟩, hq⟩; exact ⟨x, h₁, h₂, hd, rfl, hp, hq⟩
  · rintro ⟨x, h₁, h₂, hd, rfl, hp, hq⟩; exact ⟨h₁, h₂, hd, rfl, ⟨x, hp⟩, hq⟩

theorem sat_sepExists {m : Memory} {α : Sort _} {P : α → SepProp} :
    (m ⊨ ∃∗ x, P x) ↔ ∃ x, m ⊨ P x := by
  constructor
  · intro hs
    obtain ⟨h, ⟨x, hp⟩, hm⟩ := SepProp.satisfies_iff.mp hs
    exact ⟨x, SepProp.satisfies_iff.mpr ⟨h, hp, hm⟩⟩
  · rintro ⟨x, hs⟩
    obtain ⟨h, hp, hm⟩ := SepProp.satisfies_iff.mp hs
    exact SepProp.satisfies_iff.mpr ⟨h, ⟨x, hp⟩, hm⟩

/-! ## Byte-slice heaps carry no ghost state and nothing outside the slice -/

end Arm64
end

section
/-! # 64-bit cells and byte reads: values and permissions from ownership -/

set_option autoImplicit false

namespace Arm64

theorem concat8_extract (v : BitVec 64) :
    v.extractLsb' 56 8 ++ v.extractLsb' 48 8 ++ v.extractLsb' 40 8 ++ v.extractLsb' 32 8 ++
      v.extractLsb' 24 8 ++ v.extractLsb' 16 8 ++ v.extractLsb' 8 8 ++ v.extractLsb' 0 8 = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  interval_cases i <;> simp

theorem canRead_of {m : Memory} : ∀ {x : BitVec 64} {n : Nat},
    (∀ i < n, (m.perm (x + BitVec.ofNat 64 i)).r = true ∧
      m.isLazyFree (x + BitVec.ofNat 64 i) = false) → m.canRead x n = true
  | _, 0, _ => rfl
  | x, n + 1, h => by
    have h0 := h 0 (by omega)
    simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at h0
    have ih := canRead_of (x := x + 1#64) (n := n) (fun i hi => by
      have := h (i + 1) (by omega)
      rwa [show x + BitVec.ofNat 64 (i + 1) = x + 1#64 + BitVec.ofNat 64 i by
        rw [BitVec.add_assoc]; congr 1; bv_omega] at this)
    simp only [Memory.canRead, Memory.allPerm, Memory.allNoLazyFree] at ih ⊢
    simp only [Bool.and_eq_true] at ih
    simp [h0.1, h0.2, ih.1, ih.2]

theorem canWrite_of {m : Memory} : ∀ {x : BitVec 64} {n : Nat},
    (∀ i < n, m.perm (x + BitVec.ofNat 64 i) = some Perm.rw) → m.canWrite x n = true
  | _, 0, _ => rfl
  | x, n + 1, h => by
    have h0 := h 0 (by omega)
    simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at h0
    have ih := canWrite_of (x := x + 1#64) (n := n) (fun i hi => by
      have := h (i + 1) (by omega)
      rwa [show x + BitVec.ofNat 64 (i + 1) = x + 1#64 + BitVec.ofNat 64 i by
        rw [BitVec.add_assoc]; congr 1; bv_omega] at this)
    simp only [Memory.canWrite, Memory.allPerm] at ih ⊢
    simp [h0, ih, Perm.rw]

/-- Byte `i` of `unpack64 v`. -/
theorem unpack64_getElem (v : BitVec 64) (i : Nat) (hi : i < 8) :
    (unpack64 v)[i]'(by simp; omega) = v.extractLsb' (8 * i) 8 := by
  interval_cases i <;> rfl

theorem sat64_byte {m : Memory} {a v : BitVec 64} {F : SepProp} (hs : m ⊨ (a ↦₆₄ v) ∗ F)
    (i : Nat) (hi : i < 8) :
    m.read8 (a + BitVec.ofNat 64 i) = v.extractLsb' (8 * i) 8 ∧
      m.perm (a + BitVec.ofNat 64 i) = some Perm.rw ∧
      m.isLazyFree (a + BitVec.ofNat 64 i) = false := by
  rw [pointsTo64_eq_bytes] at hs
  have := sat_bytes_read hs i (by simp; omega)
  rwa [unpack64_getElem v i hi] at this

theorem sat64_read {m : Memory} {a v : BitVec 64} {F : SepProp} (hs : m ⊨ (a ↦₆₄ v) ∗ F) :
    m.read64 a = v ∧ m.canRead a 8 = true ∧ m.canWrite a 8 = true := by
  refine ⟨?_, canRead_of (fun i hi => ?_), canWrite_of (fun i hi => (sat64_byte hs i hi).2.1)⟩
  · have h0 := (sat64_byte hs 0 (by omega)).1
    have h1 := (sat64_byte hs 1 (by omega)).1
    have h2 := (sat64_byte hs 2 (by omega)).1
    have h3 := (sat64_byte hs 3 (by omega)).1
    have h4 := (sat64_byte hs 4 (by omega)).1
    have h5 := (sat64_byte hs 5 (by omega)).1
    have h6 := (sat64_byte hs 6 (by omega)).1
    have h7 := (sat64_byte hs 7 (by omega)).1
    simp only [BitVec.ofNat_eq_ofNat, Nat.reduceMul] at h0 h1 h2 h3 h4 h5 h6 h7
    simp only [Memory.read64]
    rw [h0, h1, h2, h3, h4, h5, h6, h7]
    exact concat8_extract v
  · have := sat64_byte hs i hi
    rw [this.2.1]; exact ⟨rfl, this.2.2⟩

theorem sat64_write {m : Memory} {a v : BitVec 64} {F : SepProp} (hs : m ⊨ (a ↦₆₄ v) ∗ F)
    (w : BitVec 64) : m.write64 a w ⊨ (a ↦₆₄ w) ∗ F := by
  rw [pointsTo64_eq_bytes] at hs ⊢
  have e : ∀ i : Nat, a + BitVec.ofNat 64 i = a + BitVec.ofNat 64 i := fun _ => rfl
  have s0 := sat_bytes_write hs 0 (by simp) (w.extractLsb' 0 8)
  have s1 := sat_bytes_write s0 1 (by simp) (w.extractLsb' 8 8)
  have s2 := sat_bytes_write s1 2 (by simp) (w.extractLsb' 16 8)
  have s3 := sat_bytes_write s2 3 (by simp) (w.extractLsb' 24 8)
  have s4 := sat_bytes_write s3 4 (by simp) (w.extractLsb' 32 8)
  have s5 := sat_bytes_write s4 5 (by simp) (w.extractLsb' 40 8)
  have s6 := sat_bytes_write s5 6 (by simp) (w.extractLsb' 48 8)
  have s7 := sat_bytes_write s6 7 (by simp) (w.extractLsb' 56 8)
  clear e
  simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at s7
  simp only [Memory.write64, BitVec.add_zero]
  convert s7 using 3
  simp [unpack64]

end Arm64
end

section
/-! # Abstract machine states

Every state inside a block proof is `mkS s0 pc r sp ps m v`: the state `s0` with the program
counter, the general registers, the stack pointer, the flags, the memory and the vector registers
replaced. The instruction evaluators map such states to such states, and these lemmas let `simp`
compute the result without unfolding `State`. -/

set_option autoImplicit false

namespace AeadNoLeaksFw


open Arm64

def upd {α : Type} (r : BitVec 5 → α) (i : BitVec 5) (v : α) : BitVec 5 → α :=
  fun j => if j = i then v else r j

@[simp] theorem upd_same {α : Type} (r : BitVec 5 → α) (i : BitVec 5) (v : α) : upd r i v i = v := by
  simp [upd]

theorem upd_ne {α : Type} (r : BitVec 5 → α) {i j : BitVec 5} (v : α) (h : j ≠ i) :
    upd r i v j = r j := by
  simp [upd, h]

/-- `upd` at literal indices: `simp` decides the index comparison. -/
@[simp] theorem upd_apply {α : Type} (r : BitVec 5 → α) (i j : BitVec 5) (v : α) :
    upd r i v j = if j = i then v else r j := rfl

def mkS (s0 : State) (pc : BitVec 64) (r : BitVec 5 → BitVec 64) (sp : BitVec 64) (ps : PState)
    (m : Memory) (v : BitVec 5 → BitVec 128) : State :=
  { s0 with pc := pc, regs := ⟨r⟩, sp := sp, pstate := ps, mem := m, vregs := ⟨v⟩ }

section
variable (s0 : State) (pc : BitVec 64) (r : BitVec 5 → BitVec 64) (sp : BitVec 64) (ps : PState)
  (m : Memory) (v : BitVec 5 → BitVec 128)

@[simp] theorem mkS_pc : (mkS s0 pc r sp ps m v).pc = pc := rfl
@[simp] theorem mkS_sp : (mkS s0 pc r sp ps m v).sp = sp := rfl
@[simp] theorem mkS_mem : (mkS s0 pc r sp ps m v).mem = m := rfl
@[simp] theorem mkS_pstate : (mkS s0 pc r sp ps m v).pstate = ps := rfl
@[simp] theorem mkS_status : (mkS s0 pc r sp ps m v).status = s0.status := rfl
@[simp] theorem mkS_spAligned : (mkS s0 pc r sp ps m v).spAligned = ((sp &&& 0b1111#64) == 0#64) := rfl

@[simp] theorem mkS_readGpr (i : BitVec 5) :
    (mkS s0 pc r sp ps m v).readReg64 (.gpr i) = if i = 31#5 then 0#64 else r i := by
  simp [mkS, State.readReg64, RegFile.read]
@[simp] theorem mkS_readSp : (mkS s0 pc r sp ps m v).readReg64 .sp = sp := rfl
@[simp] theorem mkS_readXzr : (mkS s0 pc r sp ps m v).readReg64 .xzr = 0#64 := rfl

@[simp] theorem mkS_writeGpr (i : BitVec 5) (x : BitVec 64) :
    (mkS s0 pc r sp ps m v).writeReg64 (.gpr i) x =
      mkS s0 pc (if i = 31#5 then r else upd r i x) sp ps m v := by
  by_cases h : i = 31#5
  · simp [mkS, State.writeReg64, h]
  · simp [mkS, State.writeReg64, h, RegFile.write]; rfl
@[simp] theorem mkS_writeSp (x : BitVec 64) :
    (mkS s0 pc r sp ps m v).writeReg64 .sp x = mkS s0 pc r x ps m v := rfl
@[simp] theorem mkS_writeXzr (x : BitVec 64) :
    (mkS s0 pc r sp ps m v).writeReg64 .xzr x = mkS s0 pc r sp ps m v := rfl

@[simp] theorem mkS_advancePC : (mkS s0 pc r sp ps m v).advancePC = mkS s0 (pc + 4#64) r sp ps m v := rfl
@[simp] theorem mkS_setPC (q : BitVec 64) : (mkS s0 pc r sp ps m v).setPC q = mkS s0 q r sp ps m v := rfl
@[simp] theorem mkS_setPState (q : PState) :
    (mkS s0 pc r sp ps m v).setPState q = mkS s0 pc r sp q m v := rfl
@[simp] theorem mkS_setMem (q : Memory) : (mkS s0 pc r sp ps m v).setMem q = mkS s0 pc r sp ps q v := rfl

@[simp] theorem mkS_readV (i : BitVec 5) : (mkS s0 pc r sp ps m v).readVReg128 i = v i := rfl
@[simp] theorem mkS_writeV (i : BitVec 5) (x : BitVec 128) :
    (mkS s0 pc r sp ps m v).writeVReg128 i x = mkS s0 pc r sp ps m (upd v i x) := by
  simp only [mkS, State.writeVReg128, VRegFile.write]; rfl

end

/-- Register reads of the entry state, as `mkS` sees them. -/
theorem readGpr_eq (s : State) (i : BitVec 5) (h : i ≠ 31#5) :
    s.readReg64 (.gpr i) = s.regs.regs i := by
  simp [State.readReg64, RegFile.read, h]

end AeadNoLeaksFw
end

section
/-! # Execution by backward chaining, and the loop rules

`Reach cpu p s Q`: from `s` the program `p` reaches a state satisfying `Q` on `cpu`. `Reach.mk` runs one fetched
instruction on an abstract state `mkS …`; `Reach.mkC` also keeps track of the loaded code.
`Reach.loop` and `Reach.loop_from` are induction on the number of iterations left. -/

set_option autoImplicit false

namespace AeadNoLeaksFw

open Arm64 Arm64.Obj

/-! ## The CPU and the gate of an instruction

`Reach cpu p s Q`: from `s` the program `p` reaches a state satisfying `Q` by a v2 run
(`Arm64.V2.Steps Arm64.V2.isa cpu`). Every
instruction executed through `Reach.mk` carries a `Gate`: the CPU has every capability bit
`V2.baseReqs` demands and the instruction is not the `MIDR_EL1` read; then the v2 step is the v1
step. The gate of a concrete instruction is discharged by `decide +kernel` against the list of bits
`CpuHas bits cpu` the proof assumes (once per proof, not per instruction). -/

/-- `cpu` reports every bit of `bits`. -/
def CpuHas (bits : List V2.HwcapBit) (cpu : V2.Cpu) : Prop := ∀ b ∈ bits, cpu.has b = true

theorem cpuHas_nil (cpu : V2.Cpu) : CpuHas [] cpu := fun _ h => nomatch h

/-- The v2 step of `i` on `cpu` is v1's. -/
def Gate (cpu : V2.Cpu) (i : Instr) : Prop :=
  cpu.hasAll (V2.baseReqs i) = true ∧ ∀ rt, i ≠ Instr.sysReg true V2.midrSysReg rt

theorem Gate.of_has {bits : List V2.HwcapBit} {cpu : V2.Cpu} {i : Instr} (h : CpuHas bits cpu)
    (hs : ∀ b ∈ V2.baseReqs i, b ∈ bits) (hm : ∀ rt, i ≠ Instr.sysReg true V2.midrSysReg rt) :
    Gate cpu i := by
  refine ⟨?_, hm⟩
  simp only [V2.Cpu.hasAll, List.all_eq_true]
  exact fun b hb => h b (hs b hb)

theorem fetchMem_of_v1' {prog : Program} {m : Memory} {pc : BitVec 64} {i : Instr}
    (h : prog.fetchMem m pc = some i) : V2.fetchMem V2.isa prog m pc = some (.base i) := by
  unfold Program.fetchMem at h
  unfold V2.fetchMem V2.decode
  split at h
  · simp at h
  · split at h
    · simp at h
    · split at h
      · simp at h
      · rename_i h1 h2 h3
        simp [h1, h2, h3, h]

theorem v2_step_of_gate {cpu : V2.Cpu} {p : Program} {s : State} {i : Instr}
    (hrun : s.status = .Running) (hf : p.fetchMem s.mem s.pc = some i) (hg : Gate cpu i) :
    V2.Step V2.isa cpu p s (p.evalInst i s) := by
  have hx : V2.execDecoded cpu p (V2.Decoded.base (E := V2.isa) i) s = p.evalInst i s := by
    have hall : cpu.hasAll (V2.Decoded.base (E := V2.isa) i).reqs = true := hg.1
    simp only [V2.execDecoded, hall, if_true, V2.execBase]
    split
    · rename_i sysreg rt
      split
      · rename_i hm
        subst hm
        exact absurd rfl (hg.2 rt)
      · rfl
    · rfl
  rw [← hx]
  exact V2.Step.exec hrun (fetchMem_of_v1' hf)

def Reach (cpu : V2.Cpu) (p : Program) (s : State) (Q : State → Prop) : Prop :=
  ∃ sf, V2.Steps V2.isa cpu p s sf ∧ Q sf

theorem Reach.done {cpu : V2.Cpu} {p : Program} {s : State} {Q : State → Prop} (h : Q s) :
    Reach cpu p s Q :=
  ⟨s, V2.Steps.refl s, h⟩

theorem Reach.exec {cpu : V2.Cpu} {p : Program} {s : State} {Q : State → Prop} {i : Instr}
    (hrun : s.status = .Running) (hf : p.fetchMem s.mem s.pc = some i) (hg : Gate cpu i)
    (h : Reach cpu p (execInstWithSvc (evalSvc p.svc) i s) Q) : Reach cpu p s Q := by
  obtain ⟨sf, hst2, hq⟩ := h
  exact ⟨sf, V2.Steps.step (v2_step_of_gate hrun hf hg) hst2, hq⟩

theorem Reach.mono {cpu : V2.Cpu} {p : Program} {s : State} {Q Q' : State → Prop}
    (h : Reach cpu p s Q) (hq : ∀ s, Q s → Q' s) : Reach cpu p s Q' := by
  obtain ⟨sf, hst2, h⟩ := h; exact ⟨sf, hst2, hq _ h⟩

theorem pc_add (b : BitVec 64) (k j : Nat) :
    b + BitVec.ofNat 64 k + BitVec.ofNat 64 j = b + BitVec.ofNat 64 (k + j) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

/-! ## Loops -/

end AeadNoLeaksFw
end

section
/-! # The placed program: environment, hooks, and instruction fetch through code slices

`P pl ex` is `bsslAeadLib.program pl ex`. No hook has its entry point inside the text
block (`hook_none_in`); at an external function's address the hook is that function's
(`hook_extern`).

Instructions are fetched **through a code slice**, so that the 66,656-byte code list is traversed
once per function and never evaluated again:

```
theorem sl_foo : Slice 0x2a0 [0xd503245f#32, 0xb940f043#32, …] := by
  unfold Slice; decide +kernel
theorem f_2a4 (hP : …Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x2a4) = some (…) :=
  fetch_slice hP hCL sl_foo 1 0x2a4 (by rfl) (by decide) (by decide +kernel) (by rfl)
```
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksFw

open Arm64 Arm64.Obj ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState 
open AeadNoLeaksBoringssl

abbrev P (pl : Placement) (ex : String → Option (State → State)) : Program :=
  bsslAeadLib.program pl ex

theorem lib_text : bsslAeadLib.text = bsslAeadText := by
  unfold bsslAeadLib; rfl

theorem text_code : bsslAeadText.code = bsslAeadPlacedCode := by
  unfold bsslAeadText; rfl

theorem code_length : bsslAeadPlacedCode.length = 28888 := by decide +kernel

theorem text_length : bsslAeadLib.text.code.length = 28888 := by
  rw [lib_text, text_code, code_length]

theorem text_align : bsslAeadText.align = 64 := by unfold bsslAeadText; rfl

theorem patched_length_gen (blk : CodeBlock) (pl : Placement) :
    (blk.patched pl).length = 4 * (blk.code.length / 4) := by
  unfold CodeBlock.patched
  rw [List.length_flatMap]
  have : ∀ n, (List.map (fun j => (bytesOfWordLE (blk.patchedWord pl (4 * j))).length)
      (List.range n)).sum = 4 * n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih]
      simp [bytesOfWordLE, bytesLE]; omega
  exact this _

theorem patched_length (pl : Placement) :
    (bsslAeadLib.text.patched pl).length = 28888 := by
  rw [patched_length_gen, text_length]

theorem prog_code (pl : Placement) (ex : String → Option (State → State)) :
    (P pl ex).code = bsslAeadLib.text.patched pl := by
  rw [P, PlacedLib.program]

theorem prog_base (pl : Placement) (ex : String → Option (State → State)) :
    (P pl ex).base = pl.base := by
  rw [P, PlacedLib.program]

/-! ## The environment -/

section
variable {cpu : V2.Cpu} {env : LibEnv} {ex : String → Option (State → State)}

theorem cpuOk (h : EnvOk cpu env ex) : CpuOk cpu := h.1
theorem placeable (h : EnvOk cpu env ex) : bsslAeadLib.Placeable env.pl := h.2.1

end

theorem textPlaceable {pl : Placement} (hP : bsslAeadLib.Placeable pl) :
    bsslAeadText.Placeable pl := lib_text ▸ hP.text

theorem base_mod4 {pl : Placement} (hP : bsslAeadLib.Placeable pl) :
    pl.base.toNat % 4 = 0 := by
  have := (textPlaceable hP).base_aligned
  rw [text_align] at this; omega

theorem base_nowrap {pl : Placement} (hP : bsslAeadLib.Placeable pl) :
    pl.base.toNat + 28888 ≤ 2 ^ 64 := by
  have := (textPlaceable hP).no_wrap
  rwa [text_code, code_length] at this

/-! ## Hooks -/

theorem stub_far {pl : Placement} (hP : bsslAeadLib.Placeable pl) (e : String)
    (he : e ∈ bsslAeadText.externs) : 28888 ≤ (pl.ρ e - pl.base).toNat := by
  have := ((textPlaceable hP).externs_ok e he).2
  rwa [text_code, code_length] at this

theorem prog_externAt (pl : Placement) (ex : String → Option (State → State)) (a : BitVec 64) :
    (P pl ex).externAt? a =
      ((bsslAeadText.externs.map fun e' => (e', (pl.ρ e' - pl.base).toNat)).findSome?
        (fun (n, o) => if o == (a - pl.base).toNat then ex n else none)).or
      (bsslAeadText.symbols.findSome?
        (fun (n, o) => if o == (a - pl.base).toNat then (none : Option (State → State)) else none)) := by
  simp only [Program.externAt?, Program.hookAtOff?, P, PlacedLib.program, lib_text]

theorem findSome_none {α β : Type} (L : List α) (f : α → Option β) (h : ∀ x ∈ L, f x = none) :
    L.findSome? f = none := by
  rw [List.findSome?_eq_none_iff]; exact h

/-- No hook has its entry point inside the text block. -/
theorem hook_none_in {pl : Placement} (hP : bsslAeadLib.Placeable pl)
    (ex : String → Option (State → State)) {off : Nat} (hoff : off < 28888) :
    (P pl ex).externAt? (pl.base + BitVec.ofNat 64 off) = none := by
  have e : (pl.base + BitVec.ofNat 64 off - pl.base).toNat = off := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]; omega
  rw [prog_externAt, e]
  rw [findSome_none, findSome_none]
  · rfl
  · intro x _; exact ite_self _
  · intro x hx
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp hx
    have := stub_far hP e' he'
    have hne : ((pl.ρ e' - pl.base).toNat == off) = false := by
      simp only [beq_eq_false_iff_ne]; omega
    simp only [hne, Bool.false_eq_true, ite_false]

/-! ## Fetch -/

theorem length_bytesOfWordLE (w : BitVec 32) : (bytesOfWordLE w).length = 4 := by
  simp [bytesOfWordLE, bytesLE]

theorem drop_take_flatMap_bytesOfWordLE {α : Type} (g : α → BitVec 32) :
    ∀ (L : List α) (j : Nat) (hj : j < L.length),
      ((L.flatMap fun a => bytesOfWordLE (g a)).drop (4 * j)).take 4 =
        bytesOfWordLE (g (L[j]'hj))
  | [], _, hj => by simp at hj
  | a :: L, 0, _ => by
    simp only [List.flatMap_cons, Nat.mul_zero, List.drop_zero, List.getElem_cons_zero]
    rw [List.take_append_of_le_length (by simp [length_bytesOfWordLE])]
    exact List.take_of_length_le (by simp [length_bytesOfWordLE])
  | a :: L, j + 1, hj => by
    simp only [List.flatMap_cons, List.getElem_cons_succ]
    rw [show 4 * (j + 1) = (bytesOfWordLE (g a)).length + 4 * j by
          simp [length_bytesOfWordLE]; omega,
      ← List.drop_drop, List.drop_left]
    exact drop_take_flatMap_bytesOfWordLE g L j (by simp at hj; omega)

theorem take4_drop_patched {blk : CodeBlock} {pl : Placement} {off : Nat}
    (hal : off % 4 = 0) (hlen : off + 4 ≤ blk.code.length) :
    ((blk.patched pl).drop off).take 4 = bytesOfWordLE (blk.patchedWord pl off) := by
  have hj : off / 4 < (List.range (blk.code.length / 4)).length := by
    simp only [List.length_range]; omega
  have h := drop_take_flatMap_bytesOfWordLE (fun j => blk.patchedWord pl (4 * j))
    (List.range (blk.code.length / 4)) (off / 4) hj
  rw [List.getElem_range, show 4 * (off / 4) = off by omega] at h
  exact h

theorem codeLoaded_cell {p : Program} {m : Memory} (h : p.CodeLoaded m) (i : Nat)
    (hi : i < p.code.length) :
    m.read8 (p.base + BitVec.ofNat 64 i) = p.code[i] ∧
    m.perm (p.base + BitVec.ofNat 64 i) = some Perm.rx := by
  unfold Program.CodeLoaded at h
  exact ⟨(h.2.2 i hi).1, (h.2.2 i hi).2.1⟩

/-- Byte `k < 4` of the word at aligned offset `off` of the placed code. -/
theorem read8_code {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) {off k : Nat}
    (hal : off % 4 = 0) (hlen : off + 4 ≤ 28888) (hk : k < 4) :
    m.read8 (pl.base + BitVec.ofNat 64 off + BitVec.ofNat 64 k) =
      (bsslAeadLib.text.patchedWord pl off).extractLsb' (8 * k) 8 ∧
    m.perm (pl.base + BitVec.ofNat 64 off + BitVec.ofNat 64 k) = some Perm.rx := by
  have hl : (P pl ex).code.length = 28888 := by rw [prog_code]; exact patched_length pl
  have h := codeLoaded_cell hCL (off + k) (by omega)
  have ha : pl.base + BitVec.ofNat 64 off + BitVec.ofNat 64 k =
      (P pl ex).base + BitVec.ofNat 64 (off + k) := by
    rw [prog_base, pc_add]
  rw [ha]
  refine ⟨?_, h.2⟩
  rw [h.1]
  have ht := take4_drop_patched (blk := bsslAeadLib.text) (pl := pl) hal
    (by rw [text_length]; exact hlen)
  have e1 : (P pl ex).code[off + k]'(by omega) =
      (((bsslAeadLib.text.patched pl).drop off).take 4)[k]'(by
        simp [List.length_take, List.length_drop, patched_length]; omega) := by
    simp only [List.getElem_take, List.getElem_drop, prog_code]
  rw [e1]
  simp only [ht, bytesOfWordLE, bytesLE, List.getElem_map, List.getElem_range]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth]
  have : 8 * k + i < 32 := by omega
  simp [hi, this]; omega

/-- Fetch at an aligned offset of the block: decode of the relocated word. -/
theorem fetch_word {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : bsslAeadLib.Placeable pl)
    (hCL : (P pl ex).CodeLoaded m) {off : Nat} (hal : off % 4 = 0) (hlen : off + 4 ≤ 28888) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) =
      decode (bsslAeadText.patchedWord pl off) := by
  rw [← lib_text]
  have hb4 := base_mod4 hP
  have hnw := base_nowrap hP
  have hpc : (pl.base + BitVec.ofNat 64 off).toNat % 4 = 0 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have h1 : off % 2 ^ 64 = off := Nat.mod_eq_of_lt (by omega)
    have h2 : (pl.base.toNat + off) % 2 ^ 64 = pl.base.toNat + off := Nat.mod_eq_of_lt (by omega)
    rw [h1, h2]; omega
  have r0 := read8_code hCL hal hlen (k := 0) (by omega)
  have r1 := read8_code hCL hal hlen (k := 1) (by omega)
  have r2 := read8_code hCL hal hlen (k := 2) (by omega)
  have r3 := read8_code hCL hal hlen (k := 3) (by omega)
  simp only [Program.fetchMem, hook_none_in hP ex (show off < 28888 by omega), Option.isSome_none,
    Bool.false_eq_true, if_false, hpc, ne_eq, not_true_eq_false]
  generalize ha : pl.base + BitVec.ofNat 64 off = a at *
  simp only [Nat.mul_zero, Nat.mul_one, Nat.reduceMul] at r0 r1 r2 r3
  have hx : m.canExec a 4 = true := by
    simp only [Memory.canExec, Memory.allPerm, BitVec.add_assoc, BitVec.reduceAdd]
    simp only [BitVec.add_zero] at r0
    simp [r0.2, r1.2, r2.2, r3.2, Perm.rx]
  simp only [hx, Bool.not_true, Bool.false_eq_true, if_false]
  congr 1
  simp only [Memory.read32]
  rw [r0.1, r1.1, r2.1, r3.1]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  interval_cases i <;> simp

theorem patchedWord_plain (pl : Placement) {off : Nat}
    (h : bsslAeadText.relocAt? off = none) :
    bsslAeadText.patchedWord pl off = bsslAeadText.wordAt off := by
  simp [CodeBlock.patchedWord, h]

/-! ## Code slices -/

/-- The bytes of the code at offset `F` are the little-endian words `W`. Prove it once per
function (or per segment) by `unfold Slice; decide +kernel`. -/
def Slice (F : Nat) (W : List (BitVec 32)) : Prop :=
  (bsslAeadPlacedCode.drop F).take (4 * W.length) = W.flatMap bytesOfWordLE

theorem wordOfBytesLE_flatMap (W : List (BitVec 32)) (i : Nat) (hi : i < W.length)
    (code : List (BitVec 8)) (F : Nat)
    (h : (code.drop F).take (4 * W.length) = W.flatMap bytesOfWordLE) :
    wordOfBytesLE code (F + 4 * i) = W[i] := by
  have h4 := drop_take_flatMap_bytesOfWordLE (fun w => w) W i hi
  rw [← h] at h4
  have hbyte : ∀ k, k < 4 → code.getD (F + 4 * i + k) 0#8 = (W[i]).extractLsb' (8 * k) 8 := by
    intro k hk
    have := congrArg (fun l : List (BitVec 8) => l[k]?) h4
    simp only [List.getElem?_take, List.getElem?_drop, if_pos hk,
      if_pos (show 4 * i + k < 4 * W.length by omega)] at this
    rw [List.getD_eq_getElem?_getD, Nat.add_assoc, this]
    have e : (bytesOfWordLE W[i])[k]? = some ((W[i]).extractLsb' (8 * k) 8) := by
      rw [List.getElem?_eq_getElem (by rw [length_bytesOfWordLE]; exact hk)]
      simp only [bytesOfWordLE, bytesLE, List.getElem_map, List.getElem_range, Option.some.injEq]
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth]
      have : 8 * k + j < 32 := by omega
      simp [hj, this]; omega
    rw [e]; rfl
  have b0 := hbyte 0 (by omega)
  have b1 := hbyte 1 (by omega)
  have b2 := hbyte 2 (by omega)
  have b3 := hbyte 3 (by omega)
  rw [Nat.add_zero] at b0
  unfold wordOfBytesLE
  rw [b0, b1, b2, b3]
  generalize W[i] = w
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
  interval_cases j <;> simp

theorem wordAt_of_slice {F : Nat} {W : List (BitVec 32)} (S : Slice F W) (i : Nat)
    (hi : i < W.length) : bsslAeadText.wordAt (F + 4 * i) = W[i] := by
  unfold CodeBlock.wordAt
  rw [text_code]
  exact wordOfBytesLE_flatMap W i hi _ F S

/-- Fetch of the unrelocated instruction `i` of a slice, at offset `off = F + 4 i`. -/
theorem fetch_slice {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : bsslAeadLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m)
    {F : Nat} {W : List (BitVec 32)} (S : Slice F W) (i off : Nat) {w : BitVec 32} {ins : Instr}
    (hw : W[i]? = some w) (hoff : off = F + 4 * i ∧ off % 4 = 0 ∧ off + 4 ≤ 28888)
    (hr : bsslAeadText.relocAt? off = none) (hd : decode w = some ins) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) = some ins := by
  obtain ⟨hi, hw'⟩ := List.getElem?_eq_some_iff.mp hw
  rw [fetch_word hP hCL hoff.2.1 hoff.2.2, patchedWord_plain pl hr, hoff.1,
    wordAt_of_slice S i hi, hw', hd]

/-- No relocation lies in `[F, F + len)`: then `relocAt?` is `none` there. -/
theorem relocAt_none_of_range {F len off : Nat}
    (h : (bsslAeadText.relocs.all fun r => decide (r.off < F ∨ F + len ≤ r.off)) = true)
    (h1 : F ≤ off) (h2 : off < F + len) : bsslAeadText.relocAt? off = none := by
  unfold CodeBlock.relocAt?
  rw [List.find?_eq_none]
  intro r hr
  have := of_decide_eq_true (List.all_eq_true.mp h r hr)
  simp only [beq_iff_eq]; omega

/-! ## Function addresses -/

theorem fnAddr_of {pl : Placement} {name : String} {off : Nat}
    (h : lookup name bsslAeadText.symbols = some off) :
    bsslAeadLib.fnAddr pl name = pl.base + BitVec.ofNat 64 off := by
  simp only [PlacedLib.fnAddr, lib_text, h, Option.getD_some]

end AeadNoLeaksFw
end

section
/-! # One lemma per integer instruction shape, on abstract states `mkS` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksFw

open Arm64 Arm64.Obj

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

end exec

/-! ## Flags of `cmp` -/

theorem readGpr_unfold (s : State) (i : BitVec 5) :
    s.readReg64 (.gpr i) = if i = 31#5 then 0#64 else s.regs.regs i := by
  simp [State.readReg64, RegFile.read]

end AeadNoLeaksFw
end

section
/-! # Relocated instructions: GOT accesses, `ADRP`+`ADD`, and direct branches

* `got_direct`, `got_load`: the two instructions `adrp xN, :got:sym; ldr xN, [xN, :got_lo12:sym]`,
  relaxed (`gotDirect`) or not, leave in `xN` the symbol's address, respectively the word of the GOT
  slot.
* `adrp_add`: an adjacent `adrp xN, sym; add xN, xN, :lo12:sym` pair, relaxed or not, leaves
  `sym + addend` in `xN`.
* `fetch_adrp`, `fetch_addlo`: the same two relocations when not adjacent.
* `fetch_bl`, `fetch_b`: a relocated `bl sym` / `b sym` branches to `sym`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksFw

variable {cpu : Arm64.V2.Cpu}

open Arm64 Arm64.Obj ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState 
open AeadNoLeaksBoringssl

/-! ## Decoding by masks -/

/-! ## Page arithmetic -/

/-! ## The patched words decode -/

/-! ## Relocation entries of the block -/

/-! ## Branches -/

/-! ## `ADRP` and `ADD :lo12:`, not adjacent -/

/-! ## The adjacent `ADRP`+`ADD` pair -/

/-! ## GOT accesses -/

end AeadNoLeaksFw
end

section
/-! # Loads and stores inside owned or read-only byte lists; stack regions

* `memRegion_split`, `memRegion_merge`: stack frames.
* `Readable m a bs`: the bytes of `bs` at `a` are readable and hold `bs` (from `a ↦ₛ bs` or
  `a ↦ᵣ bs`), with `read128_of`, `read64_of`, `read32_of`, `canRead_slice`.
* `sat_write128`, `sat_write64'`: a store inside owned bytes. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksFw

open Arm64 Arm64.Obj

/-- The `n` little-endian bytes of `v`. -/
def leBytes {w : Nat} (n : Nat) (v : BitVec w) : List (BitVec 8) :=
  (List.range n).map fun i => v.extractLsb' (8 * i) 8

/-! ## Reading -/

/-- The bytes at `a` are `bs`, readable and not lazily freed. -/
def Readable (m : Memory) (a : BitVec 64) (bs : List (BitVec 8)) : Prop :=
  ∀ (j : Nat) (hj : j < bs.length), m.read8 (a + BitVec.ofNat 64 j) = bs[j] ∧
    (m.perm (a + BitVec.ofNat 64 j)).r = true ∧ m.isLazyFree (a + BitVec.ofNat 64 j) = false

theorem readable_of_rw {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (a ↦ₛ bs) ∗ F) : Readable m a bs := by
  intro j hj
  obtain ⟨h1, h2, h3⟩ := sat_bytes_read hs j hj
  exact ⟨h1, by rw [h2]; rfl, h3⟩

theorem readable_of_ro {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (a ↦ᵣ bs) ∗ F) : Readable m a bs :=
  fun j hj => sat_bytesRO_read hs j hj

theorem readable_of_bytesIn {m : Memory} {ro : Bool} {a : BitVec 64} {bs : List (BitVec 8)}
    {F : SepProp} (hs : m ⊨ ChachaPolyBoringsslV2.bytesIn ro a bs ∗ F) : Readable m a bs := by
  cases ro
  · exact readable_of_rw hs
  · exact readable_of_ro hs

theorem add_add_ofNat (a : BitVec 64) (x y : Nat) :
    a + BitVec.ofNat 64 x + BitVec.ofNat 64 y = a + BitVec.ofNat 64 (x + y) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

theorem canRead_slice {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off n : Nat) (hn : off + n ≤ bs.length) : m.canRead (a + BitVec.ofNat 64 off) n = true := by
  refine canRead_of fun i hi => ?_
  rw [add_add_ofNat]
  exact (h (off + i) (by omega)).2

theorem read8_of {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (j : Nat) (hj : j < bs.length) : m.read8 (a + BitVec.ofNat 64 j) = bs[j] := (h j hj).1

/-- Byte `j` of a `read64` is the memory byte at `a + j`. -/
theorem read64_byte (m : Memory) (a : BitVec 64) (j : Nat) (hj : j < 8) :
    (m.read64 a).extractLsb' (8 * j) 8 = m.read8 (a + BitVec.ofNat 64 j) := by
  simp only [Memory.read64]
  rw [show a + 0#64 = a + BitVec.ofNat 64 0 by rfl]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb']
  interval_cases j <;> interval_cases i <;> simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_append] <;> simp

/-- Byte `j` of a `read128` is the memory byte at `a + j`. -/
theorem read128_byte (m : Memory) (a : BitVec 64) (j : Nat) (hj : j < 16) :
    (m.read128 a).extractLsb' (8 * j) 8 = m.read8 (a + BitVec.ofNat 64 j) := by
  simp only [Memory.read128]
  by_cases h : j < 8
  · have : (m.read64 (a + 8#64) ++ m.read64 a).extractLsb' (8 * j) 8 =
        (m.read64 a).extractLsb' (8 * j) 8 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
      simp [show 8 * j + i < 64 by omega]
    rw [this, read64_byte m a j h]
  · have : (m.read64 (a + 8#64) ++ m.read64 a).extractLsb' (8 * j) 8 =
        (m.read64 (a + 8#64)).extractLsb' (8 * (j - 8)) 8 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
      rw [show 8 * j + i - 64 = 8 * (j - 8) + i by omega]
      simp [show ¬ 8 * j + i < 64 by omega]
    rw [this, read64_byte m (a + 8#64) (j - 8) (by omega),
      show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_add_ofNat,
      show 8 + (j - 8) = j by omega]

/-- A `read128` inside readable bytes, byte by byte. -/
theorem read128_of {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off : Nat) (hn : off + 16 ≤ bs.length) (j : Nat) (hj : j < 16) :
    (m.read128 (a + BitVec.ofNat 64 off)).extractLsb' (8 * j) 8 = bs[off + j]'(by omega) := by
  rw [read128_byte _ _ _ hj, add_add_ofNat]
  exact (h (off + j) (by omega)).1

/-! ## Writing -/

/-- `bs` with `new` written over it at offset `off`. -/
def splice (bs : List (BitVec 8)) (off : Nat) (new : List (BitVec 8)) : List (BitVec 8) :=
  bs.take off ++ new ++ bs.drop (off + new.length)

theorem splice_length (bs new : List (BitVec 8)) (off : Nat) (h : off + new.length ≤ bs.length) :
    (splice bs off new).length = bs.length := by
  simp [splice]; omega

theorem leBytes_length {w : Nat} (n : Nat) (v : BitVec w) : (leBytes n v).length = n := by
  simp [leBytes]

theorem leBytes_getElem {w : Nat} (n : Nat) (v : BitVec w) (j : Nat)
    (hj : j < (leBytes n v).length) : (leBytes n v)[j] = v.extractLsb' (8 * j) 8 := by
  simp [leBytes]

theorem leBytes16_split (v : BitVec 128) :
    leBytes 16 v = unpack64 (v.extractLsb' 0 64) ++ unpack64 (v.extractLsb' 64 64) := by
  apply List.ext_getElem (by simp [leBytes_length])
  intro j h1 h2
  rw [leBytes_getElem]
  rw [leBytes_length] at h1
  rw [List.getElem_append]
  split
  · rename_i h
    rw [unpack64_length] at h
    rw [unpack64_getElem _ _ h]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb']
    simp [hi, show 8 * j + i < 64 by omega]
  · rename_i h
    rw [unpack64_length] at h
    simp only [unpack64_length]
    rw [unpack64_getElem _ _ (by omega)]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb']
    simp [hi, show 8 * (j - 8) + i < 64 by omega,
      show 64 + (8 * (j - 8) + i) = 8 * j + i by omega]

/-- A 64-bit store at offset `off` of owned bytes. -/
theorem sat_write64' {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (a ↦ₛ bs) ∗ F) (off : Nat) (h : off + 8 ≤ bs.length) (w : BitVec 64) :
    m.canWrite (a + BitVec.ofNat 64 off) 8 = true ∧
    m.write64 (a + BitVec.ofNat 64 off) w ⊨ (a ↦ₛ splice bs off (unpack64 w)) ∗ F := by
  have e1 : (a ↦ₛ bs) = (a ↦ₛ bs.take off) ∗
      (((a + BitVec.ofNat 64 off) ↦ₛ (bs.drop off).take 8) ∗
        ((a + BitVec.ofNat 64 (off + 8)) ↦ₛ bs.drop (off + 8))) := by
    rw [pointsToBytes_split a bs off (by omega),
      pointsToBytes_split _ (bs.drop off) 8 (by simp; omega), List.drop_drop, add_add_ofNat]
  have lmid : ((bs.drop off).take 8).length = 8 := by simp; omega
  have conv : ∀ l : List (BitVec 8), l.length = 8 → ∃ v : BitVec 64, unpack64 v = l := by
    intro l hl
    match l, hl with
    | [b0, b1, b2, b3, b4, b5, b6, b7], _ =>
      refine ⟨b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0, ?_⟩
      simp only [unpack64, List.cons.injEq, and_true]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      · apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
        interval_cases i <;> simp
  obtain ⟨old, hold⟩ := conv _ lmid
  rw [e1, ← hold, ← pointsTo64_eq_bytes] at hs
  have hs' : m ⊨ ((a + BitVec.ofNat 64 off) ↦₆₄ old) ∗
      ((a ↦ₛ bs.take off) ∗ ((a + BitVec.ofNat 64 (off + 8)) ↦ₛ bs.drop (off + 8)) ∗ F) :=
    Satisfies.of_eq hs (by ac_rfl)
  refine ⟨(sat64_read hs').2.2, ?_⟩
  have hw := sat64_write hs' w
  have e : splice bs off (unpack64 w) = bs.take off ++ (unpack64 w ++ bs.drop (off + 8)) := by
    simp [splice]
  rw [e, pointsToBytes_append, pointsToBytes_append, ← pointsTo64_eq_bytes]
  have l1 : (bs.take off).length = off := by simp; omega
  rw [l1, add_add_ofNat, show off + (unpack64 w).length = off + 8 by simp]
  exact Satisfies.of_eq hw (by ac_rfl)

/-- A 128-bit store at offset `off` of owned bytes. -/
theorem sat_write128 {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (a ↦ₛ bs) ∗ F) (off : Nat) (h : off + 16 ≤ bs.length) (w : BitVec 128) :
    m.canWrite (a + BitVec.ofNat 64 off) 16 = true ∧
    m.write128 (a + BitVec.ofNat 64 off) w ⊨ (a ↦ₛ splice bs off (leBytes 16 w)) ∗ F := by
  have h1 := sat_write64' hs off (by omega) (w.extractLsb' 0 64)
  have l1 : (splice bs off (unpack64 (w.extractLsb' 0 64))).length = bs.length :=
    splice_length _ _ _ (by simp; omega)
  have h2 := sat_write64' h1.2 (off + 8) (by omega) (w.extractLsb' 64 64)
  have h0 := sat_write64' hs (off + 8) (by omega) (w.extractLsb' 64 64)
  refine ⟨?_, ?_⟩
  · refine canWrite_of fun i hi => ?_
    have := sat_bytes_read hs (off + i) (by omega)
    rw [add_add_ofNat]; exact this.2.1
  · have e : splice (splice bs off (unpack64 (w.extractLsb' 0 64))) (off + 8)
        (unpack64 (w.extractLsb' 64 64)) = splice bs off (leBytes 16 w) := by
      rw [leBytes16_split]
      unfold splice
      simp only [unpack64_length, List.length_append]
      have lt : (bs.take off).length = off := by simp; omega
      have l2 : (bs.take off ++ unpack64 (w.extractLsb' 0 64)).length = off + 8 := by
        rw [List.length_append, lt, unpack64_length]
      rw [List.take_left' l2, show off + 8 + 8 = off + 16 by omega, List.drop_append,
        List.drop_of_length_le (show (bs.take off ++ unpack64 (w.extractLsb' 0 64)).length ≤ off + 16
          by omega), l2, List.nil_append, List.drop_drop,
        show off + 8 + (off + 16 - (off + 8)) = off + (8 + 8) by omega]
      simp only [List.append_assoc]
    rw [← e]
    simp only [Memory.write128, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_add_ofNat]
    exact h2.2

end AeadNoLeaksFw
end

section
/-! # Entering a contract, calls, and returning

* `internalOk_of` / `publicOk_of`: reduce a judgment to a run from an entry state, with `EnvOk`
  unpacked and the library's read-only data objects (`roData`) held beside the frame.
* `done_of_mkS`: the final state of a run satisfies the judgment.
* `call_entry` / `call_internal`: a call (`bl`, `blr`, or a tail `b`) to a function through its
  contract is one step of the caller.
* `hook_entry`, `call_memcpy`/`call_memset`/`call_memcmp` specs: the same for a hooked external
  function. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksFw

variable {cpu : Arm64.V2.Cpu}

open Arm64 Arm64.Obj ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState 
open AeadNoLeaksBoringssl
open VerifiedLibraries.Musl

/-! ## Judgments -/

/-- What the library lends every call beside the precondition: the read-only data objects and the
two weak GOT slots (`withData`). -/
def Lent (pl : Placement) : SepProp := roData pl ∗ weakGot pl

/-- The goal of a run: the final state of the subroutine entered at `s0` (a normal return). -/
def Done {α : Type} (pl : Placement) (spec : Spec α) (x : α) (R : SepProp) (s0 sf : State) : Prop :=
  Returned s0 sf ∧ CallingConventionPreserved s0 sf ∧
    (sf.mem ⊨ spec.post x s0 sf ∗ Lent pl ∗ R)

/-- The general goal of a run: any outcome the spec (with the lent data) allows. -/
def Outcome {α : Type} (pl : Placement) (spec : Spec α) (x : α) (R : SepProp) (s0 sf : State) : Prop :=
  SubroutineOutcome (withData pl spec) x R s0 sf

theorem outcome_of_done {α : Type} {pl : Placement} {spec : Spec α} {x : α} {R : SepProp}
    {s0 sf : State} (h : Done pl spec x R s0 sf) : Outcome pl spec x R s0 sf :=
  Or.inl ⟨h.1, h.2.1, Satisfies.of_eq h.2.2 (by simp only [withData, Lent, sepConj_assoc])⟩

/-- The hypotheses of a run from the entry of a judgment: `EnvOk` unpacked by the caller (see
`Program`), the entry state running at `entry`, the precondition with `Lent` and the frame, the stack
aligned, the code loaded. -/
def EntryOk {α : Type} (cpu : V2.Cpu) (env : LibEnv) (ex : String → Option (State → State))
    (entry : BitVec 64) (spec : Spec α) (x : α) (R : SepProp) (s0 : State) : Prop :=
  EnvOk cpu env ex ∧ s0.pc = entry ∧ s0.status = .Running ∧
    (s0.mem ⊨ spec.pre x s0 ∗ Lent env.pl ∗ R) ∧ (s0.sp &&& 0b1111#64) = 0#64 ∧
    (P env.pl ex).CodeLoaded s0.mem

/-- `codeOkAll` from runs reaching any allowed outcome. -/
theorem codeOkAll_of' {α : Type} {entry : Placement → BitVec 64} {spec : V2.Cpu → LibEnv → Spec α}
    (h : ∀ (cpu : V2.Cpu) (env : LibEnv) (ex : String → Option (State → State)) (x : α) (R : SepProp)
      (s0 : State), EntryOk cpu env ex (entry env.pl) (spec cpu env) x R s0 →
        Reach cpu (P env.pl ex) s0 (Outcome env.pl (spec cpu env) x R s0)) :
    codeOkAll entry spec := by
  intro cpu env ex hE x R s0 hpc hrun hpre hal hCL
  obtain ⟨sf, hst, ho⟩ := h cpu env ex x R s0 ⟨hE, hpc, hrun,
    Satisfies.of_eq hpre (by simp only [withData, Lent, sepConj_assoc]),
    by simpa [State.spAligned] using hal, hCL⟩
  exact ⟨sf, hst, ho⟩

/-- `codeOkAll` from runs reaching a normal return. -/
theorem codeOkAll_of {α : Type} {entry : Placement → BitVec 64} {spec : V2.Cpu → LibEnv → Spec α}
    (h : ∀ (cpu : V2.Cpu) (env : LibEnv) (ex : String → Option (State → State)) (x : α) (R : SepProp)
      (s0 : State), EntryOk cpu env ex (entry env.pl) (spec cpu env) x R s0 →
        Reach cpu (P env.pl ex) s0 (Done env.pl (spec cpu env) x R s0)) :
    codeOkAll entry spec :=
  codeOkAll_of' fun cpu env ex x R s0 he =>
    Reach.mono (h cpu env ex x R s0 he) fun _ hd => outcome_of_done hd

/-- The entry address of a symbol of the block. -/
theorem fnAddr_entry {name : String} {off : Nat} (hsym : lookup name bsslAeadText.symbols = some off) :
    (fun pl => bsslAeadLib.fnAddr pl name) = fun pl => pl.base + BitVec.ofNat 64 off := by
  funext pl; exact fnAddr_of hsym

theorem internalOkAll_of {α : Type} {name : String} {spec : V2.Cpu → LibEnv → Spec α} (off : Nat)
    (hsym : lookup name bsslAeadText.symbols = some off)
    (hmem : name ∈ bsslAeadText.symbols.map Prod.fst)
    (h : codeOkAll (fun pl => pl.base + BitVec.ofNat 64 off) spec) :
    internalOkAll name spec :=
  ⟨hmem, by rw [show (fun pl => lib.fnAddr pl name) = _ from fnAddr_entry hsym]; exact h⟩

/-- A return from an abstract state: `pc` the entry `x30`, `sp` and the callee-saved registers
those of entry, and the postcondition in memory. -/
theorem done_of_mkS {α : Type} {pl : Placement} {spec : Spec α} {x : α} {R : SepProp}
    {s0 s1 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} (hrun : s1.status = .Running)
    (hpc : pc = s0.regs.regs 30#5) (hsp : sp = s0.sp)
    (hr : ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → r k = s0.regs.regs k)
    (hv : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
      (v k).truncate 64 = (s0.vregs.regs k).truncate 64)
    (hpost : m ⊨ spec.post x s0 (mkS s1 pc r sp ps m v) ∗ Lent pl ∗ R) :
    Done pl spec x R s0 (mkS s1 pc r sp ps m v) := by
  refine ⟨⟨?_, hsp, hrun⟩, ⟨hsp, ?_⟩, hpost⟩
  · rw [mkS_pc, hpc]; rfl
  · have g : ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 →
        (mkS s1 pc r sp ps m v).readReg64 (.gpr k) = s0.readReg64 (.gpr k) := by
      intro k h1 h2
      have hk : k ≠ 31#5 := by intro e; subst e; simp at h2
      rw [mkS_readGpr, if_neg hk, readGpr_eq s0 k hk, hr k h1 h2]
    have w : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
        ((mkS s1 pc r sp ps m v).vregs.read k).truncate 64 = (s0.vregs.read k).truncate 64 :=
      fun k h1 h2 => hv k h1 h2
    refine ⟨g _ (by decide) (by decide), g _ (by decide) (by decide), g _ (by decide) (by decide),
      g _ (by decide) (by decide), g _ (by decide) (by decide), g _ (by decide) (by decide),
      g _ (by decide) (by decide), g _ (by decide) (by decide), g _ (by decide) (by decide),
      g _ (by decide) (by decide), g 29#5 (by decide) (by decide), ?_⟩
    simp only [calleeSavedVRegs, VRegFile.calleeSaved]
    rw [w 8#5 (by decide) (by decide), w 9#5 (by decide) (by decide),
      w 10#5 (by decide) (by decide), w 11#5 (by decide) (by decide),
      w 12#5 (by decide) (by decide), w 13#5 (by decide) (by decide),
      w 14#5 (by decide) (by decide), w 15#5 (by decide) (by decide)]

/-! ## Calls -/

/-! ## Hooks -/

section
variable {env : LibEnv} {ex : String → Option (State → State)}

end

end AeadNoLeaksFw
end

section
/-! # One lemma per vector instruction shape, on abstract states `mkS`

Vector results are stated through `lo`, `hi` (the 64-bit halves), `pm` (the 64 × 64 carry-less
product) and `rev64`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksFw

open Arm64 Arm64.Obj

/-- Low 64 bits. -/
def lo (v : BitVec 128) : BitVec 64 := v.extractLsb' 0 64
/-- High 64 bits. -/
def hi (v : BitVec 128) : BitVec 64 := v.extractLsb' 64 64
/-- The `PMULL` product. -/
def pm (a b : BitVec 64) : BitVec 128 := polyMul 64 a b

/-- `REV64` on one doubleword, 8-bit elements (as the semantics computes it). -/
def revD (d : BitVec 64) : BitVec 64 := Id.run do
  let mut acc : BitVec 64 := 0#64
  let m64 : BitVec 64 := (1#64 <<< 8) - 1#64
  for i in [0:8] do
    let elem := (d >>> (i * 8)) &&& m64
    acc := acc ||| (elem <<< ((8 - 1 - i) * 8))
  return acc

theorem lo_append (a b : BitVec 64) : lo (a ++ b) = b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [lo, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hi']

theorem hi_append (a b : BitVec 64) : hi (a ++ b) = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [hi, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hi']

theorem hi_lo_self (y : BitVec 128) : hi y ++ lo y = y := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [lo, hi, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h : i < 64
  · simp [h]
  · simp [h, show i - 64 < 64 by omega, show 64 + (i - 64) = i by omega]

theorem trunc64_eq_lo (v : BitVec 128) : v.truncate 64 = lo v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [lo, hi]

theorem ext8_eq (vm vn : BitVec 128) : ((vm ++ vn) >>> (8 * 8)).truncate 128 = lo vm ++ hi vn := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_append, lo, hi, BitVec.getLsbD_extractLsb']
  interval_cases i <;> simp

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

/-! ## Loads and stores of vector registers

`LD1`/`ST1` of 1–4 `Q` registers, without and with post-increment by the transfer size
(`rm = 31`), and `LDR`/`STR`/`LDP`/`STP` of `Q` registers. -/

theorem ex_ldrq_off (t n : BitVec 5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hc : m.canRead (r n + off) 16 = true) :
    execInstWithSvc svc (.ldrSimd .Q128 t (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps m (upd v t (m.read128 (r n + off))) := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, AddrMode.baseReg,
    Memory.readSimdSized, hn, hc]

theorem ex_strq_off (t n : BitVec 5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hc : m.canWrite (r n + off) 16 = true) :
    execInstWithSvc svc (.strSimd .Q128 t (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps (m.write128 (r n + off) (v t)) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, AddrMode.baseReg,
    Memory.writeSimdSized, hn, hc]

end exec

end AeadNoLeaksFw
end

section
/-! # Abstract states with `RegFile` / `VRegFile` (the pilot's style), over the framework

`mkS s0 pc m ps rf vf` is the entry state `s0` with `pc`, memory, flags, general and vector
registers replaced; `Reach cpu pl ex Q s`: from `s` the placed program reaches a state satisfying `Q`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPolyPort

variable {cpu : Arm64.V2.Cpu}

open Arm64 Arm64.Obj
open AeadNoLeaksFw (P)

/-! ## Abstract states -/

/-- The abstract state: `s0` with `pc`, memory, flags and both register files replaced. -/
def mkS (s0 : State) (pc : BitVec 64) (m : Memory) (ps : PState) (rf : RegFile) (vf : VRegFile) :
    State :=
  { s0 with pc := pc, mem := m, pstate := ps, regs := rf, vregs := vf }

section
variable (s0 : State) (pc : BitVec 64) (m : Memory) (ps : PState) (rf : RegFile) (vf : VRegFile)

@[simp] theorem mkS_mem : (mkS s0 pc m ps rf vf).mem = m := rfl
@[simp] theorem mkS_pc : (mkS s0 pc m ps rf vf).pc = pc := rfl
@[simp] theorem mkS_sp : (mkS s0 pc m ps rf vf).sp = s0.sp := rfl
@[simp] theorem mkS_status : (mkS s0 pc m ps rf vf).status = s0.status := rfl
@[simp] theorem mkS_pstate : (mkS s0 pc m ps rf vf).pstate = ps := rfl
@[simp] theorem mkS_vregs : (mkS s0 pc m ps rf vf).vregs = vf := rfl
@[simp] theorem mkS_regs : (mkS s0 pc m ps rf vf).regs = rf := rfl

end

end ChachaPolyPort
end

section
/-! # One `Reach` transformer per instruction shape

Each `r_*` lemma reduces `Reach` at an abstract state to `Reach` at its successor, with the new
register value in a clean form (vector results through `Ghash.lo`/`hi`/`pm`). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPolyPort

open Arm64 Arm64.Obj
open AeadNoLeaksFw (P lo hi pm revD trunc64_eq_lo ext8_eq)

variable {cpu : Arm64.V2.Cpu} {pl : Placement} {ex : String → Option (State → State)} {Q : State → Prop} {s0 : State} {pc : BitVec 64} {m : Memory}
  {ps : PState} {rf : RegFile} {vf : VRegFile}


/-! ## Vector moves -/


/-! ## General-register steps of `aes_v8_encrypt` -/

/-! ## Naming values and reading register files -/

@[simp] theorem vread_write_same (vf : VRegFile) (i : BitVec 5) (v : BitVec 128) :
    (vf.write i v).read i = v := by simp [VRegFile.read, VRegFile.write]

@[simp] theorem vread_write_ne (vf : VRegFile) {i j : BitVec 5} (v : BitVec 128) (h : j ≠ i) :
    (vf.write i v).read j = vf.read j := by simp [VRegFile.read, VRegFile.write, h]

@[simp] theorem gread_write_same (rf : RegFile) (i : BitVec 5) (v : BitVec 64) :
    (rf.write i v).read i = v := by simp [RegFile.read, RegFile.write]

@[simp] theorem gread_write_ne (rf : RegFile) {i j : BitVec 5} (v : BitVec 64) (h : j ≠ i) :
    (rf.write i v).read j = rf.read j := by simp [RegFile.read, RegFile.write, h]

/-- Keeps the names that the `open … (…)` lines list reachable when a solution is pruned. -/
instance portKeep : Inhabited Unit :=
  have _ := (@AeadNoLeaksFw.lo, @AeadNoLeaksFw.hi, @AeadNoLeaksFw.pm, @AeadNoLeaksFw.revD)
  have _ := @AeadNoLeaksFw.trunc64_eq_lo
  have _ := @AeadNoLeaksFw.ext8_eq
  have _ := @AeadNoLeaksFw.lo_append
  have _ := @AeadNoLeaksFw.hi_append
  have _ := @AeadNoLeaksFw.hi_lo_self
  ⟨()⟩

end ChachaPolyPort
end

section
/-! # Bytes of 128-bit values: memory loads, byte reversal, SP 800-38D block conversion -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPolyPort

open Arm64 Arm64.Obj
open AeadNoLeaksFw (lo hi revD lo_append hi_append)

end ChachaPolyPort
end

section
/-! # The shared stepping library for Debian's AArch64 AES-GCM (everything)

Import this module, or the parts: `MkS` (abstract states), `Exec` (`Reach`, loop rules),
`Program` (environment, hooks, fetch through code slices), `Int` / `Vec` (instruction lemmas),
`Reloc` (relocated instructions), `Mem` (loads and stores in owned bytes), `Call` (judgments,
calls, hooks). Namespace `AeadNoLeaksFw` (heap and separation-logic lemmas are in `Arm64`). -/
end

section
set_option autoImplicit false

namespace AeadNoLeaksK7

open Poly1305Boringssl

/-- The 32-bit little-endian word at byte offset `off` of `bs`, as a natural number. -/
def u32At (bs : List (BitVec 8)) (off : Nat) : Nat :=
  leBytesToNum ((bs.drop off).take 4)

/-- Limb `r_i` (`i ≤ 4`) of the state bytes `st`. -/
def rLimb (st : List (BitVec 8)) (i : Nat) : Nat := u32At st (4 * i)

/-- Limb `s_i` (`1 ≤ i ≤ 4`) of the state bytes `st`. -/
def sLimb (st : List (BitVec 8)) (i : Nat) : Nat := u32At st (16 + 4 * i)

/-- Limb `h_i` (`i ≤ 4`) of the state bytes `st`. -/
def hLimb (st : List (BitVec 8)) (i : Nat) : Nat := u32At st (36 + 4 * i)

/-- The number with radix-`2^26` limbs `f 0, …, f 4`. -/
def limbVal (f : Nat → Nat) : Nat :=
  f 0 + 2 ^ 26 * f 1 + 2 ^ 52 * f 2 + 2 ^ 78 * f 3 + 2 ^ 104 * f 4

/-- An invariant of the first 56 bytes of the state: `r_i` at most the masks
`CRYPTO_poly1305_init` applies, `s_i = 5 r_i`, and the accumulator limbs bounded
(`h0 < 2^31 + 2^29 + 2^27`, `h1, …, h4 < 2^26`). -/
def StateOk (st : List (BitVec 8)) : Prop :=
  st.length = 56 ∧
  rLimb st 0 ≤ 0x3ffffff ∧ rLimb st 1 ≤ 0x3ffff03 ∧ rLimb st 2 ≤ 0x3ffc0ff ∧
  rLimb st 3 ≤ 0x3f03fff ∧ rLimb st 4 ≤ 0x00fffff ∧
  (∀ i, 1 ≤ i → i ≤ 4 → sLimb st i = 5 * rLimb st i) ∧
  hLimb st 0 < 2 ^ 31 + 2 ^ 29 + 2 ^ 27 ∧ (∀ i, 1 ≤ i → i ≤ 4 → hLimb st i < 2 ^ 26)


end AeadNoLeaksK7
end

section
set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK7

open Arm64 Arm64.Obj AeadNoLeaksFw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl

/-- The placed program. -/
abbrev prog (pl : Placement) (ex : String → Option (State → State)) : Program := P pl ex

/-! ## Running with the code loaded

`Run cpu pl ex s Q`: if the code is loaded in `s`, the v2 run on `cpu` reaches a state satisfying `Q`. -/

def Run (cpu : V2.Cpu) (pl : Placement) (ex : String → Option (State → State)) (s : State)
    (Q : State → Prop) : Prop :=
  (prog pl ex).CodeLoaded s.mem → Reach cpu (prog pl ex) s Q

section
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}

theorem Run.done {s : State} {Q : State → Prop} (h : Q s) : Run cpu pl ex s Q :=
  fun _ => Reach.done h

theorem Run.congr {s s' : State} {Q : State → Prop} (h : s' = s)
    (H : Run cpu pl ex s' Q) : Run cpu pl ex s Q := by subst h; exact H

/-- One instruction, with its gate. -/
theorem Run.exec {s : State} {Q : State → Prop} {i : Instr}
    (hrun : s.status = .Running)
    (hf : (prog pl ex).CodeLoaded s.mem → (prog pl ex).fetchMem s.mem s.pc = some i)
    (hg : Gate cpu i)
    (h : Run cpu pl ex (execInstWithSvc (evalSvc (prog pl ex).svc) i s) Q) : Run cpu pl ex s Q := by
  intro hCL
  have hst : Step (prog pl ex) s (execInstWithSvc (evalSvc (prog pl ex).svc) i s) := Step.exec hrun (hf hCL)
  exact Reach.exec hrun (hf hCL) hg
    (h (Arm64Facts.steps_codeLoaded_v2 (Steps.step hst (Steps.refl _)) hCL))

/-- One instruction at an abstract state; the gate is discharged as in `AeadNoLeaksFw.Reach.mk`. -/
theorem Run.mk {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
    {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    {Q : State → Prop} {i : Instr} (hrun : s0.status = .Running)
    (hf : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m pc = some i)
    (h : Run cpu pl ex (execInstWithSvc (evalSvc (prog pl ex).svc) i (mkS s0 pc r sp ps m v)) Q)
    (hg : Gate cpu i := by
      first
        | exact Gate.of_has ‹CpuHas _ cpu› (by first | decide +kernel | (intro b hb; simp [V2.baseReqs] at hb)) (fun rt h => by cases h)
        | exact Gate.of_has (cpuHas_nil cpu) (by first | decide +kernel | (intro b hb; simp [V2.baseReqs] at hb)) (fun rt h => by cases h)) :
    Run cpu pl ex (mkS s0 pc r sp ps m v) Q :=
  Run.exec hrun hf hg h

end

end AeadNoLeaksK7
end

section
set_option autoImplicit false

namespace AeadNoLeaksK7

open Arm64 Arm64.Obj AeadNoLeaksFw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl

theorem canRead_of {m : Memory} : ∀ {x : BitVec 64} {n : Nat},
    (∀ i < n, (m.perm (x + BitVec.ofNat 64 i)).r = true ∧
      m.isLazyFree (x + BitVec.ofNat 64 i) = false) → m.canRead x n = true
  | _, 0, _ => rfl
  | x, n + 1, h => by
    have h0 := h 0 (by omega)
    simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at h0
    have ih := canRead_of (x := x + 1#64) (n := n) (fun i hi => by
      have := h (i + 1) (by omega)
      rwa [show x + BitVec.ofNat 64 (i + 1) = x + 1#64 + BitVec.ofNat 64 i by
        rw [BitVec.add_assoc]; congr 1; bv_omega] at this)
    simp only [Memory.canRead, Memory.allPerm, Memory.allNoLazyFree] at ih ⊢
    simp only [Bool.and_eq_true] at ih
    simp [h0.1, h0.2, ih.1, ih.2]

theorem canWrite_of {m : Memory} : ∀ {x : BitVec 64} {n : Nat},
    (∀ i < n, m.perm (x + BitVec.ofNat 64 i) = some Perm.rw) → m.canWrite x n = true
  | _, 0, _ => rfl
  | x, n + 1, h => by
    have h0 := h 0 (by omega)
    simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at h0
    have ih := canWrite_of (x := x + 1#64) (n := n) (fun i hi => by
      have := h (i + 1) (by omega)
      rwa [show x + BitVec.ofNat 64 (i + 1) = x + 1#64 + BitVec.ofNat 64 i by
        rw [BitVec.add_assoc]; congr 1; bv_omega] at this)
    simp only [Memory.canWrite, Memory.allPerm] at ih ⊢
    simp [h0, ih, Perm.rw]

/-- Owned bytes are readable and writable. -/
theorem sat_bytes_canRW {m : Memory} {a : BitVec 64} {K : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (a ↦ₛ K) ∗ F) : m.canRead a K.length = true ∧ m.canWrite a K.length = true := by
  refine ⟨canRead_of fun i hi => ?_, canWrite_of fun i hi => (sat_bytes_read hs i hi).2.1⟩
  have := sat_bytes_read hs i hi
  rw [this.2.1]; exact ⟨rfl, this.2.2⟩

/-! ## Words as byte lists -/

/-- The 4 little-endian bytes of a 32-bit word. -/
def unpack32 (v : BitVec 32) : List (BitVec 8) :=
  [v.extractLsb' 0 8, v.extractLsb' 8 8, v.extractLsb' 16 8, v.extractLsb' 24 8]

@[simp] theorem unpack32_length (v : BitVec 32) : (unpack32 v).length = 4 := rfl

theorem leBytesToNum_unpack32 (v : BitVec 32) :
    Poly1305Boringssl.leBytesToNum (unpack32 v) = v.toNat := by
  simp only [unpack32, Poly1305Boringssl.leBytesToNum, List.foldr_cons, List.foldr_nil,
    BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  have := v.isLt
  omega

theorem leBytesToNum_unpack64 (v : BitVec 64) :
    Poly1305Boringssl.leBytesToNum (unpack64 v) = v.toNat := by
  simp only [unpack64, Poly1305Boringssl.leBytesToNum, List.foldr_cons, List.foldr_nil,
    BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  have := v.isLt
  omega

theorem or8 (x y : Nat) (hy : y < 2 ^ 8) : x <<< 8 ||| y = x * 2 ^ 8 + y := by
  rw [← Nat.shiftLeft_add_eq_or_of_lt hy, Nat.shiftLeft_eq]

/-! ## Reads and writes of a whole small list -/

theorem list4 {K : List (BitVec 8)} (h : K.length = 4) :
    ∃ b0 b1 b2 b3, K = [b0, b1, b2, b3] := by
  match K, h with
  | [b0, b1, b2, b3], _ => exact ⟨b0, b1, b2, b3, rfl⟩

theorem list8 {K : List (BitVec 8)} (h : K.length = 8) :
    ∃ b0 b1 b2 b3 b4 b5 b6 b7, K = [b0, b1, b2, b3, b4, b5, b6, b7] := by
  match K, h with
  | [b0, b1, b2, b3, b4, b5, b6, b7], _ => exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, rfl⟩

theorem sat32_read {m : Memory} {p : BitVec 64} {K : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (p ↦ₛ K) ∗ F) (hK : K.length = 4) :
    (m.read32 p).toNat = Poly1305Boringssl.leBytesToNum K ∧ m.canRead p 4 = true ∧
      m.canWrite p 4 = true := by
  obtain ⟨b0, b1, b2, b3, rfl⟩ := list4 hK
  have rw4 := sat_bytes_canRW hs
  refine ⟨?_, rw4.1, rw4.2⟩
  have h0 := (sat_bytes_read hs 0 (by simp)).1
  have h1 := (sat_bytes_read hs 1 (by simp)).1
  have h2 := (sat_bytes_read hs 2 (by simp)).1
  have h3 := (sat_bytes_read hs 3 (by simp)).1
  simp only [BitVec.ofNat_eq_ofNat, List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1 h2 h3
  simp only [Memory.read32]
  rw [h0, h1, h2, h3]
  simp only [BitVec.toNat_append, Poly1305Boringssl.leBytesToNum, List.foldr_cons, List.foldr_nil]
  have := b0.isLt; have := b1.isLt; have := b2.isLt; have := b3.isLt
  rw [or8 _ _ b0.isLt, or8 _ _ b1.isLt, or8 _ _ b2.isLt]
  omega

theorem sat32_write {m : Memory} {p : BitVec 64} {K : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (p ↦ₛ K) ∗ F) (hK : K.length = 4) (w : BitVec 32) :
    m.write32 p w ⊨ (p ↦ₛ unpack32 w) ∗ F := by
  have s0 := sat_bytes_write hs 0 (by omega) (w.extractLsb' 0 8)
  have s1 := sat_bytes_write s0 1 (by simp; omega) (w.extractLsb' 8 8)
  have s2 := sat_bytes_write s1 2 (by simp; omega) (w.extractLsb' 16 8)
  have s3 := sat_bytes_write s2 3 (by simp; omega) (w.extractLsb' 24 8)
  simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at s3
  simp only [Memory.write32, BitVec.add_zero]
  obtain ⟨b0, b1, b2, b3, rfl⟩ := list4 hK
  convert s3 using 3
  simp [unpack32]

theorem sat64_read' {m : Memory} {p : BitVec 64} {K : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (p ↦ₛ K) ∗ F) (hK : K.length = 8) :
    (m.read64 p).toNat = Poly1305Boringssl.leBytesToNum K ∧ m.canRead p 8 = true ∧
      m.canWrite p 8 = true := by
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, rfl⟩ := list8 hK
  have rw8 := sat_bytes_canRW hs
  refine ⟨?_, rw8.1, rw8.2⟩
  have h0 := (sat_bytes_read hs 0 (by simp)).1
  have h1 := (sat_bytes_read hs 1 (by simp)).1
  have h2 := (sat_bytes_read hs 2 (by simp)).1
  have h3 := (sat_bytes_read hs 3 (by simp)).1
  have h4 := (sat_bytes_read hs 4 (by simp)).1
  have h5 := (sat_bytes_read hs 5 (by simp)).1
  have h6 := (sat_bytes_read hs 6 (by simp)).1
  have h7 := (sat_bytes_read hs 7 (by simp)).1
  simp only [BitVec.ofNat_eq_ofNat, List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1 h2 h3 h4 h5 h6 h7
  simp only [Memory.read64]
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  simp only [BitVec.toNat_append, Poly1305Boringssl.leBytesToNum, List.foldr_cons, List.foldr_nil]
  have := b0.isLt; have := b1.isLt; have := b2.isLt; have := b3.isLt
  have := b4.isLt; have := b5.isLt; have := b6.isLt; have := b7.isLt
  rw [or8 _ _ b0.isLt, or8 _ _ b1.isLt, or8 _ _ b2.isLt, or8 _ _ b3.isLt, or8 _ _ b4.isLt,
    or8 _ _ b5.isLt, or8 _ _ b6.isLt]
  omega

theorem sat64_write' {m : Memory} {p : BitVec 64} {K : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (p ↦ₛ K) ∗ F) (hK : K.length = 8) (w : BitVec 64) :
    m.write64 p w ⊨ (p ↦ₛ unpack64 w) ∗ F := by
  have s0 := sat_bytes_write hs 0 (by omega) (w.extractLsb' 0 8)
  have s1 := sat_bytes_write s0 1 (by simp; omega) (w.extractLsb' 8 8)
  have s2 := sat_bytes_write s1 2 (by simp; omega) (w.extractLsb' 16 8)
  have s3 := sat_bytes_write s2 3 (by simp; omega) (w.extractLsb' 24 8)
  have s4 := sat_bytes_write s3 4 (by simp; omega) (w.extractLsb' 32 8)
  have s5 := sat_bytes_write s4 5 (by simp; omega) (w.extractLsb' 40 8)
  have s6 := sat_bytes_write s5 6 (by simp; omega) (w.extractLsb' 48 8)
  have s7 := sat_bytes_write s6 7 (by simp; omega) (w.extractLsb' 56 8)
  simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at s7
  simp only [Memory.write64, BitVec.add_zero]
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, rfl⟩ := list8 hK
  convert s7 using 3
  simp [unpack64]

/-! ## Focusing on a slice of an owned list -/

theorem sat_focus {m : Memory} {a : BitVec 64} {L : List (BitVec 8)} {F : SepProp} {i n : Nat}
    (hs : m ⊨ (a ↦ₛ L) ∗ F) (hi : i + n ≤ L.length) :
    m ⊨ ((a + BitVec.ofNat 64 i) ↦ₛ (L.drop i).take n) ∗
      ((a ↦ₛ L.take i) ∗ ((a + BitVec.ofNat 64 (i + n)) ↦ₛ L.drop (i + n)) ∗ F) := by
  rw [pointsToBytes_split a L i (by omega),
    pointsToBytes_split (a + BitVec.ofNat 64 i) (L.drop i) n (by simp; omega),
    List.drop_drop, pc_add] at hs
  exact Satisfies.of_eq hs

theorem sat_unfocus {m : Memory} {a : BitVec 64} {L K : List (BitVec 8)} {F : SepProp} {i n : Nat}
    (hs : m ⊨ ((a + BitVec.ofNat 64 i) ↦ₛ K) ∗
      ((a ↦ₛ L.take i) ∗ ((a + BitVec.ofNat 64 (i + n)) ↦ₛ L.drop (i + n)) ∗ F))
    (hK : K.length = n) (hi : i + n ≤ L.length) :
    m ⊨ (a ↦ₛ (L.take i ++ K ++ L.drop (i + n))) ∗ F := by
  rw [pointsToBytes_append, pointsToBytes_append, List.length_append, List.length_take, hK,
    Nat.min_eq_left (by omega)]
  exact Satisfies.of_eq hs

/-- A 32-bit word inside an owned list: its value, and that it is readable and writable. -/
theorem sat_read32_at {m : Memory} {a : BitVec 64} {L : List (BitVec 8)} {F : SepProp} {i : Nat}
    (hs : m ⊨ (a ↦ₛ L) ∗ F) (hi : i + 4 ≤ L.length) :
    (m.read32 (a + BitVec.ofNat 64 i)).toNat = AeadNoLeaksK7.u32At L i ∧
      m.canRead (a + BitVec.ofNat 64 i) 4 = true ∧ m.canWrite (a + BitVec.ofNat 64 i) 4 = true :=
  sat32_read (sat_focus hs hi) (by simp; omega)

theorem sat_write32_at {m : Memory} {a : BitVec 64} {L : List (BitVec 8)} {F : SepProp} {i : Nat}
    (hs : m ⊨ (a ↦ₛ L) ∗ F) (hi : i + 4 ≤ L.length) (w : BitVec 32) :
    m.write32 (a + BitVec.ofNat 64 i) w ⊨ (a ↦ₛ (L.take i ++ unpack32 w ++ L.drop (i + 4))) ∗ F :=
  sat_unfocus (sat32_write (sat_focus hs hi) (by simp; omega) w) (unpack32_length w) hi

theorem sat_read64_at {m : Memory} {a : BitVec 64} {L : List (BitVec 8)} {F : SepProp} {i : Nat}
    (hs : m ⊨ (a ↦ₛ L) ∗ F) (hi : i + 8 ≤ L.length) :
    (m.read64 (a + BitVec.ofNat 64 i)).toNat = Poly1305Boringssl.leBytesToNum ((L.drop i).take 8) ∧
      m.canRead (a + BitVec.ofNat 64 i) 8 = true ∧ m.canWrite (a + BitVec.ofNat 64 i) 8 = true :=
  sat64_read' (sat_focus hs hi) (by simp; omega)

theorem sat_write64_at {m : Memory} {a : BitVec 64} {L : List (BitVec 8)} {F : SepProp} {i : Nat}
    (hs : m ⊨ (a ↦ₛ L) ∗ F) (hi : i + 8 ≤ L.length) (w : BitVec 64) :
    m.write64 (a + BitVec.ofNat 64 i) w ⊨ (a ↦ₛ (L.take i ++ unpack64 w ++ L.drop (i + 8))) ∗ F :=
  sat_unfocus (sat64_write' (sat_focus hs hi) (by simp; omega) w) (unpack64_length w) hi

end AeadNoLeaksK7
end

section
set_option autoImplicit false

namespace AeadNoLeaksK7

open Arm64 Arm64.Obj AeadNoLeaksFw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl

section
variable {cpu : V2.Cpu} {ex : String → Option (State → State)} {pl : Placement} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128} {Q : State → Prop}

/-- Finish a step whose effect is `upd r d val`, naming `val`. -/
theorem r_gen {i : Instr} {d : BitVec 5} {val : BitVec 64} {E : Nat}
    (hrun : s0.status = .Running) (hf : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m pc = some i)
    (hex : execInstWithSvc (evalSvc (prog pl ex).svc) i (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d val) sp ps m v)
    (hv : val.toNat = E)
    (h : ∀ w : BitVec 64, w.toNat = E → Run cpu pl ex (mkS s0 (pc + 4#64) (upd r d w) sp ps m v) Q)
    (hg : Gate cpu i := by
      first
        | exact Gate.of_has ‹CpuHas _ cpu› (by first | decide +kernel | (intro b hb; simp [V2.baseReqs] at hb)) (fun rt h => by cases h)
        | exact Gate.of_has (cpuHas_nil cpu) (by first | decide +kernel | (intro b hb; simp [V2.baseReqs] at hb)) (fun rt h => by cases h)) :
    Run cpu pl ex (mkS s0 pc r sp ps m v) Q :=
  Run.mk hrun hf (by rw [hex]; exact h val hv) hg

section
variable (svc : State → State) (s : State)
theorem ex_addSubShift (w : RegWidth) (op : AddSubOp) (rd rn rm : Reg) (sh : ShiftType) (a : Nat) :
    execInstWithSvc svc (.addSubShift w op rd rn rm sh a) s = execAddSubShift w op rd rn rm sh a s := rfl
theorem ex_logicalImm (w : RegWidth) (op : LogicalOp) (rd rn : Reg) (mask : BitVec 64) :
    execInstWithSvc svc (.logicalImm w op rd rn mask) s = execLogicalImm w op rd rn mask s := rfl
theorem ex_bitfield (w : RegWidth) (op : BitfieldOp) (rd rn : Reg) (a b : Nat) :
    execInstWithSvc svc (.bitfield w op rd rn a b) s = execBitfield w op rd rn a b s := rfl
theorem ex_str (sz : MemWidth) (rt : Reg) (a : AddrMode) :
    execInstWithSvc svc (.str sz rt a) s = execStr sz rt a s := rfl
theorem ex_ldp (w : RegWidth) (sg : Bool) (r1 r2 : Reg) (a : AddrMode) :
    execInstWithSvc svc (.ldp w sg r1 r2 a) s = execLdp w sg r1 r2 a s := rfl
theorem ex_stp (w : RegWidth) (r1 r2 : Reg) (a : AddrMode) :
    execInstWithSvc svc (.stp w r1 r2 a) s = execStp w r1 r2 a s := rfl
theorem ex_ret (rn : Reg) : execInstWithSvc svc (.ret rn) s = s.setPC (s.readReg64 rn) := rfl
end

/-! ## Normalising nested `%` (simp set for the value proofs) -/
theorem mm_a (x : Nat) : x % 2 ^ 32 % 2 ^ 64 = x % 2 ^ 32 := Nat.mod_eq_of_lt (by omega)
theorem mm_b (x : Nat) : x % 2 ^ 32 % 2 ^ 33 = x % 2 ^ 32 := Nat.mod_eq_of_lt (by omega)
theorem mm_c (x : Nat) : x % 2 ^ 33 % 2 ^ 32 = x % 2 ^ 32 := Nat.mod_mod_of_dvd _ (by decide)
theorem mm_d (x : Nat) : x % 2 ^ 64 % 2 ^ 32 = x % 2 ^ 32 := Nat.mod_mod_of_dvd _ (by decide)
theorem mm_e (x y : Nat) : x % 2 ^ 32 / y % 2 ^ 64 = x % 2 ^ 32 / y :=
  Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))
theorem mm_f (x y : Nat) : x % 2 ^ 32 / y % 2 ^ 32 = x % 2 ^ 32 / y :=
  Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))
theorem mm_g (x y : Nat) : x % 2 ^ 32 / y % 2 ^ 33 = x % 2 ^ 32 / y :=
  Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))
theorem mm_h (x : Nat) : x % 2 ^ 64 % 2 ^ 64 = x % 2 ^ 64 := Nat.mod_mod _ _
theorem mm_i (x : Nat) : x % 2 ^ 32 % 2 ^ 32 = x % 2 ^ 32 := Nat.mod_mod _ _

theorem and_m26 (x : Nat) : (x % 2 ^ 32 &&& 288230371923853311 % 2 ^ 64) % 2 ^ 32 = x % 2 ^ 26 := by
  rw [Nat.and_mod_two_pow, Nat.mod_mod, show (288230371923853311 : Nat) % 2 ^ 64 % 2 ^ 32 = 2 ^ 26 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod]; omega

/-! ## 32-bit arithmetic and logic (results zero-extended) -/

/-- `add wd, wn, wm, lsl #sh`. -/
theorem r_add32lsl {d n k : BitVec 5} {sh : Nat}
    (hrun : s0.status = .Running)
    (hf : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m pc =
      some (.addSubShift .W32 .ADD (.gpr d) (.gpr n) (.gpr k) .LSL sh))
    (hsh : sh < 32 := by decide)
    (hd : d ≠ 31#5 := by decide) (hn : n ≠ 31#5 := by decide) (hk : k ≠ 31#5 := by decide)
    (h : ∀ w : BitVec 64,
      w.toNat = ((r n).toNat % 2 ^ 32 + (r k).toNat % 2 ^ 32 * 2 ^ sh) % 2 ^ 32 →
      Run cpu pl ex (mkS s0 (pc + 4#64) (upd r d w) sp ps m v) Q) :
    Run cpu pl ex (mkS s0 pc r sp ps m v) Q := by
  refine r_gen (val := ?val) hrun hf ?hex ?hv h
  case hex =>
    rw [ex_addSubShift]
    simp only [execAddSubShift, State.readReg, State.writeReg, State.readReg32, mkS_readGpr, hd, hn,
      hk, if_false, mkS_writeGpr, mkS_advancePC]
    rfl
  case hv =>
    simp only [evalAddSub, shiftVal, shift32, AddWithCarry32, Bool.false_eq_true, if_false,
      BitVec.toNat_setWidth, BitVec.truncate_eq_setWidth, BitVec.toNat_add, BitVec.toNat_shiftLeft,
      BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hsh]
    try simp only [mm_a, mm_b, mm_c, mm_d, mm_e, mm_f, mm_g, mm_h, mm_i, Nat.zero_mod, Nat.zero_add,
      Nat.add_zero, Nat.reduceMod, Nat.pow_zero, Nat.mul_one, Nat.one_mod]
    omega

/-- `neg wd, wn` (`sub wd, wzr, wn`). -/
theorem r_neg32 {d n : BitVec 5}
    (hrun : s0.status = .Running)
    (hf : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m pc =
      some (.addSubShift .W32 .SUB (.gpr d) .xzr (.gpr n) .LSL 0))
    (hd : d ≠ 31#5 := by decide) (hn : n ≠ 31#5 := by decide)
    (h : ∀ w : BitVec 64, w.toNat = (2 ^ 32 - (r n).toNat % 2 ^ 32) % 2 ^ 32 →
      Run cpu pl ex (mkS s0 (pc + 4#64) (upd r d w) sp ps m v) Q) :
    Run cpu pl ex (mkS s0 pc r sp ps m v) Q := by
  refine r_gen (val := ?val) hrun hf ?hex ?hv h
  case hex =>
    rw [ex_addSubShift]
    simp only [execAddSubShift, State.readReg, State.writeReg, State.readReg32, mkS_readGpr, mkS_readXzr,
      hd, hn, if_false, mkS_writeGpr, mkS_advancePC]
    rfl
  case hv =>
    simp only [evalAddSub, shiftVal, shift32, AddWithCarry32, if_true,
      BitVec.toNat_setWidth, BitVec.truncate_eq_setWidth, BitVec.toNat_add, BitVec.toNat_shiftLeft,
      BitVec.toNat_ofNat, BitVec.toNat_not, Nat.shiftLeft_eq]
    have := (r n).isLt
    try simp only [mm_a, mm_b, mm_c, mm_d, mm_e, mm_f, mm_g, mm_h, mm_i, Nat.zero_mod, Nat.zero_add,
      Nat.add_zero, Nat.reduceMod, Nat.pow_zero, Nat.mul_one, Nat.one_mod]
    omega

/-- `and wd, wn, #0x3ffffff`. -/
theorem r_and32m26 {d n : BitVec 5}
    (hrun : s0.status = .Running)
    (hf : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m pc =
      some (.logicalImm .W32 .AND (.gpr d) (.gpr n) 0x03ffffff03ffffff#64))
    (hd : d ≠ 31#5 := by decide) (hn : n ≠ 31#5 := by decide)
    (h : ∀ w : BitVec 64, w.toNat = (r n).toNat % 2 ^ 26 →
      Run cpu pl ex (mkS s0 (pc + 4#64) (upd r d w) sp ps m v) Q) :
    Run cpu pl ex (mkS s0 pc r sp ps m v) Q := by
  refine r_gen (val := ?val) hrun hf ?hex ?hv h
  case hex =>
    rw [ex_logicalImm]
    simp only [execLogicalImm, State.readReg, State.writeReg, State.readReg32, mkS_readGpr,
      hd, hn, if_false, mkS_writeGpr, mkS_advancePC]
    rfl
  case hv =>
    simp only [evalLogical, BitVec.toNat_setWidth, BitVec.truncate_eq_setWidth, BitVec.toNat_and,
      BitVec.toNat_ofNat]
    have := (r n).isLt
    try simp only [mm_a, mm_b, mm_c, mm_d, mm_e, mm_f, mm_g, mm_h, mm_i, Nat.zero_mod, Nat.zero_add,
      Nat.add_zero, Nat.reduceMod, Nat.pow_zero, Nat.mul_one, Nat.one_mod]
    rw [and_m26]

/-! ## 64-bit arithmetic -/

/-- `add xd, xn, xm` (addresses: the result as a `BitVec` sum). -/
theorem r_add64 {d n k : BitVec 5}
    (hrun : s0.status = .Running)
    (hf : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m pc =
      some (.addSubShift .W64 .ADD (.gpr d) (.gpr n) (.gpr k) .LSL 0))
    (hd : d ≠ 31#5 := by decide) (hn : n ≠ 31#5 := by decide) (hk : k ≠ 31#5 := by decide)
    (h : Run cpu pl ex (mkS s0 (pc + 4#64) (upd r d (r n + r k)) sp ps m v) Q) :
    Run cpu pl ex (mkS s0 pc r sp ps m v) Q := by
  refine Run.mk hrun hf (Run.congr ?_ h)
  rw [ex_addSubShift]
  simp only [execAddSubShift, State.readReg, State.writeReg, mkS_readGpr, hd, hn, hk, if_false,
    Bool.false_eq_true, evalAddSub, mkS_writeGpr, mkS_advancePC, shiftVal, shift64]
  congr 2
  apply BitVec.eq_of_toNat_eq
  simp [AddWithCarry64, BitVec.toNat_add]
  omega

/-- `and xd, xn, #0x3f`. -/
theorem r_and64_3f {d n : BitVec 5}
    (hrun : s0.status = .Running)
    (hf : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m pc =
      some (.logicalImm .W64 .AND (.gpr d) (.gpr n) 0x3f#64))
    (hd : d ≠ 31#5 := by decide) (hn : n ≠ 31#5 := by decide)
    (h : ∀ w : BitVec 64, w.toNat = (r n).toNat % 64 →
      Run cpu pl ex (mkS s0 (pc + 4#64) (upd r d w) sp ps m v) Q) :
    Run cpu pl ex (mkS s0 pc r sp ps m v) Q := by
  refine r_gen (val := ?val) hrun hf ?hex ?hv h
  case hex =>
    rw [ex_logicalImm]
    simp only [execLogicalImm, State.readReg, State.writeReg, State.readReg32, mkS_readGpr, mkS_readXzr,
      mkS_readSp, hd, hn, if_false, mkS_writeGpr, mkS_advancePC, mkS_setPState]
    rfl
  case hv =>
    simp only [evalLogical, BitVec.toNat_and, BitVec.toNat_ofNat]
    rw [show (0x3f : Nat) % 2 ^ 64 = 2 ^ 6 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]

/-! ## Control flow -/

theorem r_ret {n : BitVec 5}
    (hrun : s0.status = .Running)
    (hf : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m pc = some (.ret (.gpr n)))
    (hn : n ≠ 31#5 := by decide)
    (h : Run cpu pl ex (mkS s0 (r n) r sp ps m v) Q) :
    Run cpu pl ex (mkS s0 pc r sp ps m v) Q := by
  refine Run.mk hrun hf (Run.congr ?_ h)
  rw [ex_ret]; simp [hn]

end

end AeadNoLeaksK7
end

section
set_option autoImplicit false

namespace AeadNoLeaksK7

open Arm64 Arm64.Obj AeadNoLeaksFw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl

/-! ## Lists -/

theorem splice_twice {L K1 K2 : List (BitVec 8)} {i : Nat} (hi : i + K1.length + K2.length ≤ L.length) :
    (L.take i ++ K1 ++ L.drop (i + K1.length)).take (i + K1.length) ++ K2 ++
      (L.take i ++ K1 ++ L.drop (i + K1.length)).drop (i + K1.length + K2.length) =
    L.take i ++ K1 ++ K2 ++ L.drop (i + K1.length + K2.length) := by
  have hP : (L.take i).length = i := by simp; omega
  generalize L.take i = P at hP ⊢
  subst hP
  simp only [List.append_assoc, List.take_append, List.drop_append, List.length_append, List.drop_drop]
  rw [List.take_of_length_le (by omega), List.drop_of_length_le (l := P) (by omega),
    List.drop_of_length_le (l := K1) (by omega),
    show P.length + K1.length + (P.length + K1.length + K2.length - P.length - K1.length) =
      P.length + K1.length + K2.length by omega]
  simp

theorem addr_add (A : BitVec 64) (i k : Nat) :
    A + BitVec.ofNat 64 i + BitVec.ofNat 64 k = A + BitVec.ofNat 64 (i + k) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

theorem toNat_read32_ext (x : BitVec 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 x))).toNat = x.toNat := by
  have := x.isLt
  simp [BitVec.toNat_setWidth]; omega

section
variable {cpu : V2.Cpu} {ex : String → Option (State → State)} {pl : Placement} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128} {Q : State → Prop}

/-- `str wt, [xb, #off]` inside an owned list. -/
theorem r_str32L {t b : BitVec 5} {off A : BitVec 64} {L : List (BitVec 8)} {F : SepProp} {i : Nat}
    (hrun : s0.status = .Running)
    (hf : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m pc =
      some (.str .W32 (.gpr t) (.Offset (.gpr b) off)))
    (hs : m ⊨ (A ↦ₛ L) ∗ F) (ha : r b + off = A + BitVec.ofNat 64 i) (hi : i + 4 ≤ L.length)
    (hb : b ≠ 31#5 := by decide) (ht : t ≠ 31#5 := by decide)
    (h : ∀ m' : Memory,
      (m' ⊨ (A ↦ₛ (L.take i ++ unpack32 ((r t).setWidth 32) ++ L.drop (i + 4))) ∗ F) →
      Run cpu pl ex (mkS s0 (pc + 4#64) r sp ps m' v) Q) :
    Run cpu pl ex (mkS s0 pc r sp ps m v) Q := by
  obtain ⟨-, -, w1⟩ := sat_read32_at hs hi
  refine Run.mk hrun hf ?_
  rw [ex_str]
  simp only [execStr, checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, Bool.not_true,
    Bool.false_eq_true, if_false, evalAddrMode, mkS_mem, mkS_readGpr, hb, ht, ha, w1,
    MemWidth.bytes, Memory.writeSized, mkS_setMem, mkS_advancePC, BitVec.truncate_eq_setWidth]
  exact h _ (sat_write32_at hs hi _)

/-- `stp wt1, wt2, [xb, #off]` inside an owned list. -/
theorem r_stp32L {t1 t2 b : BitVec 5} {off A : BitVec 64} {L : List (BitVec 8)} {F : SepProp}
    {i : Nat}
    (hrun : s0.status = .Running)
    (hf : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m pc =
      some (.stp .W32 (.gpr t1) (.gpr t2) (.Offset (.gpr b) off)))
    (hs : m ⊨ (A ↦ₛ L) ∗ F) (ha : r b + off = A + BitVec.ofNat 64 i) (hi : i + 8 ≤ L.length)
    (hb : b ≠ 31#5 := by decide) (h1 : t1 ≠ 31#5 := by decide) (h2 : t2 ≠ 31#5 := by decide)
    (h : ∀ m' : Memory,
      (m' ⊨ (A ↦ₛ (L.take i ++ unpack32 ((r t1).setWidth 32) ++ unpack32 ((r t2).setWidth 32) ++
        L.drop (i + 8))) ∗ F) →
      Run cpu pl ex (mkS s0 (pc + 4#64) r sp ps m' v) Q) :
    Run cpu pl ex (mkS s0 pc r sp ps m v) Q := by
  obtain ⟨-, -, w1⟩ := sat_read32_at hs (i := i) (by omega)
  obtain ⟨-, -, w2⟩ := sat_read32_at hs (i := i + 4) (by omega)
  rw [← addr_add] at w2
  refine Run.mk hrun hf ?_
  rw [ex_stp]
  simp only [execStp, checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, Bool.not_true,
    Bool.false_eq_true, if_false, evalAddrMode, mkS_mem, mkS_readGpr, hb, h1, h2, ha, w1, w2,
    Bool.and_self, MemWidth.bytes, Memory.writeSized, mkS_setMem, mkS_advancePC,
    BitVec.truncate_eq_setWidth, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl]
  refine h _ ?_
  have s1 := sat_write32_at hs (i := i) (by omega) ((r t1).setWidth 32)
  have s2 := sat_write32_at s1 (i := i + 4) (by simp; omega) ((r t2).setWidth 32)
  rw [← addr_add] at s2
  have e := splice_twice (L := L) (i := i) (K1 := unpack32 ((r t1).setWidth 32))
    (K2 := unpack32 ((r t2).setWidth 32)) (by simp; omega)
  simp only [unpack32_length] at e
  rw [e] at s2
  exact s2

end


end AeadNoLeaksK7
end

section
set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK7

open Arm64 Arm64.Obj AeadNoLeaksFw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl

theorem sl_poly : Slice 10144 [0x29402428#32, 0x2941302b#32, 0x4b0003ea#32, 0x1388692d#32, 0x9240154a#32, 0x12006508#32, 0x13895169#32, 0x138b398b#32, 0x8b0a000a#32, 0x120065ad#32, 0xf900255f#32, 0x121865ad#32, 0x12006529#32, 0xf802c15f#32, 0x29003548#32, 0x12006568#32, 0x53086d8b#32, 0x0b0d09ac#32, 0x12126529#32, 0x120c6508#32, 0x29012149#32, 0x0b090929#32, 0x0b080908#32, 0x2902314b#32, 0x0b0b096b#32, 0x29032149#32, 0xb900214b#32, 0xf802415f#32, 0xb900355f#32, 0x3dc00420#32, 0x3d801540#32, 0xd65f03c0#32, 0xb4000782#32, 0xa9bd7bfd#32, 0x4b0003e8#32, 0xa90157f6#32, 0x910003fd#32, 0x92401508#32, 0xa9024ff4#32, 0xaa0203f3#32, 0x8b080015#32, 0xaa0103f4#32, 0xf94026aa#32, 0xb400038a#32, 0x52800209#32, 0xcb0a0128#32, 0xeb13011f#32, 0x9a933108#32, 0xf100415f#32, 0x54000160#32, 0x9100e2a9#32, 0xaa1403ea#32, 0xaa0803eb#32, 0xf94026ac#32, 0x3840154d#32, 0xf100056b#32, 0x382c692d#32, 0x91000529#32, 0x54ffff61#32, 0xf94026a9#32, 0x8b080129#32, 0xcb080273#32, 0x8b080294#32, 0xf100413f#32, 0xf90026a9#32, 0x540000c1#32, 0x9100e2a1#32, 0xaa1503e0#32, 0x52800202#32, 0x94000000#32, 0xf90026bf#32, 0xf100427f#32, 0x54000103#32, 0x927cee76#32, 0xaa1503e0#32, 0xaa1403e1#32, 0xaa1603e2#32, 0x94000000#32, 0x8b160294#32, 0x92400e73#32, 0xb4000133#32, 0xaa1f03e8#32, 0x9100e2a9#32, 0x38686a8a#32, 0x3828692a#32, 0x91000508#32, 0xeb08027f#32, 0x54ffff81#32, 0xf90026b3#32, 0xa9424ff4#32, 0xa94157f6#32, 0xa8c37bfd#32, 0xd65f03c0#32, 0xd100c3ff#32, 0xa9024ff4#32, 0xaa0103f3#32, 0xf100405f#32, 0xaa0003f4#32, 0xa9017bfd#32, 0x910043fd#32, 0x54000963#32, 0x2944a688#32, 0x2945ae8a#32, 0xb940368c#32, 0x29403a6d#32, 0x2941426f#32, 0x91004273#32, 0xd1004042#32, 0xaa0e81b1#32, 0x120065ad#32, 0xaa0f81ce#32, 0xaa1081ef#32, 0x0b0d0108#32, 0xd35ace31#32, 0x0b50218c#32, 0xd354b5cd#32, 0xd34e9dee#32, 0x0b090229#32, 0x0b0a01aa#32, 0x52a0200d#32, 0x0b0e016b#32, 0x0b0d018c#32, 0x2904a688#32, 0x2905ae8a#32, 0xb900368c#32, 0x29403a8f#32, 0x2943c280#32, 0x29428683#32, 0x9ba87ded#32, 0xf1003c5f#32, 0x9ba97df1#32, 0x9ba9360d#32, 0x9baa4611#32, 0x9baa340d#32, 0x9bab4411#32, 0x9bab342d#32, 0x9bac4431#32, 0xb9400a81#32, 0x9baa7df2#32, 0x9bac346d#32, 0x9ba845d1#32, 0x9bab4a12#32, 0x9bac4812#32, 0x8b4d6a31#32, 0x9ba949d2#32, 0x120065ad#32, 0x9bab7de3#32, 0x9ba84832#32, 0xd35afe25#32, 0x9bac7def#32, 0x29419280#32, 0x9bac0e0c#32, 0x8b254250#32, 0x9baa31cc#32, 0x9ba9302c#32, 0xd35afe12#32, 0x9ba8300c#32, 0x9bab3dcb#32, 0x9baa2c2a#32, 0x8b32418b#32, 0x9ba92809#32, 0x1200660a#32, 0x9ba82488#32, 0xd35afd69#32, 0x1200656b#32, 0x2905ae8a#32, 0x8b294108#32, 0xd35afd09#32, 0x1200650c#32, 0xb900368c#32, 0x0b090928#32, 0x12006629#32, 0x0b0d0108#32, 0x2904a688#32, 0x54fff748#32, 0xb4000522#32, 0xaa1f03e8#32, 0x910003e9#32, 0x38686a6a#32, 0x3828692a#32, 0x91000508#32, 0xeb08005f#32, 0x54ffff81#32, 0xd100050a#32, 0x910003e9#32, 0xf100355f#32, 0x5280002a#32, 0x3822692a#32, 0x54000128#32, 0x528001ca#32, 0x8b080128#32, 0x2a1f03e1#32, 0xeb02014a#32, 0x91000500#32, 0x9a8a33e9#32, 0x91000522#32, 0x94000000#32, 0x294027e8#32, 0x29412fea#32, 0x2944ba8d#32, 0xaa09810c#32, 0xb9402e92#32, 0x12006508#32, 0xaa0a8129#32, 0xaa0b814a#32, 0xaa1f03e2#32, 0x29463e80#32, 0xd35acd90#32, 0xd354b531#32, 0xd34e9d41#32, 0x0b0801a8#32, 0x0b4b21ec#32, 0x0b0e0209#32, 0x0b12022a#32, 0x0b01000b#32, 0x17ffffa6#32, 0xa9424ff4#32, 0xa9417bfd#32, 0x9100c3ff#32, 0xd65f03c0#32, 0xa9be7bfd#32, 0x4b0003e8#32, 0xa9014ff4#32, 0xaa0103f3#32, 0x92401508#32, 0x910003fd#32, 0x8b080014#32, 0xf9402682#32, 0xb4000082#32, 0x9100e281#32, 0xaa1403e0#32, 0x94000000#32, 0x2944a688#32, 0x2945ae8a#32, 0xb940368c#32, 0x0b486929#32, 0x12006508#32, 0x0b49694a#32, 0x12006529#32, 0x0b4a696b#32, 0x1200654a#32, 0x0b4b698c#32, 0x1200656b#32, 0x531a7d8d#32, 0x32061591#32, 0x0b0d09ad#32, 0x0b0801a8#32, 0x1200650d#32, 0x0b486928#32, 0x110015a9#32, 0x0b49690e#32, 0x0b4e694f#32, 0x0b4f6970#32, 0x0b506a31#32, 0x531f7e20#32, 0x131f7e32#32, 0x51000400#32, 0x0a080248#32, 0x0a0a024a#32, 0x12006401#32, 0x0a0d024d#32, 0x0a0b024b#32, 0x0a0e002e#32, 0x0a0f002f#32, 0x0a090029#32, 0x0a100030#32, 0x2a0f014a#32, 0x2a0e0108#32, 0x0a12018c#32, 0x2a0901a9#32, 0x530c7d4d#32, 0x294a0692#32, 0x2a10016b#32, 0x53067d10#32, 0x0a110011#32, 0x294b3e8e#32, 0x2a086920#32, 0x2a0b39ad#32, 0x2a0a5210#32, 0x2904a289#32, 0x1200658c#32, 0x2b120008#32, 0x8b0e01a9#32, 0x53127d6d#32, 0x9a01020e#32, 0x2905ae8a#32, 0x2a0c022a#32, 0x8b4e8129#32, 0xb900368a#32, 0x2a0a21aa#32, 0x29003a68#32, 0xd360fd28#32, 0x0b0f014a#32, 0x0b080148#32, 0x29012269#32, 0xa9414ff4#32, 0xa8c27bfd#32, 0xd65f03c0#32] := by
  unfold Slice; decide +kernel

theorem seg0 : (bsslAeadText.relocs.all fun r => decide (r.off < 10144 ∨ 10144 + 276 ≤ r.off)) = true := by
  decide +kernel

section
variable {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
include hP

theorem c_10144 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10144) =
    some (Arm64.Instr.ldp (Arm64.RegWidth.W32) false (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x09#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x01#5) 0x0000000000000000#64)) :=
  fun hCL => fetch_slice hP hCL sl_poly 0 10144 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg0 (by decide) (by decide)) (by rfl)

theorem c_10148 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10148) =
    some (Arm64.Instr.ldp (Arm64.RegWidth.W32) false (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x0c#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x01#5) 0x0000000000000008#64)) :=
  fun hCL => fetch_slice hP hCL sl_poly 1 10148 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg0 (by decide) (by decide)) (by rfl)

theorem c_10152 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10152) =
    some (Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x00#5) (Arm64.ShiftType.LSL) 0) :=
  fun hCL => fetch_slice hP hCL sl_poly 2 10152 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg0 (by decide) (by decide)) (by rfl)

theorem c_10156 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10156) =
    some (Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x08#5) 26) :=
  fun hCL => fetch_slice hP hCL sl_poly 3 10156 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg0 (by decide) (by decide)) (by rfl)

theorem c_10160 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10160) =
    some (Arm64.Instr.logicalImm (Arm64.RegWidth.W64) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0a#5) 0x000000000000003f#64) :=
  fun hCL => fetch_slice hP hCL sl_poly 4 10160 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg0 (by decide) (by decide)) (by rfl)

theorem c_10164 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10164) =
    some (Arm64.Instr.logicalImm (Arm64.RegWidth.W32) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x08#5) 0x03ffffff03ffffff#64) :=
  fun hCL => fetch_slice hP hCL sl_poly 5 10164 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg0 (by decide) (by decide)) (by rfl)

theorem c_10168 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10168) =
    some (Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x09#5) 20) :=
  fun hCL => fetch_slice hP hCL sl_poly 6 10168 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg0 (by decide) (by decide)) (by rfl)

theorem c_10172 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10172) =
    some (Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0b#5) 14) :=
  fun hCL => fetch_slice hP hCL sl_poly 7 10172 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg0 (by decide) (by decide)) (by rfl)

theorem c_10176 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10176) =
    some (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.ShiftType.LSL) 0) :=
  fun hCL => fetch_slice hP hCL sl_poly 8 10176 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg0 (by decide) (by decide)) (by rfl)

theorem c_10180 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10180) =
    some (Arm64.Instr.logicalImm (Arm64.RegWidth.W32) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x0d#5) 0x03ffffff03ffffff#64) :=
  fun hCL => fetch_slice hP hCL sl_poly 9 10180 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg0 (by decide) (by decide)) (by rfl)

theorem c_10184 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10184) =
    some (Arm64.Instr.str (Arm64.MemWidth.X64) (Arm64.Reg.xzr) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x0a#5) 0x0000000000000048#64)) :=
  fun hCL => fetch_slice hP hCL sl_poly 10 10184 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg0 (by decide) (by decide)) (by rfl)

theorem c_10188 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10188) =
    some (Arm64.Instr.logicalImm (Arm64.RegWidth.W32) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x0d#5) 0xffffff03ffffff03#64) :=
  fun hCL => fetch_slice hP hCL sl_poly 11 10188 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg0 (by decide) (by decide)) (by rfl)

theorem c_10192 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10192) =
    some (Arm64.Instr.logicalImm (Arm64.RegWidth.W32) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x09#5) 0x03ffffff03ffffff#64) :=
  fun hCL => fetch_slice hP hCL sl_poly 12 10192 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg0 (by decide) (by decide)) (by rfl)

theorem c_10196 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10196) =
    some (Arm64.Instr.str (Arm64.MemWidth.X64) (Arm64.Reg.xzr) (Arm64.AddrMode.UnscaledOffset (Arm64.Reg.gpr 0x0a#5) 0x000000000000002c#64)) :=
  fun hCL => fetch_slice hP hCL sl_poly 13 10196 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg0 (by decide) (by decide)) (by rfl)

theorem c_10200 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10200) =
    some (Arm64.Instr.stp (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x0a#5) 0x0000000000000000#64)) :=
  fun hCL => fetch_slice hP hCL sl_poly 14 10200 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg0 (by decide) (by decide)) (by rfl)

theorem c_10204 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10204) =
    some (Arm64.Instr.logicalImm (Arm64.RegWidth.W32) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x0b#5) 0x03ffffff03ffffff#64) :=
  fun hCL => fetch_slice hP hCL sl_poly 15 10204 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg0 (by decide) (by decide)) (by rfl)

theorem c_10208 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10208) =
    some (Arm64.Instr.bitfield (Arm64.RegWidth.W32) (Arm64.BitfieldOp.UBFM) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x0c#5) 8 27) :=
  fun hCL => fetch_slice hP hCL sl_poly 16 10208 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg0 (by decide) (by decide)) (by rfl)

theorem c_10212 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10212) =
    some (Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.ShiftType.LSL) 2) :=
  fun hCL => fetch_slice hP hCL sl_poly 17 10212 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg0 (by decide) (by decide)) (by rfl)

theorem c_10216 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10216) =
    some (Arm64.Instr.logicalImm (Arm64.RegWidth.W32) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x09#5) 0xffffc0ffffffc0ff#64) :=
  fun hCL => fetch_slice hP hCL sl_poly 18 10216 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg0 (by decide) (by decide)) (by rfl)

theorem c_10220 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10220) =
    some (Arm64.Instr.logicalImm (Arm64.RegWidth.W32) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x08#5) 0xfff03ffffff03fff#64) :=
  fun hCL => fetch_slice hP hCL sl_poly 19 10220 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg0 (by decide) (by decide)) (by rfl)

theorem c_10224 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10224) =
    some (Arm64.Instr.stp (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x08#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x0a#5) 0x0000000000000008#64)) :=
  fun hCL => fetch_slice hP hCL sl_poly 20 10224 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg0 (by decide) (by decide)) (by rfl)

theorem c_10228 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10228) =
    some (Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x09#5) (Arm64.ShiftType.LSL) 2) :=
  fun hCL => fetch_slice hP hCL sl_poly 21 10228 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg0 (by decide) (by decide)) (by rfl)

theorem c_10232 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10232) =
    some (Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x08#5) (Arm64.ShiftType.LSL) 2) :=
  fun hCL => fetch_slice hP hCL sl_poly 22 10232 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg0 (by decide) (by decide)) (by rfl)

theorem c_10236 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10236) =
    some (Arm64.Instr.stp (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x0c#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x0a#5) 0x0000000000000010#64)) :=
  fun hCL => fetch_slice hP hCL sl_poly 23 10236 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg0 (by decide) (by decide)) (by rfl)

theorem c_10240 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10240) =
    some (Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.ShiftType.LSL) 2) :=
  fun hCL => fetch_slice hP hCL sl_poly 24 10240 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg0 (by decide) (by decide)) (by rfl)

theorem c_10244 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10244) =
    some (Arm64.Instr.stp (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x08#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x0a#5) 0x0000000000000018#64)) :=
  fun hCL => fetch_slice hP hCL sl_poly 25 10244 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg0 (by decide) (by decide)) (by rfl)

theorem c_10248 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10248) =
    some (Arm64.Instr.str (Arm64.MemWidth.W32) (Arm64.Reg.gpr 0x0b#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x0a#5) 0x0000000000000020#64)) :=
  fun hCL => fetch_slice hP hCL sl_poly 26 10248 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg0 (by decide) (by decide)) (by rfl)

theorem c_10252 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10252) =
    some (Arm64.Instr.str (Arm64.MemWidth.X64) (Arm64.Reg.xzr) (Arm64.AddrMode.UnscaledOffset (Arm64.Reg.gpr 0x0a#5) 0x0000000000000024#64)) :=
  fun hCL => fetch_slice hP hCL sl_poly 27 10252 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg0 (by decide) (by decide)) (by rfl)

theorem c_10256 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10256) =
    some (Arm64.Instr.str (Arm64.MemWidth.W32) (Arm64.Reg.xzr) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x0a#5) 0x0000000000000034#64)) :=
  fun hCL => fetch_slice hP hCL sl_poly 28 10256 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg0 (by decide) (by decide)) (by rfl)

theorem c_10260 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10260) =
    some (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x00#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x01#5) 0x0000000000000010#64)) :=
  fun hCL => fetch_slice hP hCL sl_poly 29 10260 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg0 (by decide) (by decide)) (by rfl)

theorem c_10264 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10264) =
    some (Arm64.Instr.strSimd (Arm64.SimdMemSize.Q128) 0x00#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x0a#5) 0x0000000000000050#64)) :=
  fun hCL => fetch_slice hP hCL sl_poly 30 10264 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg0 (by decide) (by decide)) (by rfl)

theorem c_10268 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10268) =
    some (Arm64.Instr.ret (Arm64.Reg.gpr 0x1e#5)) :=
  fun hCL => fetch_slice hP hCL sl_poly 31 10268 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg0 (by decide) (by decide)) (by rfl)

end

end AeadNoLeaksK7
end

section
set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK7

open Arm64 Arm64.Obj AeadNoLeaksFw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl

/-- The representation predicate: with `S` the bytes of `st` from the first 64-byte-aligned
address `a + ((64 - a mod 64) mod 64)`, `R` the clamped `r` of the key and `k` the length of the
whole 16-byte blocks of `m`: `st` has 512 bytes and `key` 32; the first 56 bytes of `S` satisfy
`StateOk`; the `r` limbs have the value `R`; `buf_used` is `|m| mod 16` and `buf` begins with the
last `|m| mod 16` bytes of `m`; the key field holds the last 16 key bytes; and the accumulator
limbs are congruent modulo `2^130 - 5` to RFC 8439's loop run on the whole blocks of `m`. -/
def Rep : PolyRep := fun a st key m =>
  let S := st.drop ((64 - a.toNat % 64) % 64)
  let R := Poly1305Boringssl.clamp (Poly1305Boringssl.leBytesToNum (key.take 16))
  let k := m.length / 16 * 16
  st.length = 512 ∧ key.length = 32 ∧
    StateOk (S.take 56) ∧
    limbVal (rLimb S) = R ∧
    Poly1305Boringssl.leBytesToNum ((S.drop 72).take 8) = m.length % 16 ∧
    (S.drop 56).take (m.length % 16) = m.drop k ∧
    (S.drop 80).take 16 = key.drop 16 ∧
    limbVal (hLimb S) % Poly1305Boringssl.p1305 =
      Poly1305Boringssl.accumulate R 0 (m.take k) % Poly1305Boringssl.p1305

/-- A final state with the entry trace satisfies the postcondition that keeps the trace. -/
theorem keeps_post {α : Type} {spec : Spec α} {x : α} {s0 sf : State} {m : Memory} {F : SepProp}
    (ht : sf.trace = s0.trace) (h : m ⊨ spec.post x s0 sf ∗ F) :
    m ⊨ spec.keepsTrace.post x s0 sf ∗ F := by
  show m ⊨ (⌜sf.trace = s0.trace⌝ ∗ spec.post x s0 sf) ∗ F
  rw [sepConj_assoc, sat_pure_sep]
  exact ⟨ht, h⟩

/-- The entry rule: a judgment `internalOkAll` from a `Run` of the entry state to a normal return. -/
theorem internalOkAll_of_run {α : Type} {name : String} {spec : V2.Cpu → LibEnv → Spec α} (off : Nat)
    (hsym : lookup name bsslAeadText.symbols = some off)
    (hmem : name ∈ bsslAeadText.symbols.map Prod.fst)
    (h : ∀ (cpu : V2.Cpu) (env : LibEnv) (ex : String → Option (State → State)) (x : α) (R : SepProp)
      (s0 : State), EntryOk cpu env ex (env.pl.base + BitVec.ofNat 64 off) (spec cpu env) x R s0 →
        Run cpu env.pl ex s0 (Done env.pl (spec cpu env) x R s0)) :
    internalOkAll name spec :=
  internalOkAll_of off hsym hmem (codeOkAll_of fun cpu env ex x R s0 he => h cpu env ex x R s0 he he.2.2.2.2.2)

end AeadNoLeaksK7
end

section
set_option autoImplicit false

namespace AeadNoLeaksK7.Port

open Poly1305Boringssl

end AeadNoLeaksK7.Port

namespace AeadNoLeaksK7.Port

/-- The low halves of `v8`..`v15` of `v'` are those of `v` (what a call keeps, `done_of_mkS` needs). -/
def VKept (v' v : BitVec 5 → BitVec 128) : Prop :=
  ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 → (v' k).truncate 64 = (v k).truncate 64

end AeadNoLeaksK7.Port
end

section
set_option autoImplicit false

namespace AeadNoLeaksK7.Init

open Arm64 Arm64.Obj AeadNoLeaksFw ChachaPolyBoringssl AeadNoLeaksK7.Port
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl

/-- The CPU capabilities of the two q-register instructions, from `CpuOk`. -/
theorem cpuHas_of_ok {cpu : V2.Cpu} (h : CpuOk cpu) : CpuHas [V2.Hwcap.FP, V2.Hwcap.ASIMD] cpu := by
  intro b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact h.1
  · exact h.2

/-- A 32-bit word inside readable bytes. -/
theorem readable_read32 {m : Memory} {A : BitVec 64} {L : List (BitVec 8)} (h : Readable m A L)
    (i : Nat) (hi : i + 4 ≤ L.length) :
    (m.read32 (A + BitVec.ofNat 64 i)).toNat = u32At L i ∧
      m.canRead (A + BitVec.ofNat 64 i) 4 = true := by
  refine ⟨?_, canRead_slice h i 4 hi⟩
  have e : (L.drop i).take 4 = [L[i], L[i+1], L[i+2], L[i+3]] := by
    apply List.ext_getElem (by simp; omega)
    intro j h1 h2
    simp only [List.length_cons, List.length_nil] at h2
    interval_cases j <;> simp
  unfold u32At
  rw [e]
  have h0 := read8_of h i (by omega)
  have h1 := read8_of h (i + 1) (by omega)
  have h2 := read8_of h (i + 2) (by omega)
  have h3 := read8_of h (i + 3) (by omega)
  simp only [Memory.read32]
  rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
    show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, show (3#64 : BitVec 64) = BitVec.ofNat 64 3 from rfl,
    add_add_ofNat, add_add_ofNat, add_add_ofNat, add_add_ofNat]
  simp only [Nat.add_zero, h0, h1, h2, h3]
  simp only [BitVec.toNat_append, Poly1305Boringssl.leBytesToNum, List.foldr_cons, List.foldr_nil]
  have := (L[i]).isLt; have := (L[i+1]).isLt; have := (L[i+2]).isLt; have := (L[i+3]).isLt
  rw [or8 _ _ (L[i+2]).isLt, or8 _ _ (L[i+1]).isLt, or8 _ _ (L[i]).isLt]
  omega

section
variable {cpu : V2.Cpu} {ex : String → Option (State → State)} {pl : Placement} {s0 : State}
  {pc : BitVec 64} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory}
  {v : BitVec 5 → BitVec 128} {Q : State → Prop}

/-- `extr wd, wn, wk, #lsb`. -/
theorem r_extr32 {d n k : BitVec 5} {lsb : Nat}
    (hrun : s0.status = .Running)
    (hf : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m pc =
      some (.extr .W32 (.gpr d) (.gpr n) (.gpr k) lsb))
    (hl : 0 < lsb ∧ lsb < 32 := by decide)
    (hd : d ≠ 31#5 := by decide) (hn : n ≠ 31#5 := by decide) (hk : k ≠ 31#5 := by decide)
    (h : ∀ w : BitVec 64, w.toNat = ((r k).toNat % 2 ^ 32 / 2 ^ lsb +
        (r n).toNat % 2 ^ 32 * 2 ^ (32 - lsb)) % 2 ^ 32 →
      Run cpu pl ex (mkS s0 (pc + 4#64) (upd r d w) sp ps m v) Q) :
    Run cpu pl ex (mkS s0 pc r sp ps m v) Q := by
  refine r_gen (val := ?val) hrun hf ?hex ?hv h
  case hex =>
    simp only [execInstWithSvc, State.readReg32, mkS_readGpr, hd, hn, hk, if_false,
      State.writeReg, mkS_writeGpr, mkS_advancePC]
    rfl
  case hv =>
    have e : lsb % 32 = lsb := Nat.mod_eq_of_lt hl.2
    simp only [e, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_append,
      BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
    have hlo := Nat.mod_lt (r k).toNat (show 0 < 2 ^ 32 by decide)
    have hhi := Nat.mod_lt (r n).toNat (show 0 < 2 ^ 32 by decide)
    generalize (r k).toNat % 2 ^ 32 = lo at *
    generalize (r n).toNat % 2 ^ 32 = hi at *
    have hor : hi * 2 ^ 32 ||| lo = hi * 2 ^ 32 + lo := by
      rw [← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt hlo, Nat.shiftLeft_eq]
    rw [hor]
    have hp : 2 ^ 32 = 2 ^ lsb * 2 ^ (32 - lsb) := by rw [← Nat.pow_add]; congr 1; omega
    have h1 : (hi * 2 ^ 32 + lo) / 2 ^ lsb = hi * 2 ^ (32 - lsb) + lo / 2 ^ lsb := by
      rw [hp, ← Nat.mul_assoc, Nat.mul_comm hi, Nat.mul_assoc, Nat.add_comm,
        Nat.add_mul_div_left _ _ (by positivity)]
      omega
    rw [h1]
    omega

/-- `and wd, wn, #mask` (any mask). -/
theorem r_andImm32 {d n : BitVec 5} {mask : BitVec 64}
    (hrun : s0.status = .Running)
    (hf : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m pc =
      some (.logicalImm .W32 .AND (.gpr d) (.gpr n) mask))
    (hd : d ≠ 31#5 := by decide) (hn : n ≠ 31#5 := by decide)
    (h : ∀ w : BitVec 64, w.toNat = ((r n).toNat % 2 ^ 32 &&& mask.toNat % 2 ^ 32) →
      Run cpu pl ex (mkS s0 (pc + 4#64) (upd r d w) sp ps m v) Q) :
    Run cpu pl ex (mkS s0 pc r sp ps m v) Q := by
  refine r_gen (val := ?val) hrun hf ?hex ?hv h
  case hex =>
    rw [ex_logicalImm]
    simp only [execLogicalImm, State.readReg, State.writeReg, State.readReg32, mkS_readGpr,
      hd, hn, if_false, mkS_writeGpr, mkS_advancePC]
    rfl
  case hv =>
    simp only [evalLogical, BitVec.toNat_setWidth, BitVec.truncate_eq_setWidth, BitVec.toNat_and,
      BitVec.toNat_ofNat]
    apply Nat.eq_of_testBit_eq; intro j
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_and]
    by_cases hj : j < 32
    · have : j < 64 := by omega
      simp [hj, this]
    · simp [hj]

/-- `ubfx wd, wn, #8, #20`. -/
theorem r_ubfx32 {d n : BitVec 5}
    (hrun : s0.status = .Running)
    (hf : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m pc =
      some (.bitfield .W32 .UBFM (.gpr d) (.gpr n) 8 27))
    (hd : d ≠ 31#5 := by decide) (hn : n ≠ 31#5 := by decide)
    (h : ∀ w : BitVec 64, w.toNat = (r n).toNat % 2 ^ 32 / 2 ^ 8 % 2 ^ 20 →
      Run cpu pl ex (mkS s0 (pc + 4#64) (upd r d w) sp ps m v) Q) :
    Run cpu pl ex (mkS s0 pc r sp ps m v) Q := by
  refine r_gen (val := ?val) hrun hf ?hex ?hv h
  case hex =>
    rw [ex_bitfield]
    simp only [execBitfield, State.readReg, State.writeReg, State.readReg32, mkS_readGpr,
      hd, hn, if_false, mkS_writeGpr, mkS_advancePC]
    rfl
  case hv =>
    have c1 : ((BitfieldOp.UBFM == BitfieldOp.UBFM && 27 % 32 + 1 == 32) = true) = False := by decide
    have c2 : ((BitfieldOp.UBFM == BitfieldOp.SBFM && 27 % 32 + 1 == 32) = true) = False := by decide
    have c3 : ((BitfieldOp.UBFM == BitfieldOp.UBFM && decide (8 % 32 > 27 % 32) &&
      27 % 32 + 1 == 8 % 32) = true) = False := by decide
    simp only [evalBitfield, c1, c2, c3, if_false, show 27 % 32 ≥ 8 % 32 from by decide, if_true]
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_and,
      BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.reduceMod,
      Nat.reduceSub, Nat.reduceAdd]
    rw [show (Nat.shiftLeft 1 20 - 1) % 2 ^ 64 = 2 ^ 20 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    have := (r n).isLt
    omega

/-- `ldp wt1, wt2, [xb, #off]` from readable bytes `L` at `A`. -/
theorem r_ldp32R {t1 t2 b : BitVec 5} {off A : BitVec 64} {L : List (BitVec 8)} {i : Nat}
    (hrun : s0.status = .Running)
    (hf : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m pc =
      some (.ldp .W32 false (.gpr t1) (.gpr t2) (.Offset (.gpr b) off)))
    (hs : Readable m A L) (ha : r b + off = A + BitVec.ofNat 64 i) (hi : i + 8 ≤ L.length)
    (hb : b ≠ 31#5 := by decide) (h1 : t1 ≠ 31#5 := by decide) (h2 : t2 ≠ 31#5 := by decide)
    (h : ∀ w1 w2 : BitVec 64, w1.toNat = u32At L i → w2.toNat = u32At L (i + 4) →
      Run cpu pl ex (mkS s0 (pc + 4#64) (upd (upd r t1 w1) t2 w2) sp ps m v) Q) :
    Run cpu pl ex (mkS s0 pc r sp ps m v) Q := by
  obtain ⟨e1, r1⟩ := readable_read32 hs i (by omega)
  obtain ⟨e2, r2⟩ := readable_read32 hs (i + 4) (by omega)
  rw [← addr_add] at e2 r2
  refine Run.mk hrun hf ?_
  rw [ex_ldp]
  simp only [execLdp, checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, Bool.not_true,
    Bool.false_eq_true, if_false, evalAddrMode, mkS_mem, mkS_readGpr, hb, ha, r1, r2, Bool.and_self,
    MemWidth.bytes, Memory.readSized, State.writeReg, mkS_writeGpr, h1, h2, mkS_advancePC,
    show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl]
  exact h _ _ (by rw [toNat_read32_ext, e1]) (by rw [toNat_read32_ext, e2])

/-- `stur xzr, [xb, #off]` into owned bytes `L` at `A`. -/
theorem r_stur64zr {b : BitVec 5} {off A : BitVec 64} {L : List (BitVec 8)} {F : SepProp} {i : Nat}
    (hrun : s0.status = .Running)
    (hf : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m pc =
      some (.str .X64 .xzr (.UnscaledOffset (.gpr b) off)))
    (hs : m ⊨ (A ↦ₛ L) ∗ F) (ha : r b + off = A + BitVec.ofNat 64 i) (hi : i + 8 ≤ L.length)
    (hb : b ≠ 31#5 := by decide)
    (h : ∀ m' : Memory,
      (m' ⊨ (A ↦ₛ (L.take i ++ unpack64 0#64 ++ L.drop (i + 8))) ∗ F) →
      Run cpu pl ex (mkS s0 (pc + 4#64) r sp ps m' v) Q) :
    Run cpu pl ex (mkS s0 pc r sp ps m v) Q := by
  obtain ⟨-, -, w1⟩ := sat_read64_at hs hi
  refine Run.mk hrun hf ?_
  rw [ex_str]
  simp only [execStr, checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, Bool.not_true,
    Bool.false_eq_true, if_false, evalAddrMode, mkS_mem, mkS_readGpr, mkS_readXzr, hb, ha, w1,
    MemWidth.bytes, Memory.writeSized, mkS_setMem, mkS_advancePC]
  exact h _ (sat_write64_at hs hi _)

/-- `str wzr, [xb, #off]` into owned bytes `L` at `A`. -/
theorem r_str32zr {b : BitVec 5} {off A : BitVec 64} {L : List (BitVec 8)} {F : SepProp} {i : Nat}
    (hrun : s0.status = .Running)
    (hf : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m pc =
      some (.str .W32 .xzr (.Offset (.gpr b) off)))
    (hs : m ⊨ (A ↦ₛ L) ∗ F) (ha : r b + off = A + BitVec.ofNat 64 i) (hi : i + 4 ≤ L.length)
    (hb : b ≠ 31#5 := by decide)
    (h : ∀ m' : Memory,
      (m' ⊨ (A ↦ₛ (L.take i ++ unpack32 0#32 ++ L.drop (i + 4))) ∗ F) →
      Run cpu pl ex (mkS s0 (pc + 4#64) r sp ps m' v) Q) :
    Run cpu pl ex (mkS s0 pc r sp ps m v) Q := by
  obtain ⟨-, -, w1⟩ := sat_read32_at hs hi
  refine Run.mk hrun hf ?_
  rw [ex_str]
  simp only [execStr, checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, Bool.not_true,
    Bool.false_eq_true, if_false, evalAddrMode, mkS_mem, mkS_readGpr, mkS_readXzr, hb, ha, w1,
    MemWidth.bytes, Memory.writeSized, mkS_setMem, mkS_advancePC]
  have := sat_write32_at hs hi 0#32
  exact h _ (by simpa using this)

/-- `ldr qt, [xb, #off]` from readable bytes `L` at `A` (needs FP/ASIMD). -/
theorem r_ldrq {t b : BitVec 5} {off A : BitVec 64} {L : List (BitVec 8)} {i : Nat}
    (hc : CpuHas [V2.Hwcap.FP, V2.Hwcap.ASIMD] cpu)
    (hrun : s0.status = .Running)
    (hf : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m pc =
      some (.ldrSimd .Q128 t (.Offset (.gpr b) off)))
    (hs : Readable m A L) (ha : r b + off = A + BitVec.ofNat 64 i) (hi : i + 16 ≤ L.length)
    (hb : b ≠ 31#5 := by decide)
    (h : ∀ w : BitVec 128, (∀ j (hj : j < 16), w.extractLsb' (8 * j) 8 = L[i + j]'(by omega)) →
      Run cpu pl ex (mkS s0 (pc + 4#64) r sp ps m (upd v t w)) Q) :
    Run cpu pl ex (mkS s0 pc r sp ps m v) Q := by
  have hcr : m.canRead (r b + off) 16 = true := by rw [ha]; exact canRead_slice hs i 16 hi
  refine Run.mk hrun hf ?_ (Gate.of_has hc (by intro b hb; simp only [V2.baseReqs] at hb; simpa [V2.fpsimd] using hb)
    (fun rt h => by cases h))
  rw [ex_ldrq_off t b hb off hcr]
  refine h _ fun j hj => ?_
  rw [ha]
  exact read128_of hs i hi j hj

/-- `str qt, [xb, #off]` into owned bytes `L` at `A` (needs FP/ASIMD). -/
theorem r_strq {t b : BitVec 5} {off A : BitVec 64} {L : List (BitVec 8)} {F : SepProp} {i : Nat}
    (hc : CpuHas [V2.Hwcap.FP, V2.Hwcap.ASIMD] cpu)
    (hrun : s0.status = .Running)
    (hf : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m pc =
      some (.strSimd .Q128 t (.Offset (.gpr b) off)))
    (hs : m ⊨ (A ↦ₛ L) ∗ F) (ha : r b + off = A + BitVec.ofNat 64 i) (hi : i + 16 ≤ L.length)
    (hb : b ≠ 31#5 := by decide)
    (h : ∀ m' : Memory, (m' ⊨ (A ↦ₛ splice L i (leBytes 16 (v t))) ∗ F) →
      Run cpu pl ex (mkS s0 (pc + 4#64) r sp ps m' v) Q) :
    Run cpu pl ex (mkS s0 pc r sp ps m v) Q := by
  obtain ⟨hcw, hw⟩ := sat_write128 hs i hi (v t)
  rw [← ha] at hcw hw
  refine Run.mk hrun hf ?_ (Gate.of_has hc (by intro b hb; simp only [V2.baseReqs] at hb; simpa [V2.fpsimd] using hb)
    (fun rt h => by cases h))
  rw [ex_strq_off t b hb off hcw]
  exact h _ hw

end

end AeadNoLeaksK7.Init
end

section
set_option autoImplicit false

namespace AeadNoLeaksK7.Fin

end AeadNoLeaksK7.Fin
end

section
set_option autoImplicit false

namespace AeadNoLeaksK7.Fin

open Arm64 Arm64.Obj AeadNoLeaksFw ChachaPolyBoringssl Poly1305Boringssl AeadNoLeaksK7.Port
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl

theorem pc_step (b : BitVec 64) (k : Nat) : b + BitVec.ofNat 64 k + 4#64 = b + BitVec.ofNat 64 (k + 4) :=
  addr_add b k 4

theorem u32At_lt (L : List (BitVec 8)) (k : Nat) : u32At L k < 2 ^ 32 := by
  unfold u32At
  generalize (L.drop k) = X
  have : ∀ Y : List (BitVec 8), leBytesToNum Y < 256 ^ Y.length := by
    intro Y; induction Y with
    | nil => simp [leBytesToNum]
    | cons y Y ih =>
      simp only [leBytesToNum, List.foldr_cons, List.length_cons] at ih ⊢
      have := y.isLt
      rw [Nat.pow_succ]; nlinarith
  have h := this (X.take 4)
  have hl : (X.take 4).length ≤ 4 := by simp
  calc leBytesToNum (X.take 4) < 256 ^ (X.take 4).length := h
    _ ≤ 256 ^ 4 := Nat.pow_le_pow_right (by decide) hl
    _ = 2 ^ 32 := by norm_num

theorem le16 (X : List (BitVec 8)) (h : 16 ≤ X.length) :
    leBytesToNum (X.take 16) = u32At X 0 + 2 ^ 32 * u32At X 4 + 2 ^ 64 * u32At X 8 + 2 ^ 96 * u32At X 12 := by
  match X, h with
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: b8 :: b9 :: b10 :: b11 :: b12 :: b13 :: b14 :: b15 :: rest, _ =>
    simp only [u32At, leBytesToNum, List.take, List.drop, List.foldr]
    ring

end AeadNoLeaksK7.Fin
end

section
set_option autoImplicit false

namespace AeadNoLeaksK7.Fin

open Poly1305Boringssl

theorem u32At_append_left (X Y : List (BitVec 8)) (k : Nat) (h : k + 4 ≤ X.length) :
    u32At (X ++ Y) k = u32At X k := by
  unfold u32At
  rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]

end AeadNoLeaksK7.Fin
end

section
set_option autoImplicit false

namespace AeadNoLeaksK7.Fin

open Arm64 Arm64.Obj AeadNoLeaksFw ChachaPolyBoringssl Poly1305Boringssl AeadNoLeaksK7.Port
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl

end AeadNoLeaksK7.Fin
end

section
set_option autoImplicit false

namespace AeadNoLeaksK7.Init

open Arm64 Arm64.Obj AeadNoLeaksFw ChachaPolyBoringssl Poly1305Boringssl AeadNoLeaksK7.Port
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl
  AeadNoLeaksK7.Fin

/-- A list cut at `n`. -/
theorem cut (L : List (BitVec 8)) (n : Nat) (h : n ≤ L.length) :
    ∃ X Y : List (BitVec 8), L = X ++ Y ∧ X.length = n ∧ Y.length = L.length - n :=
  ⟨L.take n, L.drop n, (List.take_append_drop n L).symm, by simp; omega, by simp⟩

/-- The struct bytes from `S`, cut at the fields the stores write. -/
theorem pieces (S : BitVec 64) (P0 P1 P2 P3 P4 P5 P6 P7 Buf U K Rest : List (BitVec 8))
    (h0 : P0.length = 8) (h1 : P1.length = 8) (h2 : P2.length = 8) (h3 : P3.length = 8)
    (h4 : P4.length = 4) (h5 : P5.length = 8) (h6 : P6.length = 8) (h7 : P7.length = 4)
    (hB : Buf.length = 16) (hU : U.length = 8) (hK : K.length = 16) :
    (S ↦ₛ (P0 ++ (P1 ++ (P2 ++ (P3 ++ (P4 ++ (P5 ++ (P6 ++ (P7 ++ (Buf ++ (U ++ (K ++ Rest)))))))))))) =
      ((S + BitVec.ofNat 64 0) ↦ₛ P0) ∗ ((S + BitVec.ofNat 64 8) ↦ₛ P1) ∗
      ((S + BitVec.ofNat 64 16) ↦ₛ P2) ∗ ((S + BitVec.ofNat 64 24) ↦ₛ P3) ∗
      ((S + BitVec.ofNat 64 32) ↦ₛ P4) ∗ ((S + BitVec.ofNat 64 36) ↦ₛ P5) ∗
      ((S + BitVec.ofNat 64 44) ↦ₛ P6) ∗ ((S + BitVec.ofNat 64 52) ↦ₛ P7) ∗
      ((S + BitVec.ofNat 64 56) ↦ₛ Buf) ∗ ((S + BitVec.ofNat 64 72) ↦ₛ U) ∗
      ((S + BitVec.ofNat 64 80) ↦ₛ K) ∗ ((S + BitVec.ofNat 64 96) ↦ₛ Rest) := by
  conv_lhs => rw [show S = S + BitVec.ofNat 64 0 by simp]
  simp only [pointsToBytes_append, h0, h1, h2, h3, h4, h5, h6, h7, hB, hU, hK, addr_add]

theorem full8 {L X : List (BitVec 8)} (h : L.length = 8) : L.take 0 ++ X ++ L.drop (0 + 8) = X := by
  rw [List.drop_of_length_le (by omega)]; simp

theorem full8' {L X Y : List (BitVec 8)} (h : L.length = 8) :
    L.take 0 ++ X ++ Y ++ L.drop (0 + 8) = X ++ Y := by
  rw [List.drop_of_length_le (by omega)]; simp

theorem full4 {L X : List (BitVec 8)} (h : L.length = 4) : L.take 0 ++ X ++ L.drop (0 + 4) = X := by
  rw [List.drop_of_length_le (by omega)]; simp

theorem full16 {L X : List (BitVec 8)} (h : L.length = 16) (hX : X.length = 16) : splice L 0 X = X := by
  unfold splice
  rw [List.drop_of_length_le (by omega)]; simp

theorem leBytes_eq {w : BitVec 128} {key : List (BitVec 8)} (hk : key.length = 32)
    (h : ∀ j (hj : j < 16), w.extractLsb' (8 * j) 8 = key[16 + j]'(by omega)) :
    leBytes 16 w = key.drop 16 := by
  apply List.ext_getElem (by simp [leBytes, hk])
  intro j h1 h2
  simp only [leBytes, List.length_map, List.length_range] at h1
  simp only [leBytes, List.getElem_map, List.getElem_range, List.getElem_drop]
  exact h j h1

theorem unpack64_zero : unpack64 0#64 = unpack32 0#32 ++ unpack32 0#32 := by decide

theorem u32At_u0 (x : BitVec 32) (Y : List (BitVec 8)) : u32At (unpack32 x ++ Y) 0 = x.toNat := by
  unfold u32At
  rw [List.drop_zero, List.take_append_of_le_length (by simp), List.take_of_length_le (by simp),
    leBytesToNum_unpack32]

theorem u32At_us (x : BitVec 32) (Y : List (BitVec 8)) (c : Nat) :
    u32At (unpack32 x ++ Y) (c + 4) = u32At Y c := by
  unfold u32At
  rw [show c + 4 = (unpack32 x).length + c by simp; omega, ← List.drop_drop, List.drop_left]

set_option maxHeartbeats 4000000 in
/-- `Rep` of the state bytes `init` leaves: the clamped `r` limbs and `5 r` at offsets 0..36 of the
aligned struct, the accumulator and `buf_used` zero, the key's last 16 bytes at 80. -/
theorem rep_init {a : BitVec 64} {A Buf Rest key : List (BitVec 8)}
    {q0 q1 q2 q3 q4 q5 q6 q7 q8 : BitVec 32}
    (hA : A.length = (64 - a.toNat % 64) % 64) (hB : Buf.length = 16) (hkey : key.length = 32)
    (hRest : Rest.length = 512 - 96 - A.length)
    (e0 : q0.toNat = iR0 (u32At key 0)) (e1 : q1.toNat = iR1 (u32At key 0) (u32At key 4))
    (e2 : q2.toNat = iR2 (u32At key 4) (u32At key 8)) (e3 : q3.toNat = iR3 (u32At key 8) (u32At key 12))
    (e4 : q4.toNat = iR4 (u32At key 12)) (e5 : q5.toNat = 5 * iR1 (u32At key 0) (u32At key 4))
    (e6 : q6.toNat = 5 * iR2 (u32At key 4) (u32At key 8))
    (e7 : q7.toNat = 5 * iR3 (u32At key 8) (u32At key 12)) (e8 : q8.toNat = 5 * iR4 (u32At key 12)) :
    Rep a (A ++ ((unpack32 q0 ++ unpack32 q1) ++ ((unpack32 q2 ++ unpack32 q3) ++
      ((unpack32 q4 ++ unpack32 q5) ++ ((unpack32 q6 ++ unpack32 q7) ++ (unpack32 q8 ++
      (unpack64 0#64 ++ (unpack64 0#64 ++ (unpack32 0#32 ++ (Buf ++ (unpack64 0#64 ++
      (key.drop 16 ++ Rest)))))))))))) key [] := by
  obtain ⟨b0, b1, b2, b3, b4, hval⟩ := init_limbs (u32At key 0) (u32At key 4) (u32At key 8)
    (u32At key 12) (u32At_lt _ _) (u32At_lt _ _) (u32At_lt _ _) (u32At_lt _ _)
  generalize hW : unpack32 q0 ++ (unpack32 q1 ++ (unpack32 q2 ++ (unpack32 q3 ++ (unpack32 q4 ++
    (unpack32 q5 ++ (unpack32 q6 ++ (unpack32 q7 ++ (unpack32 q8 ++ (unpack32 0#32 ++
    (unpack32 0#32 ++ (unpack32 0#32 ++ (unpack32 0#32 ++ unpack32 0#32)))))))))))) = W
  have hWl : W.length = 56 := by rw [← hW]; simp
  have eL : (unpack32 q0 ++ unpack32 q1) ++ ((unpack32 q2 ++ unpack32 q3) ++
      ((unpack32 q4 ++ unpack32 q5) ++ ((unpack32 q6 ++ unpack32 q7) ++ (unpack32 q8 ++
      (unpack64 0#64 ++ (unpack64 0#64 ++ (unpack32 0#32 ++ (Buf ++ (unpack64 0#64 ++
      (key.drop 16 ++ Rest)))))))))) = W ++ (Buf ++ (unpack64 0#64 ++ (key.drop 16 ++ Rest))) := by
    rw [← hW, unpack64_zero]; simp only [List.append_assoc]
  rw [eL]
  -- the words of W
  have hw : ∀ c, c + 4 ≤ 56 → u32At W c = u32At W c := fun _ _ => rfl
  have w0 : u32At W 0 = q0.toNat := by rw [← hW, u32At_u0]
  have w4 : u32At W 4 = q1.toNat := by rw [← hW, u32At_us, u32At_u0]
  have w8 : u32At W 8 = q2.toNat := by rw [← hW, u32At_us, u32At_us, u32At_u0]
  have w12 : u32At W 12 = q3.toNat := by rw [← hW, u32At_us, u32At_us, u32At_us, u32At_u0]
  have w16 : u32At W 16 = q4.toNat := by
    rw [← hW, u32At_us, u32At_us, u32At_us, u32At_us, u32At_u0]
  have w20 : u32At W 20 = q5.toNat := by
    rw [← hW, u32At_us, u32At_us, u32At_us, u32At_us, u32At_us, u32At_u0]
  have w24 : u32At W 24 = q6.toNat := by
    rw [← hW, u32At_us, u32At_us, u32At_us, u32At_us, u32At_us, u32At_us, u32At_u0]
  have w28 : u32At W 28 = q7.toNat := by
    rw [← hW, u32At_us, u32At_us, u32At_us, u32At_us, u32At_us, u32At_us, u32At_us, u32At_u0]
  have w32 : u32At W 32 = q8.toNat := by
    rw [← hW, u32At_us, u32At_us, u32At_us, u32At_us, u32At_us, u32At_us, u32At_us, u32At_us,
      u32At_u0]
  have wz : ∀ c, 36 ≤ c → c + 4 ≤ 56 → 4 ∣ c → u32At W c = 0 := by
    intro c h1 h2 h3
    obtain ⟨k, rfl⟩ := h3
    have : k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl
    · rw [← hW, show 4 * 9 = 32 + 4 from rfl, u32At_us, u32At_us, u32At_us, u32At_us, u32At_us,
        u32At_us, u32At_us, u32At_us, u32At_us, u32At_u0]; rfl
    · rw [← hW, show 4 * 10 = 36 + 4 from rfl, u32At_us, u32At_us, u32At_us, u32At_us, u32At_us,
        u32At_us, u32At_us, u32At_us, u32At_us, u32At_us, u32At_u0]; rfl
    · rw [← hW, show 4 * 11 = 40 + 4 from rfl, u32At_us, u32At_us, u32At_us, u32At_us, u32At_us,
        u32At_us, u32At_us, u32At_us, u32At_us, u32At_us, u32At_us, u32At_u0]; rfl
    · rw [← hW, show 4 * 12 = 44 + 4 from rfl, u32At_us, u32At_us, u32At_us, u32At_us, u32At_us,
        u32At_us, u32At_us, u32At_us, u32At_us, u32At_us, u32At_us, u32At_us, u32At_u0]; rfl
    · rw [← hW, show 4 * 13 = 48 + 4 from rfl, u32At_us, u32At_us, u32At_us, u32At_us, u32At_us,
        u32At_us, u32At_us, u32At_us, u32At_us, u32At_us, u32At_us, u32At_us, u32At_us]; rfl
  clear hw
  generalize hT : Buf ++ (unpack64 0#64 ++ (key.drop 16 ++ Rest)) = T
  have hTl : T.length = 512 - 56 - A.length := by
    rw [← hT]; simp [hB, hkey, hRest]; omega
  have hS : (A ++ (W ++ T)).drop ((64 - a.toNat % 64) % 64) = W ++ T := by
    rw [← hA, List.drop_left]
  have hSW : ∀ c, c + 4 ≤ 56 → u32At (W ++ T) c = u32At W c := fun c hc =>
    u32At_append_left W T c (by omega)
  have hT56 : (W ++ T).take 56 = W := List.take_left' hWl
  unfold Rep
  dsimp only
  rw [hS, hT56]
  have hr : ∀ i, rLimb W i = u32At W (4 * i) := fun i => rfl
  have hs : ∀ i, sLimb W i = u32At W (16 + 4 * i) := fun i => rfl
  have hh : ∀ i, hLimb W i = u32At W (36 + 4 * i) := fun i => rfl
  have hrS : limbVal (rLimb (W ++ T)) = limbVal (rLimb W) := by
    simp only [limbVal, rLimb]
    rw [hSW _ (by omega), hSW _ (by omega), hSW _ (by omega), hSW _ (by omega), hSW _ (by omega)]
  have hhS : limbVal (hLimb (W ++ T)) = limbVal (hLimb W) := by
    simp only [limbVal, hLimb]
    rw [hSW _ (by omega), hSW _ (by omega), hSW _ (by omega), hSW _ (by omega), hSW _ (by omega)]
  have hh0 : limbVal (hLimb W) = 0 := by
    simp only [limbVal, hh]
    rw [wz _ (by omega) (by omega) ⟨9, rfl⟩, wz _ (by omega) (by omega) ⟨10, rfl⟩,
      wz _ (by omega) (by omega) ⟨11, rfl⟩, wz _ (by omega) (by omega) ⟨12, rfl⟩,
      wz _ (by omega) (by omega) ⟨13, rfl⟩]
    all_goals norm_num
  have eTd : (W ++ T).drop 72 = unpack64 0#64 ++ (key.drop 16 ++ Rest) := by
    rw [← hT, show 72 = W.length + 16 by omega, ← List.drop_drop, List.drop_left,
      List.drop_left' hB]
  refine ⟨by simp [hA, hWl, hTl]; omega, hkey, ⟨hWl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hr, w0, e0]; exact b0
  · rw [hr, w4, e1]; exact b1
  · rw [hr, w8, e2]; exact b2
  · rw [hr, w12, e3]; exact b3
  · rw [hr, w16, e4]; exact b4
  · intro i h1 h2
    rw [hs, hr]
    interval_cases i
    · rw [w20, w4, e5, e1]
    · rw [w24, w8, e6, e2]
    · rw [w28, w12, e7, e3]
    · rw [w32, w16, e8, e4]
  · rw [hh, wz _ (by omega) (by omega) ⟨9, rfl⟩]; norm_num
  · intro i h1 h2
    rw [hh, wz _ (by omega) (by omega) ⟨9 + i, by omega⟩]; norm_num
  · rw [hrS]
    simp only [limbVal, hr]
    rw [w0, w4, w8, w12, w16, e0, e1, e2, e3, e4, hval, le16 key (by omega)]
  · rw [eTd, List.take_left' (by simp), leBytesToNum_unpack64]; rfl
  · simp
  · rw [show 80 = 72 + 8 from rfl, ← List.drop_drop, eTd, List.drop_left' (by simp),
      List.take_left' (by simp; omega)]
  · rw [hhS, hh0]
    simp [accumulate]

end AeadNoLeaksK7.Init
end

section
set_option autoImplicit false

namespace AeadNoLeaksK7.Upd

open Arm64 Arm64.Obj AeadNoLeaksFw ChachaPolyBoringssl Poly1305Boringssl AeadNoLeaksK7.Port
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl

/-! ## Flags of a 64-bit subtraction -/

section
variable {cpu : V2.Cpu} {ex : String → Option (State → State)} {pl : Placement} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128} {Q : State → Prop}

section
variable (svc : State → State) (s : State)
end

/-! ## Byte loads from read-only bytes, byte stores, 64-bit stores -/

/-- `str xzr, [xb, #off]` into owned bytes `L` at `A`. -/
theorem r_str64zr {b : BitVec 5} {off A : BitVec 64} {L : List (BitVec 8)} {F : SepProp} {i : Nat}
    (hrun : s0.status = .Running)
    (hf : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m pc =
      some (.str .X64 .xzr (.Offset (.gpr b) off)))
    (hs : m ⊨ (A ↦ₛ L) ∗ F) (ha : r b + off = A + BitVec.ofNat 64 i) (hi : i + 8 ≤ L.length)
    (hb : b ≠ 31#5 := by decide)
    (h : ∀ m' : Memory,
      (m' ⊨ (A ↦ₛ (L.take i ++ unpack64 0#64 ++ L.drop (i + 8))) ∗ F) →
      Run cpu pl ex (mkS s0 (pc + 4#64) r sp ps m' v) Q) :
    Run cpu pl ex (mkS s0 pc r sp ps m v) Q := by
  obtain ⟨-, -, w1⟩ := sat_read64_at hs hi
  refine Run.mk hrun hf ?_
  rw [ex_str]
  simp only [execStr, checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, Bool.not_true,
    Bool.false_eq_true, if_false, evalAddrMode, mkS_mem, mkS_readGpr, mkS_readXzr, hb, ha, w1,
    MemWidth.bytes, Memory.writeSized, mkS_setMem, mkS_advancePC]
  exact h _ (sat_write64_at hs hi _)

end

end AeadNoLeaksK7.Upd
end

section
set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK7.Init

open Arm64 Arm64.Obj AeadNoLeaksFw ChachaPolyBoringssl Poly1305Boringssl AeadNoLeaksK7.Port
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl
  AeadNoLeaksK7.Fin

/-- Move the stored piece `X` to the done part and bring the next one `Y` to the front. -/
theorem nxt {m : Memory} {X Y R D : SepProp} (h : m ⊨ X ∗ ((Y ∗ R) ∗ D)) : m ⊨ Y ∗ (R ∗ (X ∗ D)) :=
  Satisfies.of_eq h

theorem addr0 (S off : BitVec 64) (c : Nat) (h : off = BitVec.ofNat 64 c) :
    S + off = S + BitVec.ofNat 64 c + BitVec.ofNat 64 0 := by
  subst h; simp

theorem setw (x : BitVec 64) : (x.setWidth 32).toNat = x.toNat % 2 ^ 32 := by
  simp [BitVec.toNat_setWidth]

/-- The arithmetic of the masks: the stored words are the clamped limbs and their multiples by 5. -/
theorem init_vals (k0 k1 k2 k3 x13a x13b x13c x8b x9b x9c x9d x9e x8c x8d x8e x11b x11c x11d x12 : Nat)
    (hk0 : k0 < 2 ^ 32) (hk1 : k1 < 2 ^ 32) (hk2 : k2 < 2 ^ 32) (hk3 : k3 < 2 ^ 32)
    (h13a : x13a = (k0 % 2 ^ 32 / 2 ^ 26 + k1 % 2 ^ 32 * 2 ^ (32 - 26)) % 2 ^ 32)
    (h8b : x8b = k0 % 2 ^ 26)
    (h9b : x9b = (k1 % 2 ^ 32 / 2 ^ 20 + k2 % 2 ^ 32 * 2 ^ (32 - 20)) % 2 ^ 32)
    (h11b : x11b = (k2 % 2 ^ 32 / 2 ^ 14 + k3 % 2 ^ 32 * 2 ^ (32 - 14)) % 2 ^ 32)
    (h13b : x13b = x13a % 2 ^ 26)
    (h13c : x13c = (x13b % 2 ^ 32 &&& 0xffffff03))
    (h9c : x9c = x9b % 2 ^ 26)
    (h8c : x8c = x11b % 2 ^ 26)
    (h11c : x11c = k3 % 2 ^ 32 / 2 ^ 8 % 2 ^ 20)
    (h12 : x12 = (x13c % 2 ^ 32 + x13c % 2 ^ 32 * 2 ^ 2) % 2 ^ 32)
    (h9d : x9d = (x9c % 2 ^ 32 &&& 0xffffc0ff))
    (h8d : x8d = (x8c % 2 ^ 32 &&& 0xfff03fff))
    (h9e : x9e = (x9d % 2 ^ 32 + x9d % 2 ^ 32 * 2 ^ 2) % 2 ^ 32)
    (h8e : x8e = (x8d % 2 ^ 32 + x8d % 2 ^ 32 * 2 ^ 2) % 2 ^ 32)
    (h11d : x11d = (x11c % 2 ^ 32 + x11c % 2 ^ 32 * 2 ^ 2) % 2 ^ 32) :
    x8b % 2 ^ 32 = iR0 k0 ∧ x13c % 2 ^ 32 = iR1 k0 k1 ∧ x9d % 2 ^ 32 = iR2 k1 k2 ∧
      x8d % 2 ^ 32 = iR3 k2 k3 ∧ x11c % 2 ^ 32 = iR4 k3 ∧ x12 % 2 ^ 32 = 5 * iR1 k0 k1 ∧
      x9e % 2 ^ 32 = 5 * iR2 k1 k2 ∧ x8e % 2 ^ 32 = 5 * iR3 k2 k3 ∧ x11d % 2 ^ 32 = 5 * iR4 k3 := by
  obtain ⟨b0, b1, b2, b3, b4, -⟩ := init_limbs k0 k1 k2 k3 hk0 hk1 hk2 hk3
  have e1 : x13c = iR1 k0 k1 := by
    rw [h13c, h13b, h13a, iR1, Nat.mod_eq_of_lt hk0, Nat.mod_eq_of_lt hk1,
      Nat.mod_mod_of_dvd _ (by decide : 2 ^ 26 ∣ 2 ^ 32),
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide : 2 ^ 26 ≤ 2 ^ 32))]
  have e2 : x9d = iR2 k1 k2 := by
    rw [h9d, h9c, h9b, iR2, Nat.mod_eq_of_lt hk1, Nat.mod_eq_of_lt hk2,
      Nat.mod_mod_of_dvd _ (by decide : 2 ^ 26 ∣ 2 ^ 32),
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide : 2 ^ 26 ≤ 2 ^ 32))]
  have e3 : x8d = iR3 k2 k3 := by
    rw [h8d, h8c, h11b, iR3, Nat.mod_eq_of_lt hk2, Nat.mod_eq_of_lt hk3,
      Nat.mod_mod_of_dvd _ (by decide : 2 ^ 26 ∣ 2 ^ 32),
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide : 2 ^ 26 ≤ 2 ^ 32))]
  have e4 : x11c = iR4 k3 := by rw [h11c, iR4, Nat.mod_eq_of_lt hk3]
  have e0 : x8b = iR0 k0 := by rw [h8b, iR0]
  rw [e1] at h12; rw [e2] at h9e; rw [e3] at h8e; rw [e4] at h11d
  rw [e0, e1, e2, e3, e4, h12, h9e, h8e, h11d]
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem off_eq (x : Nat) : ((2 ^ 32 - x % 2 ^ 32) % 2 ^ 32) % 64 = (64 - x % 64) % 64 := by omega

theorem upd_lo {r : BitVec 5 → BitVec 64} {i : BitVec 5} {x : BitVec 64} {k : BitVec 5}
    (hk : 19 ≤ k.toNat) (hi : i.toNat < 19) : upd r i x k = r k := by
  apply upd_ne; intro e; subst e; omega

/-- Bring the key bytes (second in the to-do part) to the front. -/
theorem rd {m : Memory} {X Y R D : SepProp} (h : m ⊨ X ∗ ((Y ∗ R) ∗ D)) : m ⊨ Y ∗ (X ∗ (R ∗ D)) :=
  Satisfies.of_eq h

set_option maxHeartbeats 16000000 in
/-- `CRYPTO_poly1305_init` from its entry to `ret`. -/
theorem init_run {cpu : V2.Cpu} {ex : String → Option (State → State)} {pl : Placement}
    (hP : bsslAeadLib.Placeable pl) (hc : CpuHas [V2.Hwcap.FP, V2.Hwcap.ASIMD] cpu)
    {s0 : State} {r : BitVec 5 → BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    {sp0 a kp : BitVec 64} {roK : Bool} {st key : List (BitVec 8)} {F : SepProp} {Q : State → Prop}
    (hrun : s0.status = .Running) (hr0 : r 0#5 = a) (hr1 : r 1#5 = kp)
    (hst : st.length = 512) (hkey : key.length = 32)
    (hs : m ⊨ (a ↦ₛ st) ∗ bytesIn roK kp key ∗ F)
    (hQ : ∀ (m' : Memory) (r' : BitVec 5 → BitVec 64) (v' : BitVec 5 → BitVec 128) (st' : List (BitVec 8)),
      st'.length = 512 → Rep a st' key [] → (m' ⊨ (a ↦ₛ st') ∗ bytesIn roK kp key ∗ F) →
      (∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → r' k = r k) → r' 30#5 = r 30#5 → VKept v' v →
      Q (mkS s0 (r' 30#5) r' sp0 ps m' v')) :
    Run cpu pl ex (mkS s0 (pl.base + BitVec.ofNat 64 10144) r sp0 ps m v) Q := by
  have hR0 : Readable m kp key :=
    readable_of_bytesIn (Satisfies.of_eq hs (Q := bytesIn roK kp key ∗ (a ↦ₛ st) ∗ F))
  obtain ⟨off, hoff⟩ : ∃ off, off = (64 - a.toNat % 64) % 64 := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = a + BitVec.ofNat 64 off := ⟨_, rfl⟩
  have hoff64 : off < 64 := by omega
  obtain ⟨A, T1, e1, lA, lT1⟩ := cut st off (by omega)
  obtain ⟨P0, T2, e2, l0, lT2⟩ := cut T1 8 (by omega)
  obtain ⟨P1, T3, e3, l1, lT3⟩ := cut T2 8 (by omega)
  obtain ⟨P2, T4, e4, l2, lT4⟩ := cut T3 8 (by omega)
  obtain ⟨P3, T5, e5, l3, lT5⟩ := cut T4 8 (by omega)
  obtain ⟨P4, T6, e6, l4, lT6⟩ := cut T5 4 (by omega)
  obtain ⟨P5, T7, e7, l5, lT7⟩ := cut T6 8 (by omega)
  obtain ⟨P6, T8, e8, l6, lT8⟩ := cut T7 8 (by omega)
  obtain ⟨P7, T9, e9, l7, lT9⟩ := cut T8 4 (by omega)
  obtain ⟨Buf, T10, e10, lB, lT10⟩ := cut T9 16 (by omega)
  obtain ⟨U, T11, e11, lU, lT11⟩ := cut T10 8 (by omega)
  obtain ⟨K, Rest, e12, lK, lRest⟩ := cut T11 16 (by omega)
  subst e12 e11 e10 e9 e8 e7 e6 e5 e4 e3 e2 e1
  have hRest : Rest.length = 512 - 96 - A.length := by
    simp only [List.length_append] at hst; omega
  clear lT1 lT2 lT3 lT4 lT5 lT6 lT7 lT8 lT9 lT10 lT11 lRest
  rw [pointsToBytes_append, lA, ← hS,
    pieces S P0 P1 P2 P3 P4 P5 P6 P7 Buf U K Rest l0 l1 l2 l3 l4 l5 l6 l7 lB lU lK] at hs
  have hs1 : m ⊨ ((S + BitVec.ofNat 64 72) ↦ₛ U) ∗ ((((S + BitVec.ofNat 64 44) ↦ₛ P6) ∗
      (((S + BitVec.ofNat 64 0) ↦ₛ P0) ∗ (((S + BitVec.ofNat 64 8) ↦ₛ P1) ∗
      (((S + BitVec.ofNat 64 16) ↦ₛ P2) ∗ (((S + BitVec.ofNat 64 24) ↦ₛ P3) ∗
      (((S + BitVec.ofNat 64 32) ↦ₛ P4) ∗ (((S + BitVec.ofNat 64 36) ↦ₛ P5) ∗
      (((S + BitVec.ofNat 64 52) ↦ₛ P7) ∗ (((S + BitVec.ofNat 64 80) ↦ₛ K) ∗
      (bytesIn roK kp key ∗ (((S + BitVec.ofNat 64 56) ↦ₛ Buf) ∗ (((S + BitVec.ofNat 64 96) ↦ₛ Rest) ∗ F)))))))))))) ∗ (a ↦ₛ A)) := Satisfies.of_eq hs
  clear hs
  -- 10144: ldp w8, w9, [x1]
  refine r_ldp32R hrun (c_10144 hP) hR0 (i := 0) (by rw [hr1]) (by omega)
    (h := fun k0w k1w hk0 hk1 => ?_)
  rw [pc_step]
  -- 10148: ldp w11, w12, [x1, #8]
  refine r_ldp32R hrun (c_10148 hP) hR0 (i := 8)
    (by simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, hr1]) (by omega)
    (h := fun k2w k3w hk2 hk3 => ?_)
  rw [pc_step]
  -- 10152: neg w10, w0
  refine r_neg32 hrun (c_10152 hP) (h := fun w10 h10 => ?_)
  simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, hr0] at h10
  rw [pc_step]
  -- 10156: extr w13, w9, w8, #26
  refine r_extr32 hrun (c_10156 hP) (h := fun x13a h13a => ?_)
  simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h13a
  rw [pc_step]
  -- 10160: and x10, x10, #0x3f
  refine r_and64_3f hrun (c_10160 hP) (h := fun x10 h10' => ?_)
  simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, h10, off_eq] at h10'
  have hx10 : x10 = BitVec.ofNat 64 off := by
    apply BitVec.eq_of_toNat_eq; rw [h10', BitVec.toNat_ofNat]; omega
  rw [pc_step]
  -- 10164: and w8, w8, #0x3ffffff
  refine r_and32m26 hrun (c_10164 hP) (h := fun x8b h8b => ?_)
  simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h8b
  rw [pc_step]
  -- 10168: extr w9, w11, w9, #20
  refine r_extr32 hrun (c_10168 hP) (h := fun x9b h9b => ?_)
  simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h9b
  rw [pc_step]
  -- 10172: extr w11, w12, w11, #14
  refine r_extr32 hrun (c_10172 hP) (h := fun x11b h11b => ?_)
  simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h11b
  rw [pc_step]
  -- 10176: add x10, x0, x10
  refine r_add64 hrun (c_10176 hP) (h := ?_)
  have hSx : a + x10 = S := by rw [hx10, hS]
  rw [pc_step]
  -- 10180: and w13, w13, #0x3ffffff
  refine r_and32m26 hrun (c_10180 hP) (h := fun x13b h13b => ?_)
  simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h13b
  rw [pc_step]
  -- 10184: str xzr, [x10, #0x48]
  refine Upd.r_str64zr hrun (c_10184 hP) hs1 (i := 0)
    (by simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, hr0, hSx]; exact addr0 _ _ _ rfl) (by omega)
    (h := fun m1 hm1 => ?_)
  rw [full8 lU] at hm1
  replace hm1 := nxt hm1
  rw [pc_step]
  -- 10188: and w13, w13, #0xffffff03
  refine r_andImm32 hrun (c_10188 hP) (h := fun x13c h13c => ?_)
  simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h13c
  rw [show (0xffffff03ffffff03#64 : BitVec 64).toNat % 2 ^ 32 = 0xffffff03 from rfl] at h13c
  rw [pc_step]
  -- 10192: and w9, w9, #0x3ffffff
  refine r_and32m26 hrun (c_10192 hP) (h := fun x9c h9c => ?_)
  simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h9c
  rw [pc_step]
  -- 10196: stur xzr, [x10, #0x2c]
  refine r_stur64zr hrun (c_10196 hP) hm1 (i := 0)
    (by simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, hr0, hSx]; exact addr0 _ _ _ rfl) (by omega)
    (h := fun m2 hm2 => ?_)
  rw [full8 l6] at hm2
  replace hm2 := nxt hm2
  rw [pc_step]
  -- 10200: stp w8, w13, [x10]
  refine r_stp32L hrun (c_10200 hP) hm2 (i := 0)
    (by simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, hr0, hSx]; exact addr0 _ _ _ rfl) (by omega)
    (h := fun m3 hm3 => ?_)
  simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at hm3
  rw [full8' l0] at hm3
  replace hm3 := nxt hm3
  rw [pc_step]
  -- 10204: and w8, w11, #0x3ffffff
  refine r_and32m26 hrun (c_10204 hP) (h := fun x8c h8c => ?_)
  simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h8c
  rw [pc_step]
  -- 10208: ubfx w11, w12, #8, #20
  refine r_ubfx32 hrun (c_10208 hP) (h := fun x11c h11c => ?_)
  simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h11c
  rw [pc_step]
  -- 10212: add w12, w13, w13, lsl #2
  refine r_add32lsl hrun (c_10212 hP) (h := fun x12 h12 => ?_)
  simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h12
  rw [pc_step]
  -- 10216: and w9, w9, #0xffffc0ff
  refine r_andImm32 hrun (c_10216 hP) (h := fun x9d h9d => ?_)
  simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h9d
  rw [show (0xffffc0ffffffc0ff#64 : BitVec 64).toNat % 2 ^ 32 = 0xffffc0ff from rfl] at h9d
  rw [pc_step]
  -- 10220: and w8, w8, #0xfff03fff
  refine r_andImm32 hrun (c_10220 hP) (h := fun x8d h8d => ?_)
  simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h8d
  rw [show (0xfff03ffffff03fff#64 : BitVec 64).toNat % 2 ^ 32 = 0xfff03fff from rfl] at h8d
  rw [pc_step]
  -- 10224: stp w9, w8, [x10, #8]
  refine r_stp32L hrun (c_10224 hP) hm3 (i := 0)
    (by simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, hr0, hSx]; exact addr0 _ _ _ rfl) (by omega)
    (h := fun m4 hm4 => ?_)
  simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at hm4
  rw [full8' l1] at hm4
  replace hm4 := nxt hm4
  rw [pc_step]
  -- 10228: add w9, w9, w9, lsl #2
  refine r_add32lsl hrun (c_10228 hP) (h := fun x9e h9e => ?_)
  simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h9e
  rw [pc_step]
  -- 10232: add w8, w8, w8, lsl #2
  refine r_add32lsl hrun (c_10232 hP) (h := fun x8e h8e => ?_)
  simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h8e
  rw [pc_step]
  -- 10236: stp w11, w12, [x10, #0x10]
  refine r_stp32L hrun (c_10236 hP) hm4 (i := 0)
    (by simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, hr0, hSx]; exact addr0 _ _ _ rfl) (by omega)
    (h := fun m5 hm5 => ?_)
  simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at hm5
  rw [full8' l2] at hm5
  replace hm5 := nxt hm5
  rw [pc_step]
  -- 10240: add w11, w11, w11, lsl #2
  refine r_add32lsl hrun (c_10240 hP) (h := fun x11d h11d => ?_)
  simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h11d
  rw [pc_step]
  -- 10244: stp w9, w8, [x10, #0x18]
  refine r_stp32L hrun (c_10244 hP) hm5 (i := 0)
    (by simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, hr0, hSx]; exact addr0 _ _ _ rfl) (by omega)
    (h := fun m6 hm6 => ?_)
  simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at hm6
  rw [full8' l3] at hm6
  replace hm6 := nxt hm6
  rw [pc_step]
  -- 10248: str w11, [x10, #0x20]
  refine r_str32L hrun (c_10248 hP) hm6 (i := 0)
    (by simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, hr0, hSx]; exact addr0 _ _ _ rfl) (by omega)
    (h := fun m7 hm7 => ?_)
  simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at hm7
  rw [full4 l4] at hm7
  replace hm7 := nxt hm7
  rw [pc_step]
  -- 10252: stur xzr, [x10, #0x24]
  refine r_stur64zr hrun (c_10252 hP) hm7 (i := 0)
    (by simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, hr0, hSx]; exact addr0 _ _ _ rfl) (by omega)
    (h := fun m8 hm8 => ?_)
  rw [full8 l5] at hm8
  replace hm8 := nxt hm8
  rw [pc_step]
  -- 10256: str wzr, [x10, #0x34]
  refine r_str32zr hrun (c_10256 hP) hm8 (i := 0)
    (by simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, hr0, hSx]; exact addr0 _ _ _ rfl) (by omega)
    (h := fun m9 hm9 => ?_)
  rw [full4 l7] at hm9
  replace hm9 := nxt hm9
  rw [pc_step]
  -- 10260: ldr q0, [x1, #0x10]
  have hRk : Readable m9 kp key := readable_of_bytesIn (rd hm9)
  refine r_ldrq hc hrun (c_10260 hP) hRk (i := 16)
    (by simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, hr1]) (by omega)
    (h := fun q hq => ?_)
  rw [pc_step]
  -- 10264: str q0, [x10, #0x50]
  refine r_strq hc hrun (c_10264 hP) hm9 (i := 0)
    (by simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, hr0, hSx]; exact addr0 _ _ _ rfl) (by omega)
    (h := fun m10 hm10 => ?_)
  simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at hm10
  rw [full16 lK (by simp [leBytes]), leBytes_eq hkey hq] at hm10
  rw [pc_step]
  -- 10268: ret
  refine r_ret hrun (c_10268 hP) (h := Run.done ?_)
  have b0 : k0w.toNat < 2 ^ 32 := by rw [hk0]; exact u32At_lt _ _
  have b1 : k1w.toNat < 2 ^ 32 := by rw [hk1]; exact u32At_lt _ _
  have b2 : k2w.toNat < 2 ^ 32 := by rw [hk2]; exact u32At_lt _ _
  have b3 : k3w.toNat < 2 ^ 32 := by rw [hk3]; exact u32At_lt _ _
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8⟩ := init_vals k0w.toNat k1w.toNat k2w.toNat k3w.toNat
    x13a.toNat x13b.toNat x13c.toNat x8b.toNat x9b.toNat x9c.toNat x9d.toNat x9e.toNat x8c.toNat
    x8d.toNat x8e.toNat x11b.toNat x11c.toNat x11d.toNat x12.toNat b0 b1 b2 b3
    h13a h8b h9b h11b h13b h13c h9c h8c h11c h12 h9d h8d h9e h8e h11d
  simp only [Nat.zero_add, Nat.reduceAdd] at hk1 hk3
  simp only [hk0, hk1, hk2, hk3] at e0 e1 e2 e3 e4 e5 e6 e7 e8
  rw [← setw] at e0 e1 e2 e3 e4 e5 e6 e7 e8
  refine hQ m10 _ _ (A ++ ((unpack32 (x8b.setWidth 32) ++ unpack32 (x13c.setWidth 32)) ++
      ((unpack32 (x9d.setWidth 32) ++ unpack32 (x8d.setWidth 32)) ++
      ((unpack32 (x11c.setWidth 32) ++ unpack32 (x12.setWidth 32)) ++
      ((unpack32 (x9e.setWidth 32) ++ unpack32 (x8e.setWidth 32)) ++ (unpack32 (x11d.setWidth 32) ++
      (unpack64 0#64 ++ (unpack64 0#64 ++ (unpack32 0#32 ++ (Buf ++ (unpack64 0#64 ++
      (key.drop 16 ++ Rest)))))))))))) ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [List.length_append, unpack32_length, unpack64_length, List.length_drop, hkey, lB, lA]
    omega
  · exact rep_init (lA.trans hoff) lB hkey hRest e0 e1 e2 e3 e4 e5 e6 e7 e8
  · rw [pointsToBytes_append, lA, ← hS, pieces S _ _ _ _ _ _ _ _ Buf _ _ Rest (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) lB (by simp) (by simp [hkey])]
    exact Satisfies.of_eq hm10
  · intro k h1 _
    simp (disch := decide) only [upd_lo h1]
  · simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]
  · intro k h1 _
    rw [upd_ne _ _ (by rintro rfl; simp at h1)]

set_option maxHeartbeats 4000000 in
/-- The judgment from `init_run`. -/
theorem init_ok_aux : internalOkAll "CRYPTO_poly1305_init"
    (fun _ _ => (polyInitSpec 0 AeadNoLeaksK7.Rep).keepsTrace) := by
  refine internalOkAll_of_run 10144 (by decide +kernel) (by decide +kernel)
    fun cpu env ex x R s0 he => ?_
  obtain ⟨hE, hpc, hrun, hpre, -, -⟩ := he
  obtain ⟨roK, st, key⟩ := x
  have hP := placeable hE
  have hc := cpuHas_of_ok (cpuOk hE)
  simp only [polyInitSpec] at hpre ⊢
  change s0.mem ⊨ _ at hpre
  simp only [Arm64.Spec.keepsTrace] at hpre
  rw [sepConj_assoc, sat_pure_sep] at hpre
  obtain ⟨⟨hlen, hkey⟩, hpre⟩ := hpre
  have h1 := Satisfies.of_eq hpre (Q := (s0.readReg64 Reg.x0 ↦ₛ st) ∗
    bytesIn roK (s0.readReg64 Reg.x1) key ∗ (frame s0 0 ∗ (Lent env.pl ∗ R)))
  refine Run.congr (s' := mkS s0 (env.pl.base + BitVec.ofNat 64 10144) s0.regs.regs s0.sp s0.pstate
    s0.mem s0.vregs.regs) (by rw [← hpc]; rfl) ?_
  refine init_run hP hc (a := s0.readReg64 Reg.x0) (kp := s0.readReg64 Reg.x1) hrun
    (by simp [readGpr_unfold, Reg.x0]) (by simp [readGpr_unfold, Reg.x1]) hlen hkey h1 ?_
  intro m' r' v' st' hl' hrep hm hk h30 hv
  refine done_of_mkS hrun h30 rfl hk hv ?_
  refine keeps_post rfl ?_
  show m' ⊨ ((∃∗ st' : List (BitVec 8), ⌜st'.length = 512 ∧ AeadNoLeaksK7.Rep (s0.readReg64 Reg.x0) st' key []⌝ ∗
      (s0.readReg64 Reg.x0 ↦ₛ st')) ∗ bytesIn roK (s0.readReg64 Reg.x1) key ∗ frame s0 0) ∗ Lent env.pl ∗ R
  rw [sepConj_assoc, sepExists_sepConj, sat_sepExists]
  refine ⟨st', ?_⟩
  rw [sepConj_assoc, sat_pure_sep]
  exact ⟨⟨hl', hrep⟩, Satisfies.of_eq hm⟩

end AeadNoLeaksK7.Init

namespace AeadNoLeaksK7

open ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl

/-- `CRYPTO_poly1305_init` meets `polyInitSpec 0 Rep`. -/
theorem init_ok :
    internalOkAll "CRYPTO_poly1305_init" (fun _ _ => (polyInitSpec 0 AeadNoLeaksK7.Rep).keepsTrace) :=
  Init.init_ok_aux

end AeadNoLeaksK7
end

section
set_option autoImplicit false

namespace AeadNoLeaksK7

open ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl

theorem init_pub :
    internalOkAll "CRYPTO_poly1305_init" (fun _ _ => (polyInitSpec 0 bsslPolyRep).keepsTrace) :=
  init_ok

end AeadNoLeaksK7
end

open AeadNoLeaksBoringssl
open ChachaPolyBoringsslV2 (polyInitSpec bsslPolyRep)

theorem solution :
    internalOkAll "CRYPTO_poly1305_init" (fun _ _ => (polyInitSpec 0 bsslPolyRep).keepsTrace) :=
  AeadNoLeaksK7.init_pub
