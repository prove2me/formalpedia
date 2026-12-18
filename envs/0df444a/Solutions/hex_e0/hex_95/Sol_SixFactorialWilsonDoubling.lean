-- Prove2me | solution 1 for SixFactorialWilsonDoubling
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T21:00:12.427683+00:00
-- url     : https://prove2.me/submissions/8b2a18c7-1978-4ff2-b6ad-2c3c6e5f6fef

import Mathlib.NumberTheory.Wilson
import Mathlib.Tactic.Ring

/-!
Six positive factorial indices with residue one.
Motivation: Agustín-Aquino and Hernández Santiago, Infinite tetrads of
congruent factorials. The infinitude hypothesis below remains open here.
-/
namespace SixFactorials
open Nat

def Hit (p n : ℕ) : Prop := (n.factorial : ZMod p) = 1

def Six (p : ℕ) : Prop :=
  ∃ a b c d : ℕ, 1 < a ∧ a < b ∧ b < c ∧ c < d ∧ d < p - 2 ∧ p - 2 < p ∧
    Hit p 1 ∧ Hit p a ∧ Hit p b ∧ Hit p c ∧ Hit p d ∧ Hit p (p - 2)

variable {p a b n : ℕ} [Fact p.Prime]

theorem reflection (hn : n < p) :
    (n.factorial : ZMod p) * ((p-1-n).factorial : ZMod p) = -(-1 : ZMod p)^n := by
  induction n with
  | zero => simp [ZMod.wilsons_lemma]
  | succ n ih =>
    have h := ih (by omega)
    rw [show p-1-n = (p-1-(n+1))+1 by omega, factorial_succ, Nat.cast_mul,
        show p-1-(n+1)+1 = p-(n+1) by omega, Nat.cast_sub (by omega : n+1 ≤ p),
        ZMod.natCast_self, zero_sub] at h
    rw [factorial_succ, Nat.cast_mul, pow_succ]
    calc
      _ = -((n.factorial : ZMod p) * (-((n+1 : ℕ) : ZMod p) *
          ((p-1-(n+1)).factorial : ZMod p))) := by ring
      _ = _ := by rw [h]; ring

theorem mirror (hn : n < p) (odd : Odd n) (h : Hit p n) : Hit p (p-1-n) := by
  unfold Hit at *
  simpa only [h, one_mul, odd.neg_one_pow, neg_neg] using reflection hn

theorem divides_iff : p ∣ n.factorial - 1 ↔ Hit p n := by
  rw [← Nat.modEq_iff_dvd' (show 1 ≤ n.factorial from factorial_pos n),
      ← ZMod.natCast_eq_natCast_iff, Nat.cast_one, eq_comm]
  rfl

def Shared (p a b : ℕ) : Prop :=
  1 < a ∧ a < b ∧ Odd a ∧ Odd b ∧ 2*b+1 < p ∧
    p ∣ Nat.gcd (a.factorial - 1) (b.factorial - 1)

theorem shared_six (h : Shared p a b) : Six p := by
  obtain ⟨ha,hab,oa,ob,hp,hg⟩ := h
  rw [Nat.dvd_gcd_iff, divides_iff, divides_iff] at hg
  have one : Hit p 1 := by simp [Hit]
  exact ⟨a,b,p-1-b,p-1-a,ha,hab,by omega,by omega,by omega,by omega,
    one,hg.1,hg.2,mirror (by omega) ob hg.2,mirror (by omega) oa hg.1,
    mirror (by omega) (by decide : Odd 1) one⟩

omit [Fact p.Prime] in
theorem beyond (hp : p.Prime) (hd : p ∣ n.factorial - 1) : n < p := by
  by_contra! h
  exact hp.not_dvd_one ((Nat.dvd_sub_iff_right (factorial_pos n)
    (Nat.dvd_factorial hp.pos h)).mp hd)

omit [Fact p.Prime] in
/-- Every common prime works, including primes at most twice the larger index. -/
theorem six_mod_six (hp : p.Prime) (ha : 1 < a) (hab : a < b)
    (ra : a % 6 = 1) (rb : b % 6 = 1)
    (hg : p ∣ Nat.gcd (a.factorial - 1) (b.factorial - 1)) : Six p := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨da,db⟩ := Nat.dvd_gcd_iff.mp hg
  have bp := beyond hp db
  have oddp := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have np : p % 3 ≠ 0 := by
    intro he
    have := hp.eq_one_or_self_of_dvd 3 (Nat.dvd_iff_mod_eq_zero.mpr he)
    omega
  have avoid (x y : ℕ) (hx : x % 6 = 1) (hy : y % 6 = 1) : p ≠ x+y+1 := by
    intro eq
    apply np
    rw [eq, Nat.add_mod, Nat.add_mod x y]
    have ex : x % 3 = 1 := by rw [← Nat.mod_mod_of_dvd x (by decide : 3 ∣ 6), hx]
    have ey : y % 3 = 1 := by rw [← Nat.mod_mod_of_dvd y (by decide : 3 ∣ 6), hy]
    rw [ex,ey]
  have na := avoid a a ra ra
  have nb := avoid b b rb rb
  have nab := avoid a b ra rb
  have ne := avoid b 1 rb rfl
  have gap : b+2 < p := by omega
  have A := divides_iff.mp da
  have B := divides_iff.mp db
  have A' := mirror (by omega : a < p) (Nat.odd_iff.mpr (by omega)) A
  have B' := mirror bp (Nat.odd_iff.mpr (by omega)) B
  have one : Hit p 1 := by simp [Hit]
  have last : Hit p (p-2) := mirror (by omega) (by decide : Odd 1) one
  by_cases x : 2*b+1 < p
  · exact ⟨a,b,p-1-b,p-1-a,ha,hab,by omega,by omega,by omega,by omega,
      one,A,B,B',A',last⟩
  by_cases y : 2*a+1 > p
  · exact ⟨p-1-b,p-1-a,a,b,by omega,by omega,by omega,hab,by omega,by omega,
      one,B',A',A,B,last⟩
  by_cases z : a+b+1 < p
  · exact ⟨a,p-1-b,b,p-1-a,ha,by omega,by omega,by omega,by omega,by omega,
      one,A,B',B,A',last⟩
  exact ⟨p-1-b,a,p-1-a,b,by omega,by omega,by omega,by omega,by omega,by omega,
    one,B',A,A',B,last⟩

/-- Sufficient infinitude criterion. The premise is not assumed to be established. -/
theorem unbounded_of_gcd
    (H : ∀ N : ℕ, ∃ a b : ℕ, 1 < a ∧ a < b ∧ N < b ∧ a % 6 = 1 ∧ b % 6 = 1 ∧
        1 < Nat.gcd (a.factorial - 1) (b.factorial - 1)) :
    ∀ N : ℕ, ∃ p : ℕ, p.Prime ∧ N < p ∧ Six p := by
  intro N
  obtain ⟨i,j,hi,hij,hn,ri,rj,hg⟩ := H N
  obtain ⟨q,hq,d⟩ := Nat.exists_prime_and_dvd (ne_of_gt hg)
  exact ⟨q,hq,hn.trans (beyond hq (Nat.dvd_gcd_iff.mp d).2),
    six_mod_six hq hi hij ri rj d⟩


omit [Fact p.Prime] in
/-- Reflection doubles any finite set of hits in the residue class 1 mod 6. -/
theorem double_hits (hp : p.Prime) (large : 3 < p) (S : Finset ℕ)
    (hs : ∀ i ∈ S, i % 6 = 1 ∧ p ∣ i.factorial - 1) :
    ∃ T : Finset ℕ, T.card = 2 * S.card ∧ ∀ j ∈ T, 1 ≤ j ∧ j < p ∧ Hit p j := by
  have : Fact p.Prime := ⟨hp⟩
  have np : p % 3 ≠ 0 := by
    intro he
    have := hp.eq_one_or_self_of_dvd 3 (Nat.dvd_iff_mod_eq_zero.mpr he)
    omega
  have oddp := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  let f := fun i : ℕ => p-1-i
  have bounds (i : ℕ) (hi : i ∈ S) : 1 ≤ i ∧ i < p-1 := by
    have h := (hs i hi).1
    have b := beyond hp (hs i hi).2
    omega
  have inj : Set.InjOn f ↑S := by
    intro x hx y hy eq
    have := bounds x hx
    have := bounds y hy
    unfold f at eq
    omega
  have dis : Disjoint S (S.image f) := by
    rw [Finset.disjoint_left]
    intro x hx h
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
    have rx := (hs _ hx).1
    have ry := (hs _ hy).1
    have by' := bounds y hy
    have eq : p = f y + y + 1 := by unfold f; omega
    apply np
    rw [eq, Nat.add_mod, Nat.add_mod (f y) y,
        ← Nat.mod_mod_of_dvd (f y) (by decide : 3 ∣ 6), rx,
        ← Nat.mod_mod_of_dvd y (by decide : 3 ∣ 6), ry]
  refine ⟨S ∪ S.image f, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint dis, Finset.card_image_of_injOn inj, two_mul]
  intro j hj
  rcases Finset.mem_union.mp hj with h|h
  · have := bounds j h
    exact ⟨by omega,by omega,divides_iff.mp (hs _ h).2⟩
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
  have h := bounds i hi
  have r := (hs _ hi).1
  unfold f
  exact ⟨by omega,by omega,mirror (by omega) (Nat.odd_iff.mpr (by omega))
    (divides_iff.mp (hs _ hi).2)⟩
theorem example823 : Six 823 := by
  apply six_mod_six (a := 49) (b := 97)
  all_goals decide +kernel

theorem example971 : Six 971 := by
  apply six_mod_six (a := 361) (b := 505)
  all_goals decide +kernel

end SixFactorials

open SixFactorials
theorem solution :
    let hit := fun p n : ℕ => (n.factorial : ZMod p) = 1
    let six := fun p : ℕ => ∃ a b c d : ℕ,
      1 < a ∧ a < b ∧ b < c ∧ c < d ∧ d < p - 2 ∧ p - 2 < p ∧
      hit p 1 ∧ hit p a ∧ hit p b ∧ hit p c ∧ hit p d ∧ hit p (p-2)
    (∀ p : ℕ, p.Prime → 3 < p → ∀ S : Finset ℕ,
      (∀ i ∈ S, i % 6 = 1 ∧ p ∣ i.factorial - 1) →
      ∃ T : Finset ℕ, T.card = 2 * S.card ∧ ∀ j ∈ T, 1 ≤ j ∧ j < p ∧ hit p j) ∧
    (∀ p a b : ℕ, p.Prime → 1 < a → a < b → a % 6 = 1 → b % 6 = 1 →
      p ∣ Nat.gcd (a.factorial - 1) (b.factorial - 1) → six p) ∧
    ((∀ N : ℕ, ∃ a b : ℕ, 1 < a ∧ a < b ∧ N < b ∧ a % 6 = 1 ∧ b % 6 = 1 ∧
      1 < Nat.gcd (a.factorial - 1) (b.factorial - 1)) →
      ∀ N : ℕ, ∃ p : ℕ, p.Prime ∧ N < p ∧ six p) ∧
    six 823 ∧ six 971 := by
  exact ⟨fun _ => double_hits, fun _ _ _ => six_mod_six, unbounded_of_gcd,
    example823, example971⟩
