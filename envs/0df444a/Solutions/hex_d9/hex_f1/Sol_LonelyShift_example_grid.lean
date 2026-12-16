-- Prove2me | solution 1 for LonelyShift.example_grid
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-16T17:33:13.867828+00:00
-- url     : https://prove2.me/submissions/2d81418c-6f2d-4f6f-be07-80ea7ec286e2

import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Definitions.hex_f8.hex_2e.Def_LonelyShift

/-! A rational perturbation criterion for the integer-speed Lonely Runner problem.
k counts the stationary runner. S contains the positive relative speeds. -/
namespace LonelyShift
open Finset
variable {k q a M : ℕ} {S : Finset ℕ}


private theorem between {x : ℝ} (j : ℕ)
    (lo : (j : ℝ) + 1/(k : ℝ) ≤ x)
    (hi : x + 1/(k : ℝ) ≤ (j : ℝ) + 1) (z : ℤ) :
    1/(k : ℝ) ≤ |x-z| := by
  by_cases h : z ≤ (j : ℤ)
  · have h' : (z : ℝ) ≤ j := by exact_mod_cast h
    exact le_trans (by linarith : 1/(k : ℝ) ≤ x-z) (le_abs_self _)
  · have h' : (j : ℝ)+1 ≤ z := by exact_mod_cast (show (j : ℤ)+1 ≤ z by omega)
    exact le_trans (by linarith : 1/(k : ℝ) ≤ -(x-z)) (neg_le_abs _)

/-- Test the time (a*k*M + b)/(q*k*M) using natural numbers only. -/
private theorem witness {b : ℕ} (hk : 0 < k) (hq : 0 < q) (hm : 0 < M)
    (hn : 0 < a*k*M+b)
    (bounds : ∀ v ∈ S, q*M ≤ (v*a%q)*k*M+b*v ∧
      (v*a%q)*k*M+b*v+q*M ≤ q*k*M) : Lonely k S := by
  have K : (0 : ℝ) < k := by exact_mod_cast hk
  have Q : (0 : ℝ) < q := by exact_mod_cast hq
  have H : (0 : ℝ) < M := by exact_mod_cast hm
  have N : (0 : ℝ) < (a : ℝ)*k*M+b := by exact_mod_cast hn
  refine ⟨((a : ℝ)*k*M+b)/(q*k*(M : ℝ)),div_pos N (by positivity),?_⟩
  intro v hv z
  let j := v*a/q
  let r := v*a%q
  obtain ⟨h1,h2⟩ := bounds v hv
  have lo : (q : ℝ)*M ≤ (r : ℝ)*k*M+(b : ℝ)*v := by exact_mod_cast h1
  have hi : (r : ℝ)*k*M+(b : ℝ)*v+(q : ℝ)*M ≤ (q : ℝ)*k*M := by exact_mod_cast h2
  have e : (r : ℝ)+(q : ℝ)*j = (v : ℝ)*a := by exact_mod_cast Nat.mod_add_div (v*a) q
  have E := congrArg (fun y : ℝ => y*k*M) e
  apply between j _ _ z <;> field_simp <;> linarith

private theorem grid (hk : 0 < k) (hq : 0 < q) (h2 : q ≤ 2*k) (ha : 0 < a)
    (h : ∀ v ∈ S, 2 ≤ v*a%q ∧ v*a%q + 2 ≤ q) : Lonely k S := by
  apply witness (M := 1) (a := a) (b := 0) hk hq (by decide) (by positivity)
  intro v hv
  obtain ⟨lo,hi⟩ := h v hv
  simp only [mul_one,zero_mul,add_zero]
  have := Nat.mul_le_mul_right k lo
  have h' := Nat.mul_le_mul_right k hi
  rw [Nat.add_mul] at h'
  omega



private theorem unscale {v b : ℕ} (hq : 1 < q) (h : b*a%q = 1) :
    v ≡ (v*a%q)*b [MOD q] := by
  have he : b*a ≡ 1 [MOD q] := by
    exact h.trans (Nat.mod_eq_of_lt (by omega : 1 < q)).symm
  have hr : v*a%q ≡ v*a [MOD q] := Nat.mod_mod _ _
  have hx := (he.mul_left v).symm
  rw [mul_one, mul_comm b a, ← mul_assoc] at hx
  exact hx.trans (hr.mul_right b).symm

private theorem residueFacts {v b : ℕ} (hq : 1 < q)
    (h : b*a%q = 1) (hv : ¬ q ∣ v) :
    0 < v*a%q ∧ (v*a%q = 1 ∨ v*a%q + 1 = q → cls q v = cls q b) := by
  have he := unscale (v := v) hq h
  have hn : v%q ≠ 0 := fun e => hv (Nat.dvd_iff_mod_eq_zero.mpr e)
  constructor
  · by_contra! hz
    rw [show v*a%q = 0 by omega,zero_mul] at he
    exact hv (Nat.modEq_zero_iff_dvd.mp he)
  · unfold cls
    rintro (e|e)
    · rw [e,one_mul] at he
      have eq : v%q = b%q := he
      rw [eq]
    · have hsum : v+b ≡ 0 [MOD q] := by
        have hs := he.add_right b
        rw [← Nat.succ_mul,show (v*a%q).succ = q by omega] at hs
        exact hs.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right q b))
      have hz := Nat.dvd_iff_mod_eq_zero.mp (Nat.modEq_zero_iff_dvd.mp hsum)
      rw [Nat.add_mod] at hz
      have hb := Nat.mod_lt b (by omega : 0 < q)
      have := Nat.mod_lt v (by omega : 0 < q)
      by_cases hl : v%q+b%q < q
      · rw [Nat.mod_eq_of_lt hl] at hz
        omega
      · rw [Nat.mod_eq_sub_mod (by omega : v%q+b%q ≥ q),Nat.mod_eq_of_lt (by omega)] at hz
        omega

/-- Missing even one signed class gives a grid witness. -/
private theorem coverage (hp : q.Prime) (hb : q ≤ 2*k) (hn : ∀ v ∈ S, ¬ q ∣ v)
    (fail : ¬ Lonely k S) :
    Icc 1 ((q-1)/2) ⊆ S.image (cls q) := by
  intro b hmem
  obtain ⟨hl,hu⟩ := mem_Icc.mp hmem
  have hq := hp.one_lt
  obtain ⟨a,_,ha⟩ := Nat.exists_mul_mod_eq_one_of_coprime
    (hp.coprime_iff_not_dvd.mpr (show ¬ q ∣ b from
      fun h => by have := Nat.le_of_dvd hl h; omega)).symm hq
  have pos : 0 < a := Nat.pos_of_ne_zero (by intro e; rw [e,mul_zero,Nat.zero_mod] at ha; omega)
  by_contra missing
  apply fail
  apply grid (by omega) (by omega) hb pos
  intro v hv
  obtain ⟨h0,h1⟩ := residueFacts hq ha (hn v hv)
  have he : cls q b = b := by unfold cls; rw [Nat.mod_eq_of_lt (by omega : b < q)]; omega
  have hne : ¬ (v*a%q = 1 ∨ v*a%q + 1 = q) :=
    fun e => missing (mem_image.mpr ⟨v,hv,(h1 e).trans he⟩)
  have := Nat.mod_lt (v*a) (by omega : 0 < q)
  omega


-- The positive shift can endanger only the last two grid positions.
private theorem shiftUpper {v r : ℕ} (hk : k < q) (hu : q ≤ 2*k)
    (hv : v ≤ M) (hr : r+2 ≤ q)
    (budget : r+2 = q → (q-k)*v ≤ (2*k-q)*M) :
    r*k*M+(q-k)*v+q*M ≤ q*k*M := by
  by_cases e : r+2 = q
  · have h := budget e
    have eq : r*k*M + (2*k-q)*M + q*M = q*k*M := by
      rw [add_assoc,← Nat.add_mul,Nat.sub_add_cancel hu,← Nat.add_mul,← Nat.add_mul,e]
    omega
  · have h := Nat.mul_le_mul_left (q-k) hv
    have hl := Nat.mul_le_mul_right k (show r+3 ≤ q by omega)
    rw [Nat.add_mul] at hl
    have h' := Nat.mul_le_mul_right M (show r*k+(q-k)+q ≤ q*k by omega)
    rw [Nat.add_mul,Nat.add_mul] at h'
    omega

/-- If the fastest speed has no signed collision modulo q, failure forces a
second speed in the class -2M with a strict size constraint. -/
private theorem obstruction (hk2 : 2 ≤ k) (hp : q.Prime) (hk : k < q) (hu : q ≤ 2*k)
    (hn : ∀ v ∈ S, ¬ q ∣ v) (hm : M ∈ S) (hmax : ∀ v ∈ S, v ≤ M)
    (unique : ∀ v ∈ S, cls q v = cls q M → v = M) (fail : ¬ Lonely k S) :
    ∃ v ∈ S, q ∣ v + 2*M ∧ (2*k-q)*M < (q-k)*v := by
  have hq := hp.one_lt
  have pos : 0 < M := Nat.pos_of_ne_zero (fun e => hn M hm (e.symm ▸ dvd_zero q))
  obtain ⟨a,_,ha⟩ := Nat.exists_mul_mod_eq_one_of_coprime
    (hp.coprime_iff_not_dvd.mpr (hn M hm)).symm hq
  by_contra! contra
  apply fail
  apply witness (q := q) (a := a) (b := q-k) (M := M) (by omega) (by omega) pos (by omega)
  intro v hv
  obtain ⟨h0,h1⟩ := residueFacts hq ha (hn v hv)
  have hl := Nat.mod_lt (v*a) (by omega : 0 < q)
  have eq : v*a%q = 1 ∨ v*a%q + 1 = q → v = M := fun e => unique v hv (h1 e)
  constructor
  · by_cases e : v*a%q = 1
    · have h := eq (.inl e)
      rw [e,one_mul,h,← Nat.add_mul,Nat.add_sub_of_le hk.le]
    · have h := Nat.mul_le_mul_right k (show 2 ≤ v*a%q by omega)
      exact le_trans (Nat.mul_le_mul_right M (hu.trans h)) (Nat.le_add_right _ _)
  · have h2 : v*a%q + 2 ≤ q := by
      by_contra! ne
      have h := eq (.inr (by omega))
      subst v
      omega
    apply shiftUpper hk hu (hmax v hv) h2
    intro e
    apply contra v hv
    have h := (unscale (v := v) hq ha).add_right (2*M)
    rw [← Nat.add_mul,e] at h
    exact Nat.modEq_zero_iff_dvd.mp (h.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right q M)))


/-- At the endpoint q = 2k-1 every signed class has exactly one representative
in a failing instance with no speed divisible by q. -/
private theorem endpoint_injective (hp : q.Prime) (hq : q+1 = 2*k) (hc : S.card ≤ k-1)
    (hn : ∀ v ∈ S, ¬ q ∣ v) (fail : ¬ Lonely k S) :
    Set.InjOn (cls q) (↑S : Set ℕ) := by
  apply card_image_iff.mp
  apply le_antisymm card_image_le
  have h := card_le_card (coverage hp (by omega) hn fail)
  rw [Nat.card_Icc] at h
  omega

private theorem endpoint (hk : 2 ≤ k) (hp : q.Prime) (hq : q+1 = 2*k)
    (hc : S.card ≤ k-1) (hn : ∀ v ∈ S, ¬ q ∣ v)
    (hm : M ∈ S) (hmax : ∀ v ∈ S, v ≤ M) (fail : ¬ Lonely k S) :
    ∃ v ∈ S, q ∣ v + 2*M ∧ M < (k-1)*v := by
  have hi := endpoint_injective hp hq hc hn fail
  have h := obstruction hk hp (by omega) (by omega) hn hm hmax
    (fun _ hv e => hi hv hm e) fail
  rwa [show 2*k-q=1 by omega,one_mul,show q-k=k-1 by omega] at h

/-- At smaller moduli the size condition is impossible. -/
private theorem smallPrime (hk : 2 ≤ k) (hp : q.Prime) (hlo : k < q) (hu : 2*q ≤ 3*k)
    (hn : ∀ v ∈ S, ¬ q ∣ v) (hm : M ∈ S) (hmax : ∀ v ∈ S, v ≤ M)
    (unique : ∀ v ∈ S, cls q v = cls q M → v = M) : Lonely k S := by
  by_contra fail
  obtain ⟨v,hv,_,hl⟩ := obstruction hk hp hlo (by omega) hn hm hmax unique fail
  exact (not_lt_of_ge (Nat.mul_le_mul (by omega : q-k ≤ 2*k-q) (hmax v hv))) hl

private theorem sixteen (hc : S.card ≤ 15) (hn : ∀ v ∈ S, ¬ 31 ∣ v)
    (hm : M ∈ S) (hmax : ∀ v ∈ S, v ≤ M)
    (exclude : ∀ v ∈ S, 31 ∣ v + 2*M → 15*v ≤ M) : Lonely 16 S := by
  by_contra fail
  obtain ⟨v,hv,hd,hl⟩ := endpoint (by decide : 2 ≤ 16) (by decide : Nat.Prime 31)
    (by decide) hc hn hm hmax fail
  exact (not_lt_of_ge (exclude v hv hd)) hl


/-- A more general sufficient condition. The pivot u may be any speed, a
need not be a unit, and q need not be prime. The budget measures how far
each speed can travel before entering the next forbidden interval. -/
private theorem pivot {u : ℕ} (hk : 0 < k) (hlo : k < q) (hu : q ≤ 2*k) (pos : 0 < u)
    (nonzero : ∀ v ∈ S, 0 < v*a%q)
    (first : ∀ v ∈ S, v*a%q = 1 → u ≤ v)
    (budget : ∀ v ∈ S, (q-k)*v + q*u ≤ (q-v*a%q)*k*u) : Lonely k S := by
  apply witness (q := q) (a := a) (b := q-k) (M := u) hk (by omega) pos (by omega)
  intro v hv
  have hr := Nat.mod_lt (v*a) (by omega : 0 < q)
  constructor
  · by_cases e : v*a%q = 1
    · have h := Nat.mul_le_mul_left (q-k) (first v hv e)
      rw [e,one_mul]
      have he : k*u+(q-k)*u = q*u := by rw [← Nat.add_mul,Nat.add_sub_of_le hlo.le]
      omega
    · have h0 := nonzero v hv
      have h := Nat.mul_le_mul_right k (show 2 ≤ v*a%q by omega)
      exact le_trans (Nat.mul_le_mul_right u (hu.trans h)) (Nat.le_add_right _ _)
  · have h := budget v hv
    have e : (v*a%q)*k*u+(q-v*a%q)*k*u = q*k*u := by
      rw [← Nat.add_mul,← Nat.add_mul,Nat.add_sub_of_le hr.le]
    omega

/-- At the endpoint each pivot has an approaching speed if loneliness fails. -/
private theorem all_pivots {u : ℕ} (hk : 2 ≤ k) (hp : q.Prime) (hq : q+1 = 2*k)
    (hc : S.card ≤ k-1) (hn : ∀ v ∈ S, ¬ q ∣ v)
    (hu : u ∈ S) (fail : ¬ Lonely k S) :
    ∃ a : ℕ, a < q ∧ u*a%q = 1 ∧ ∃ v ∈ S,
      (q-v*a%q)*k*u < (q-k)*v + q*u := by
  obtain ⟨a,ha,he⟩ := Nat.exists_mul_mod_eq_one_of_coprime
    (hp.coprime_iff_not_dvd.mpr (hn u hu)).symm hp.one_lt
  refine ⟨a,ha,he,?_⟩
  by_contra! h
  apply fail
  apply pivot (by omega : 0 < k) (by omega) (by omega)
    (Nat.pos_of_ne_zero (show u ≠ 0 from fun e => hn u hu (e.symm ▸ dvd_zero q))) _ _ h
  · exact fun v hv => (residueFacts hp.one_lt he (hn v hv)).1
  · intro v hv e
    have eq := (residueFacts hp.one_lt he (hn v hv)).2 (.inl e)
    exact (endpoint_injective hp hq hc hn fail hv hu eq).ge


private theorem example_grid :
    exampleSpeeds.card = 15 ∧ (∀ v ∈ exampleSpeeds, ¬31 ∣ v) ∧
    (exampleSpeeds.image (cls 31)).card = 15 ∧
    ∀ u ∈ exampleSpeeds, ∀ a : Fin 31, u*a.val%31 = 1 →
      ∃ v ∈ exampleSpeeds, let r := v*(16*u*a.val+15) % (31*16*u)
                          r < 31*u ∨ 15*31*u < r := by
  decide +kernel

private theorem example_lonely : Lonely 16 exampleSpeeds := by
  apply witness (q := 20) (M := 1) (a := 3) (b := 0) (by decide)
    (by decide) (by decide) (by decide)
  decide +kernel

end LonelyShift

theorem solution : LonelyShift.exampleSpeeds.card = 15 ∧ (∀ v ∈ LonelyShift.exampleSpeeds, ¬31 ∣ v) ∧
    (LonelyShift.exampleSpeeds.image (LonelyShift.cls 31)).card = 15 ∧
    ∀ u ∈ LonelyShift.exampleSpeeds, ∀ a : Fin 31, u*a.val%31 = 1 →
      ∃ v ∈ LonelyShift.exampleSpeeds, let r := v*(16*u*a.val+15) % (31*16*u)
                          r < 31*u ∨ 15*31*u < r :=
  LonelyShift.example_grid
