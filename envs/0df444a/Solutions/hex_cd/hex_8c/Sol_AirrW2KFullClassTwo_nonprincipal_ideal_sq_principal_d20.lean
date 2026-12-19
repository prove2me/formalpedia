-- Prove2me | solution 1 for AirrW2KFullClassTwo.nonprincipal_ideal_sq_principal_d20
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-19T08:56:43.745614+00:00
-- url     : https://prove2.me/submissions/0d351186-22a4-4710-81cc-4fee67257a69

import Mathlib
import Definitions.hex_99.hex_44.Def_AirrW2KFullClassTwo
set_option autoImplicit false
open AirrW2KFullClassTwo

namespace KFCMain

abbrev R := QuadInt 0 (-5)

def QQ : R → Prop := IdealGen2 (c1 := 0) (c0 := -5) ⟨2, 0⟩ ⟨1, 1⟩

theorem Q_iff (x : R) : QQ x ↔ (x.a - x.b) % 2 = 0 := by
  obtain ⟨a, b⟩ := x
  constructor
  · rintro ⟨⟨p, q⟩, ⟨s, t⟩, h⟩
    simp only [qAdd, qMul] at h
    have h1 := congrArg QuadInt.a h
    have h2 := congrArg QuadInt.b h
    simp at h1 h2
    show (a - b) % 2 = 0
    omega
  · intro h
    replace h : (a - b) % 2 = 0 := h
    refine ⟨⟨(a - b) / 2, 0⟩, ⟨b, 0⟩, ?_⟩
    simp only [qAdd, qMul]
    have : a = (a - b) / 2 * 2 + b := by omega
    simp only [QuadInt.mk.injEq]
    constructor <;> omega

theorem Q_mul (r x : R) (h : QQ x) : QQ (qMul r x) := by
  obtain ⟨u, v, e⟩ := h
  refine ⟨qMul r u, qMul r v, ?_⟩
  rw [e]
  obtain ⟨a, b⟩ := r
  obtain ⟨c, d⟩ := u
  obtain ⟨e', f⟩ := v
  simp only [qAdd, qMul]
  simp only [QuadInt.mk.injEq]
  constructor <;> ring

theorem Q_add (x y : R) (hx : QQ x) (hy : QQ y) : QQ (qAdd x y) := by
  rw [Q_iff] at *
  simp only [qAdd]; omega

def S2 (x : R) : Prop := x.a % 2 = 0 ∧ x.b % 2 = 0

theorem sum_in {c1 c0 : Int} (l : List (QuadInt c1 c0)) (P : QuadInt c1 c0 → Prop)
    (h0 : P qZero) (hadd : ∀ x y, P x → P y → P (qAdd x y)) (h : ∀ x ∈ l, P x) :
    P (qListSum l) := by
  induction l with
  | nil => exact h0
  | cons x xs ih =>
    exact hadd _ _ (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

theorem fwd (x : R) (h : InIdealPow QQ 2 x) : S2 x := by
  obtain ⟨terms, ht, rfl⟩ := h
  apply sum_in
  · simp [qZero, S2]
  · intro x y hx hy; simp only [S2, qAdd] at *; omega
  · intro z hz
    obtain ⟨t, htm, rfl⟩ := List.mem_map.mp hz
    obtain ⟨hl, hq⟩ := ht t htm
    match t, hl, hq with
    | [y1, y2], _, hq =>
      have a1 := (Q_iff _).mp (hq y1 (by simp))
      have a2 := (Q_iff _).mp (hq y2 (by simp))
      obtain ⟨a, b⟩ := y1
      obtain ⟨c, d⟩ := y2
      simp only [qListProd, qMul, qOne, S2] at *
      obtain ⟨k, hk⟩ : ∃ k, a = b + 2 * k := ⟨(a - b) / 2, by omega⟩
      obtain ⟨m, hm⟩ : ∃ m, c = d + 2 * m := ⟨(c - d) / 2, by omega⟩
      subst hk hm
      constructor
      · exact Int.emod_eq_zero_of_dvd ⟨-2*b*d + b*m + k*d + 2*k*m, by simp; ring⟩
      · exact Int.emod_eq_zero_of_dvd ⟨b*d + k*d + b*m, by simp; ring⟩


theorem bwd (x : R) (h : S2 x) : InIdealPow QQ 2 x := by
  obtain ⟨a, b⟩ := x
  obtain ⟨h1, h2⟩ := h
  replace h1 : a % 2 = 0 := h1
  replace h2 : b % 2 = 0 := h2
  let r : R := ⟨a / 2, b / 2⟩
  have hq : ∀ y : R, (y.a - y.b) % 2 = 0 → QQ y := fun y hy => (Q_iff y).mpr hy
  have e1 : QQ (qMul r ⟨1, 1⟩) := by
    apply hq; simp only [qMul, r]; omega
  have e2 : QQ (⟨1, -1⟩ : R) := by apply hq; simp
  have e3 : QQ (qMul r ⟨-2, 0⟩) := by
    apply hq; simp only [qMul, r]; omega
  have e4 : QQ (⟨2, 0⟩ : R) := by apply hq; simp
  refine ⟨[[qMul r ⟨1, 1⟩, ⟨1, -1⟩], [qMul r ⟨-2, 0⟩, ⟨2, 0⟩]], ?_, ?_⟩
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · refine ⟨rfl, ?_⟩
      intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl <;> assumption
    · refine ⟨rfl, ?_⟩
      intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl <;> assumption
  · simp only [List.map, qListSum, qListProd, qMul, qAdd, qOne, qZero, r, QuadInt.mk.injEq]
    constructor <;> omega

theorem nonprin : ¬ ∃ g : R, ∀ x, QQ x ↔ IdealGen1 g x := by
  rintro ⟨⟨a, b⟩, hg⟩
  have hgQ : QQ ⟨a, b⟩ := (hg _).mpr ⟨⟨1, 0⟩, by simp [qMul]⟩
  have hpar : (a - b) % 2 = 0 := (Q_iff _).mp hgQ
  have h2 : QQ ⟨2, 0⟩ := (Q_iff _).mpr (by simp)
  have h3 : QQ ⟨1, 1⟩ := (Q_iff _).mpr (by simp)
  obtain ⟨⟨p, q⟩, e2⟩ := (hg _).mp h2
  obtain ⟨⟨u, v⟩, e3⟩ := (hg _).mp h3
  simp only [qMul, QuadInt.mk.injEq] at e2 e3
  obtain ⟨e2a, e2b⟩ := e2
  obtain ⟨e3a, e3b⟩ := e3
  have n1 : (p*p + 5*q*q) * (a*a + 5*b*b) = 4 := by
    have : (p*p + 5*q*q) * (a*a + 5*b*b) = (p*a + -5*q*b)^2 + 5*(p*b+q*a)^2 := by ring
    rw [this]
    have k1 : p*a + -5*q*b = 2 := by linarith
    have k2 : p*b+q*a = 0 := by linarith
    rw [k1, k2]; norm_num
  have n2 : (u*u + 5*v*v) * (a*a + 5*b*b) = 6 := by
    have : (u*u + 5*v*v) * (a*a + 5*b*b) = (u*a + -5*v*b)^2 + 5*(u*b+v*a)^2 := by ring
    rw [this]
    have k1 : u*a + -5*v*b = 1 := by linarith
    have k2 : u*b+v*a = 1 := by linarith
    rw [k1, k2]; norm_num
  have hn : 0 < a*a + 5*b*b := by
    rcases Int.lt_or_le 0 (a*a + 5*b*b) with h | h
    · exact h
    · nlinarith [mul_self_nonneg a, mul_self_nonneg b, mul_self_nonneg p, mul_self_nonneg q]
  have hle : a*a + 5*b*b ≤ 4 := Int.le_of_dvd (by norm_num) ⟨_, n1.symm.trans (mul_comm _ _)⟩
  have hb : b = 0 := by
    by_contra hb
    have := int_sq_ge_one hb
    nlinarith [mul_self_nonneg a]
  subst hb
  have ha : -2 ≤ a ∧ a ≤ 2 := by constructor <;> nlinarith
  obtain ⟨ha1, ha2⟩ := ha
  interval_cases a <;> simp at hpar hn n1 n2 <;> omega

theorem sq_eq (x : R) : InIdealPow QQ 2 x ↔ IdealGen1 ⟨2, 0⟩ x := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := fwd x h
    obtain ⟨a, b⟩ := x
    refine ⟨⟨a / 2, b / 2⟩, ?_⟩
    simp only [qMul, QuadInt.mk.injEq] at *
    constructor <;> omega
  · rintro ⟨r, rfl⟩
    apply bwd
    obtain ⟨p, q⟩ := r
    simp only [S2, qMul]
    constructor <;> omega

end KFCMain

theorem solution :
    let Q := IdealGen2 (c1 := 0) (c0 := -5) ⟨2, 0⟩ ⟨1, 1⟩
    (¬ ∃ g : QuadInt 0 (-5), ∀ x, Q x ↔ IdealGen1 g x) ∧
    (∀ x : QuadInt 0 (-5), InIdealPow Q 2 x ↔ IdealGen1 ⟨2, 0⟩ x) :=
  ⟨KFCMain.nonprin, KFCMain.sq_eq⟩
