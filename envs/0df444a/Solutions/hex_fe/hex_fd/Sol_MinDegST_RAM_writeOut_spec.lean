-- Prove2me | solution 1 for MinDegST.RAM.writeOut_spec
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T12:00:03.007412+00:00
-- url     : https://prove2.me/submissions/b770aaa5-4cc7-458f-acef-eab14d21a346

import Mathlib.Tactic
import Definitions.hex_57.hex_1c.Def_MinDegST_RAMStmt

section
set_option autoImplicit false

namespace MinDegST.RAM

open Function

theorem natAbs_le_of_nonneg {x : ℤ} {V : ℕ} (h0 : 0 ≤ x) (h : x ≤ V) : x.natAbs ≤ V := by
  omega

theorem bounded_update {V : ℕ} {σ : Regs} (h : Bounded V σ) (d : ℕ) {v : ℤ}
    (hv : v.natAbs ≤ V) : Bounded V (Function.update σ d v) := by
  intro j
  rw [Function.update_apply]
  split_ifs
  · exact hv
  · exact h j

section rules
variable {V : ℕ} {σ : Regs} {Q : ℕ → Regs → Prop}

theorem r_seq {a b : Stmt}
    (h : Runs V a σ (fun k1 σ1 => Runs V b σ1 (fun k2 σ2 => Q (k1 + k2) σ2))) :
    Runs V (.seq a b) σ Q := by
  obtain ⟨k1, σ1, h1, k2, σ2, h2, hQ⟩ := h
  exact ⟨k1 + k2, σ2, .seq _ _ _ _ _ _ _ h1 h2, hQ⟩

theorem r_skip (h : Q 0 σ) : Runs V .skip σ Q := ⟨0, _, .skip σ, h⟩

theorem r_const {d : ℕ} {c : ℤ} (hv : c.natAbs ≤ V) (h : Q 1 (update σ d c)) :
    Runs V (.const d c) σ Q := ⟨1, _, .const d c σ hv, h⟩

theorem r_copy {d s : ℕ} (h : Q 1 (update σ d (σ s))) : Runs V (.copy d s) σ Q :=
  ⟨1, _, .copy d s σ, h⟩

theorem r_add {d a b : ℕ} (hv : (σ a + σ b).natAbs ≤ V) (h : Q 1 (update σ d (σ a + σ b))) :
    Runs V (.add d a b) σ Q := ⟨1, _, .add d a b σ hv, h⟩

theorem r_load {d a : ℕ} (h : Q 1 (update σ d (σ (σ a).toNat))) : Runs V (.load d a) σ Q :=
  ⟨1, _, .load d a σ, h⟩

theorem r_store {a s : ℕ} (h : Q 1 (update σ (σ a).toNat (σ s))) : Runs V (.store a s) σ Q :=
  ⟨1, _, .store a s σ, h⟩

end rules

/-- **While rule** with an invariant `I` and a potential `Φ` that pays for every iteration
(body cost plus the two jumps). Amortized loop bounds are expressed through `Φ`. -/
theorem r_while {V x y : ℕ} {body : Stmt} {σ : Regs} {Q : ℕ → Regs → Prop}
    (I : Regs → Prop) (Φ : Regs → ℕ) (h0 : I σ)
    (hstep : ∀ σ, I σ → σ x < σ y →
      Runs V body σ (fun k σ' => I σ' ∧ k + 2 + Φ σ' ≤ Φ σ))
    (hQ : ∀ k σ', I σ' → ¬ σ' x < σ' y → k + Φ σ' ≤ Φ σ + 1 → Q k σ') :
    Runs V (.whilelt x y body) σ Q := by
  have key : ∀ n σ, Φ σ = n → I σ → ∃ k σ', Exec V (.whilelt x y body) σ k σ' ∧
      I σ' ∧ ¬ σ' x < σ' y ∧ k + Φ σ' ≤ Φ σ + 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro σ hn hI
      by_cases hc : σ x < σ y
      · obtain ⟨k1, σ1, h1, hI1, hk1⟩ := hstep σ hI hc
        obtain ⟨k2, σ2, h2, hI2, hc2, hk2⟩ := ih (Φ σ1) (by omega) σ1 rfl hI1
        exact ⟨k1 + k2 + 2, σ2, .while_step _ _ _ _ _ _ _ _ hc h1 h2, hI2, hc2, by omega⟩
      · exact ⟨1, σ, .while_done _ _ _ _ hc, hI, hc, by omega⟩
  obtain ⟨k, σ', h1, h2, h3, h4⟩ := key _ σ rfl h0
  exact ⟨k, σ', h1, hQ k σ' h2 h3 h4⟩

/-! ### Rules for natural-number values -/

section natRules
variable {V : ℕ} {σ : Regs} {Q : ℕ → Regs → Prop}

end natRules

end MinDegST.RAM
end

section
set_option autoImplicit false

namespace MinDegST.RAM

open Function

theorem r_restore {V : ℕ} (O t : ℕ) (σ : Regs) (hO : 64 ≤ O) (ht : t ≤ 31) (h0 : σ 0 = O)
    (hV : O + 32 ≤ V) (Q : ℕ → Regs → Prop)
    (hQ : ∀ σ' : Regs, (∀ j, 1 ≤ j → j ≤ t → σ' j = σ (O + j)) →
      (∀ a, (a = 0 ∨ t < a) → σ' a = σ a) → Q (t * 3) σ') :
    Runs V (restore t) σ Q := by
  induction t generalizing Q with
  | zero => exact r_skip (hQ σ (fun j a b => by omega) (fun _ _ => rfl))
  | succ t ih =>
    refine r_seq (ih (by omega) _ ?_)
    intro σ1 h1 f1
    refine r_seq (r_const (by rw [Int.natAbs_natCast]; omega) ?_)
    have e1 : (update σ1 (t + 1) ((t + 1 : ℕ) : ℤ)) (t + 1)
        + (update σ1 (t + 1) ((t + 1 : ℕ) : ℤ)) 0 = ((O + (t + 1) : ℕ) : ℤ) := by
      rw [update_self, update_of_ne (by omega), f1 0 (Or.inl rfl), h0]; omega
    refine r_seq (r_add (by rw [e1, Int.natAbs_natCast]; omega) (r_load ?_))
    rw [e1, update_idem, update_self, Int.toNat_natCast, update_of_ne (by omega), update_idem]
    clear e1
    rw [show t * 3 + (1 + (1 + 1)) = (t + 1) * 3 by omega]
    refine hQ _ ?_ ?_
    · intro j hj1 hj
      rcases eq_or_ne j (t + 1) with rfl | h
      · rw [update_self]
        rw [update_of_ne (by omega)]
        exact f1 (O + (t + 1)) (Or.inr (by omega))
      · rw [update_of_ne h]
        exact h1 j hj1 (by omega)
    · intro a ha
      rw [update_of_ne (by omega)]
      exact f1 a (by omega)

set_option maxHeartbeats 800000 in
theorem chk_writeOut_spec {V : ℕ} (σ : Regs) (O c : ℕ) (h1 : σ 1 = O) (hc : σ O = c) (hO : 64 ≤ O)
    (hOc : c + 32 < O) (hb : Bounded V σ) (hV : O + c + 40 ≤ V) (Q : ℕ → Regs → Prop)
    (hQ : ∀ k, ∀ σ' : Regs, k ≤ 6 * c + 120 → σ' 0 = c →
      (∀ j, 1 ≤ j → j ≤ c → σ' j = σ (O + j)) → Q k σ') :
    Runs V writeOut σ Q := by
  unfold writeOut
  refine r_seq (r_const (by omega) (r_seq (r_load ?_)))
  have hl : (update σ 2 (32 : ℤ)) ((update σ 2 (32 : ℤ)) 1).toNat = (c : ℤ) := by
    rw [update_of_ne (by omega : (1 : ℕ) ≠ 2), h1, Int.toNat_natCast,
      update_of_ne (by omega), hc]
  rw [hl]
  clear hl
  refine r_seq (r_const (by omega) ?_)
  have e1 : (update (update (update σ 2 (32 : ℤ)) 3 (c : ℤ)) 4 1) 3 +
      (update (update (update σ 2 (32 : ℤ)) 3 (c : ℤ)) 4 1) 4 = ((c + 1 : ℕ) : ℤ) := by
    simp (disch := omega) only [update_self, update_of_ne]; omega
  refine r_seq (r_add (by rw [e1, Int.natAbs_natCast]; omega) ?_)
  rw [e1]
  clear e1
  obtain ⟨σ1, hσ1⟩ : ∃ τ : Regs, τ = update (update (update (update σ 2 (32 : ℤ)) 3 (c : ℤ)) 4 1)
      3 ((c + 1 : ℕ) : ℤ) := ⟨_, rfl⟩
  rw [← hσ1]
  have g1f : ∀ a, a ≠ 2 → a ≠ 3 → a ≠ 4 → σ1 a = σ a := by
    intro a a2 a3 a4
    rw [hσ1]; simp (disch := omega) only [update_of_ne]
  have b1 : Bounded V σ1 := by
    have v1 : (32 : ℤ).natAbs ≤ V := natAbs_le_of_nonneg (by omega) (by omega)
    have v2 : (c : ℤ).natAbs ≤ V := natAbs_le_of_nonneg (by omega) (by omega)
    have v3 : (1 : ℤ).natAbs ≤ V := natAbs_le_of_nonneg (by omega) (by omega)
    have v4 : ((c + 1 : ℕ) : ℤ).natAbs ≤ V := natAbs_le_of_nonneg (by omega) (by omega)
    have w1 := bounded_update hb 2 v1
    have w2 := bounded_update w1 3 v2
    have w3 := bounded_update w2 4 v3
    have w4 := bounded_update w3 3 v4
    rw [hσ1]
    exact w4
  refine r_seq (r_while (V := V) (σ := σ1)
    (I := fun τ => ∃ p : ℕ, 32 ≤ p ∧ (p ≤ c + 1 ∨ p = 32) ∧ τ 2 = p ∧ τ 3 = (c + 1 : ℕ) ∧
      τ 4 = 1 ∧ τ 1 = O ∧ Bounded V τ ∧ (∀ q, 32 ≤ q → q < p → τ q = σ (O + q)) ∧
      (∀ a, a ≠ 2 → a ≠ 5 → a ≠ 6 → (a < 32 ∨ p ≤ a) → τ a = σ1 a))
    (Φ := fun τ => (c + 1 - (τ 2).toNat) * 6) ?_ ?_ ?_)
  · refine ⟨32, le_rfl, Or.inr rfl, ?_, ?_, ?_, ?_, b1, fun q a b => by omega,
      fun a _ _ _ _ => rfl⟩
    · rw [hσ1]; simp (disch := omega) only [update_self, update_of_ne]; rfl
    · rw [hσ1, update_self]
    · rw [hσ1]; simp (disch := omega) only [update_self, update_of_ne]
    · rw [g1f 1 (by omega) (by omega) (by omega), h1]
  · rintro τ ⟨p, hp32, hpc, t2, t3, t4, t1, tb, tc, tf⟩ hlt
    have hpc' : p ≤ c := by rw [t2, t3] at hlt; omega
    have e2 : τ 1 + τ 2 = ((O + p : ℕ) : ℤ) := by rw [t1, t2]; omega
    refine r_seq (r_add (by rw [e2, Int.natAbs_natCast]; omega) (r_seq (r_load ?_)))
    rw [e2]
    clear e2
    have hsrc : τ (O + p) = σ (O + p) := by
      rw [tf _ (by omega) (by omega) (by omega) (by omega), g1f _ (by omega) (by omega) (by omega)]
    simp (disch := omega) only [update_self, Int.toNat_natCast, update_of_ne, hsrc]
    refine r_seq (r_store ?_)
    have ha : (update (update τ 5 ((O + p : ℕ) : ℤ)) 6 (σ (O + p))) 2 = (p : ℤ) := by
      simp (disch := omega) only [update_of_ne, t2]
    rw [ha, Int.toNat_natCast, update_self]
    clear ha
    have e3 : ∀ υ : Regs, υ 2 = p → υ 4 = 1 → υ 2 + υ 4 = ((p + 1 : ℕ) : ℤ) := by
      intro υ a b; rw [a, b]; omega
    have e4 := e3 (update (update (update τ 5 ((O + p : ℕ) : ℤ)) 6 (σ (O + p))) p (σ (O + p)))
      (by simp (disch := omega) only [update_of_ne, t2])
      (by simp (disch := omega) only [update_of_ne, t4])
    refine r_add (by rw [e4, Int.natAbs_natCast]; omega) ?_
    rw [e4]
    clear e4
    refine ⟨⟨p + 1, by omega, Or.inl (by omega), update_self .., ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · simp (disch := omega) only [update_of_ne, t3]
    · simp (disch := omega) only [update_of_ne, t4]
    · simp (disch := omega) only [update_of_ne, t1]
    · refine bounded_update (bounded_update (bounded_update (bounded_update tb _ (by omega)) _
        (hb _)) _ (hb _)) _ (by omega)
    · intro q hq hqp
      rcases Nat.lt_succ_iff_lt_or_eq.mp hqp with h | rfl
      · simp (disch := omega) only [update_of_ne]
        exact tc q hq h
      · rw [update_of_ne (by omega), update_self]
    · intro a a2 a5 a6 ha'
      simp (disch := omega) only [update_of_ne]
      exact tf a a2 a5 a6 (by omega)
    · rw [update_self]
      simp only [Int.toNat_natCast]
      omega
  · rintro k τ ⟨p, hp32, hpc, t2, t3, t4, t1, tb, tc, tf⟩ hnlt hk
    have hpc' : c + 1 ≤ p := by rw [t2, t3] at hnlt; omega
    have hΦ : (σ1 2).toNat = 32 := by
      rw [hσ1]; simp (disch := omega) only [update_self, update_of_ne]; rfl
    simp only [hΦ] at hk
    refine r_seq (r_copy ?_)
    rw [t1]
    refine r_seq (r_restore O 31 _ hO le_rfl (update_self ..) (by omega) _ ?_)
    intro τ' r1 rf
    refine r_load ?_
    have t'0 : τ' 0 = O := by rw [rf 0 (Or.inl rfl), update_self]
    have τO : ∀ j, j ≤ c ∨ j < 32 → τ (O + j) = σ (O + j) := by
      intro j hj
      rw [tf _ (by omega) (by omega) (by omega) (by omega),
        g1f _ (by omega) (by omega) (by omega)]
    have t'O : τ' O = (c : ℤ) := by
      rw [rf O (Or.inr (by omega)), update_of_ne (by omega)]
      have := τO 0 (by omega)
      simpa [hc] using this
    rw [t'0, Int.toNat_natCast, t'O]
    refine hQ _ _ (by omega) (update_self ..) ?_
    intro j hj1 hjc
    rw [update_of_ne (by omega)]
    by_cases hj : j ≤ 31
    · rw [r1 j hj1 hj, update_of_ne (by omega), τO j (by omega)]
    · rw [rf j (Or.inr (by omega)), update_of_ne (by omega), tc j (by omega) (by omega)]

/-! ## Packaging -/

end MinDegST.RAM
end

theorem solution : type_of% @MinDegST.RAM.chk_writeOut_spec := @MinDegST.RAM.chk_writeOut_spec
