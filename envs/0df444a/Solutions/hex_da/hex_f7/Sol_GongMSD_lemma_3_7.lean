-- Prove2me | solution 1 for GongMSD.lemma_3_7
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-11T06:11:13.855571+00:00
-- url     : https://prove2.me/submissions/4489dbe1-555b-421f-b2ed-2f0453cbd516

import Mathlib
import Definitions.hex_d7.hex_c7.Def_GongMSD_Constructions

set_option autoImplicit false

noncomputable section

open Matrix
open scoped BigOperators

namespace GongMSD

/-- Bitwise disjointness of two naturals. -/
def g37Disj (a b : ℕ) : Prop := ∀ t : ℕ, ¬ (Nat.testBit a t = true ∧ Nat.testBit b t = true)

theorem g37_disj_step (a b : ℕ) :
    g37Disj a b ↔ ¬ (a % 2 = 1 ∧ b % 2 = 1) ∧ g37Disj (a / 2) (b / 2) := by
  constructor
  · intro h
    refine ⟨fun hab => h 0 (by simp [Nat.testBit_zero, hab.1, hab.2]), fun t ht => h (t + 1) ?_⟩
    simpa [Nat.testBit_add_one] using ht
  · rintro ⟨h0, h⟩ t ht
    cases t with
    | zero => simp [Nat.testBit_zero] at ht; exact h0 ht
    | succ t => exact h t (by simpa [Nat.testBit_add_one] using ht)

theorem g37_choose_odd (a b : ℕ) : Odd (Nat.choose (a + b) a) ↔ g37Disj a b := by
  induction h : a + b using Nat.strong_induction_on generalizing a b with
  | _ N ih =>
    subst h
    by_cases h0 : a + b = 0
    · have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      subst ha hb
      simp [g37Disj]
    · have hl : Nat.choose (a + b) a % 2 =
          (Nat.choose ((a + b) % 2) (a % 2) * Nat.choose ((a + b) / 2) (a / 2)) % 2 :=
        Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 2) (n := a + b) (k := a)
      rw [g37_disj_step]
      rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
        rcases Nat.mod_two_eq_zero_or_one b with hb | hb
      · have e1 : (a + b) % 2 = 0 := by omega
        have e2 : (a + b) / 2 = a / 2 + b / 2 := by omega
        rw [e1, ha, e2] at hl
        simp only [Nat.choose_self, one_mul] at hl
        rw [Nat.odd_iff, hl, ← Nat.odd_iff, ih (a / 2 + b / 2) (by omega) (a / 2) (b / 2) rfl]
        simp [ha]
      · have e1 : (a + b) % 2 = 1 := by omega
        have e2 : (a + b) / 2 = a / 2 + b / 2 := by omega
        rw [e1, ha, e2] at hl
        simp only [Nat.choose_zero_right, one_mul] at hl
        rw [Nat.odd_iff, hl, ← Nat.odd_iff, ih (a / 2 + b / 2) (by omega) (a / 2) (b / 2) rfl]
        simp [ha]
      · have e1 : (a + b) % 2 = 1 := by omega
        have e2 : (a + b) / 2 = a / 2 + b / 2 := by omega
        rw [e1, ha, e2] at hl
        simp only [Nat.choose_self, one_mul] at hl
        rw [Nat.odd_iff, hl, ← Nat.odd_iff, ih (a / 2 + b / 2) (by omega) (a / 2) (b / 2) rfl]
        simp [hb]
      · have e1 : (a + b) % 2 = 0 := by omega
        rw [e1, ha] at hl
        simp only [Nat.choose_zero_succ, zero_mul] at hl
        rw [Nat.odd_iff, hl]
        simp [ha, hb]

theorem g37_disj_symm (a b : ℕ) : g37Disj a b ↔ g37Disj b a := by
  unfold g37Disj
  exact forall_congr' fun t => by rw [and_comm]

theorem g37_add_testBit (t : ℕ) : ∀ a b : ℕ, g37Disj a b →
    Nat.testBit (a + b) t = (Nat.testBit a t || Nat.testBit b t) := by
  induction t with
  | zero =>
    intro a b h
    have h0 := h 0
    simp only [Nat.testBit_zero] at h0 ⊢
    rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
      rcases Nat.mod_two_eq_zero_or_one b with hb | hb
    · have : (a + b) % 2 = 0 := by omega
      simp [ha, hb, this]
    · have : (a + b) % 2 = 1 := by omega
      simp [ha, hb, this]
    · have : (a + b) % 2 = 1 := by omega
      simp [ha, hb, this]
    · exact absurd (by simp [ha, hb]) h0
  | succ t ih =>
    intro a b h
    have hs := (g37_disj_step a b).1 h
    have e2 : (a + b) / 2 = a / 2 + b / 2 := by omega
    simp only [Nat.testBit_add_one]
    rw [e2]
    exact ih _ _ hs.2

theorem g37_disj_add (x a b : ℕ) (hab : g37Disj a b) :
    g37Disj x (a + b) ↔ g37Disj x a ∧ g37Disj x b := by
  unfold g37Disj
  simp only [g37_add_testBit _ a b hab, Bool.or_eq_true]
  constructor
  · intro h
    exact ⟨fun t ht => h t ⟨ht.1, Or.inl ht.2⟩, fun t ht => h t ⟨ht.1, Or.inr ht.2⟩⟩
  · rintro ⟨h1, h2⟩ t ⟨hx, hab' | hab'⟩
    · exact h1 t ⟨hx, hab'⟩
    · exact h2 t ⟨hx, hab'⟩

theorem g37_disj_zero (x : ℕ) : g37Disj x 0 := by
  intro t ht
  simp at ht

theorem g37_disj_sum {ι : Type*} [DecidableEq ι] (f : ι → ℕ) (s : Finset ι) :
    (∀ i ∈ s, ∀ j ∈ s, i ≠ j → g37Disj (f i) (f j)) →
      ∀ x, (g37Disj x (∑ i ∈ s, f i) ↔ ∀ i ∈ s, g37Disj x (f i)) := by
  induction s using Finset.induction_on with
  | empty => intro _ x; simp [g37_disj_zero]
  | insert a s ha ih =>
    intro hp x
    have hp' : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → g37Disj (f i) (f j) := fun i hi j hj hij =>
      hp i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
    have hda : g37Disj (f a) (∑ i ∈ s, f i) := by
      rw [ih hp' (f a)]
      intro i hi
      exact hp a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi)
        (fun h => ha (h ▸ hi))
    rw [Finset.sum_insert ha, g37_disj_add x _ _ hda, ih hp' x, Finset.forall_mem_insert]

theorem g37_multinomial_odd {ι : Type*} [DecidableEq ι] (f : ι → ℕ) (s : Finset ι) :
    Odd (Nat.multinomial s f) ↔ ∀ i ∈ s, ∀ j ∈ s, i ≠ j → g37Disj (f i) (f j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Nat.multinomial_insert ha, Nat.odd_mul, g37_choose_odd, ih]
    constructor
    · rintro ⟨hd, hp⟩ i hi j hj hij
      rw [Finset.mem_insert] at hi hj
      have hds := (g37_disj_sum f s hp (f a)).1 hd
      rcases hi with rfl | hi <;> rcases hj with rfl | hj
      · exact absurd rfl hij
      · exact hds j hj
      · exact (g37_disj_symm _ _).1 (hds i hi)
      · exact hp i hi j hj hij
    · intro hp
      have hp' : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → g37Disj (f i) (f j) := fun i hi j hj hij =>
        hp i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
      refine ⟨(g37_disj_sum f s hp' (f a)).2 fun i hi => ?_, hp'⟩
      exact hp a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi)
        (fun h => ha (h ▸ hi))

theorem g37_binWt_rec (n : ℕ) : binWt n = n % 2 + binWt (n / 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [binWt]
  · unfold binWt
    rw [Nat.digits_def' (by norm_num) hn, List.sum_cons]

theorem g37_binWt_add (N : ℕ) : ∀ a b : ℕ, a + b = N → g37Disj a b →
    binWt (a + b) = binWt a + binWt b := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro a b hN h
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      subst ha hb
      simp [binWt]
    · have hs := (g37_disj_step a b).1 h
      have e1 : (a + b) % 2 = a % 2 + b % 2 := by
        rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
          rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;> omega
      have e2 : (a + b) / 2 = a / 2 + b / 2 := by omega
      rw [g37_binWt_rec (a + b), g37_binWt_rec a, g37_binWt_rec b, e1, e2,
        ih (a / 2 + b / 2) (by omega) (a / 2) (b / 2) rfl hs.2]
      ring

theorem g37_binWt_pos (n : ℕ) : 0 < n → 1 ≤ binWt n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rw [g37_binWt_rec]
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · have := ih (n / 2) (by omega) (by omega)
      omega
    · omega

theorem g37_binWt_sum {ι : Type*} [DecidableEq ι] (f : ι → ℕ) (s : Finset ι) :
    (∀ i ∈ s, ∀ j ∈ s, i ≠ j → g37Disj (f i) (f j)) →
      binWt (∑ i ∈ s, f i) = ∑ i ∈ s, binWt (f i) := by
  induction s using Finset.induction_on with
  | empty => intro _; simp [binWt]
  | insert a s ha ih =>
    intro hp
    have hp' : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → g37Disj (f i) (f j) := fun i hi j hj hij =>
      hp i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
    have hda : g37Disj (f a) (∑ i ∈ s, f i) := by
      rw [g37_disj_sum f s hp' (f a)]
      intro i hi
      exact hp a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi)
        (fun h => ha (h ▸ hi))
    rw [Finset.sum_insert ha, Finset.sum_insert ha, g37_binWt_add _ _ _ rfl hda, ih hp']

theorem g37_main {m : ℕ} (e : Fin m → ℕ) :
    (Odd (Nat.multinomial Finset.univ e) ↔
        ∀ i j : Fin m, i ≠ j → ∀ t : ℕ, ¬ (Nat.testBit (e i) t = true ∧ Nat.testBit (e j) t = true)) ∧
      ((∀ i, 0 < e i) → binWt (∑ i, e i) < m → Even (Nat.multinomial Finset.univ e)) := by
  refine ⟨?_, ?_⟩
  · rw [g37_multinomial_odd]
    simp [g37Disj]
  · intro hpos hlt
    rw [← Nat.not_odd_iff_even]
    intro hodd
    have hp := (g37_multinomial_odd e Finset.univ).1 hodd
    rw [g37_binWt_sum e Finset.univ hp] at hlt
    have : (Finset.univ : Finset (Fin m)).card ≤ ∑ i, binWt (e i) := by
      rw [Finset.card_eq_sum_ones]
      exact Finset.sum_le_sum fun i _ => g37_binWt_pos _ (hpos i)
    simp at this
    omega

end GongMSD

open GongMSD in
theorem solution {m : ℕ} (e : Fin m → ℕ) :
    (Odd (Nat.multinomial Finset.univ e) ↔
        ∀ i j : Fin m, i ≠ j → ∀ t : ℕ, ¬ (Nat.testBit (e i) t = true ∧ Nat.testBit (e j) t = true)) ∧
      ((∀ i, 0 < e i) → binWt (∑ i, e i) < m → Even (Nat.multinomial Finset.univ e)) :=
  g37_main e
