-- Prove2me | solution 1 for RadoSquare.rigidity
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-12-16T01:53:24.381174+00:00
-- url     : https://prove2.me/submissions/5b41ef26-2e1c-492f-b7ee-e3a1263e5603

import Mathlib

/- Alexander Richard Towell, The Perfect Square Law for Distinct-Variable Rado
Numbers, v3, Lemma 5, pp. 4–9, https://doi.org/10.5281/zenodo.20636185
(CC BY 4.0). Lean adaptation with substantial OpenAI Codex assistance. -/
namespace TowellSquare

def Free (b : ℕ) (c : ℕ → Bool) : Prop :=
  ¬ ∃ x y z : ℕ, x ∈ Set.Ico 1 (b ^ 2) ∧ y ∈ Set.Ico 1 (b ^ 2) ∧
    z ∈ Set.Ico 1 (b ^ 2) ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
    x + b * y = b * z ∧ c x = c y ∧ c y = c z

variable {b k : ℕ} {c : ℕ → Bool}

theorem edge (h : Free b c) (x y z : ℕ)
    (ok : 1 ≤ x ∧ x < b ^ 2 ∧ 1 ≤ y ∧ y < b ^ 2 ∧ 1 ≤ z ∧ z < b ^ 2 ∧
            x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ x + b * y = b * z) :
    ¬ (c x = c y ∧ c y = c z) := by
  obtain ⟨hx, hx', hy, hy', hz, hz', hxy, hxz, hyz, e⟩ := ok
  exact fun hk => h ⟨x, y, z, ⟨hx,hx'⟩, ⟨hy,hy'⟩, ⟨hz,hz'⟩, hxy,hxz,hyz,e,hk⟩

theorem eitherColor {A B : Bool} (d : A ≠ B) (v : Bool) :
    v = A ∨ v = B := by
  cases A <;> cases B <;> cases v <;> simp_all

theorem colored (h : Free b c) (x y z : ℕ)
    (ok : 1 ≤ x ∧ x < b ^ 2 ∧ 1 ≤ y ∧ y < b ^ 2 ∧ 1 ≤ z ∧ z < b ^ 2 ∧
            x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ x + b * y = b * z) :
    (c x = true ∨ c y = true ∨ c z = true) ∧
    (c x = false ∨ c y = false ∨ c z = false) := by
  have eq := edge h x y z ok
  revert eq
  generalize c x = X
  generalize c y = Y
  generalize c z = Z
  cases X <;> cases Y <;> cases Z <;> decide

theorem four (h : Free 4 c) : c 4 = c 8 ∧ c 8 = c 12 := by
  have e1 := colored h 4 1 2 (by decide)
  have e2 := colored h 12 1 4 (by decide)
  have e3 := colored h 12 2 5 (by decide)
  have e4 := colored h 4 5 6 (by decide)
  have e5 := colored h 12 6 9 (by decide)
  have e6 := colored h 4 9 10 (by decide)
  have e7 := colored h 8 10 12 (by decide)
  have e8 := colored h 8 1 3 (by decide)
  have e9 := colored h 4 2 3 (by decide)
  have e10 := colored h 12 4 7 (by decide)
  have e11 := colored h 8 7 9 (by decide)
  have e12 := colored h 4 11 12 (by decide)
  have e13 := colored h 8 11 13 (by decide)
  have e14 := colored h 4 12 13 (by decide)
  have e15 := colored h 12 3 6 (by decide)
  have e16 := colored h 8 5 7 (by decide)
  have e17 := colored h 8 4 6 (by decide)
  have e18 := colored h 8 2 4 (by decide)
  have e19 := colored h 8 3 5 (by decide)
  grind (splits := 100)

theorem five (h : Free 5 c) : c 5 = c 10 := by
  have e1 := colored h 5 1 2 (by decide)
  have e2 := colored h 10 2 4 (by decide)
  have e3 := colored h 5 3 4 (by decide)
  have e4 := colored h 15 1 4 (by decide)
  have e5 := colored h 20 1 5 (by decide)
  have e6 := colored h 15 3 6 (by decide)
  have e7 := colored h 20 3 7 (by decide)
  have e8 := colored h 5 6 7 (by decide)
  have e9 := colored h 10 1 3 (by decide)
  have e10 := colored h 5 2 3 (by decide)
  grind (splits := 100)

/-- Along a short interval, two successive distances cannot be excluded in
opposite colors. Both branches of the alternating argument use the same step. -/
theorem cascade (A B : Bool) (hk : 1 ≤ k)
    (ha : ∀ t : ℕ, 1 ≤ t → t + k ≤ 3 * k + 2 →
      c t = A → c (t + k) ≠ A)
    (hb : ∀ t : ℕ, 1 ≤ t → t + (k + 1) ≤ 3 * k + 2 →
      c t = B → c (t + (k + 1)) ≠ B) : A = B := by
  by_contra hd
  have exclude (s : ℕ) (hs : 1 ≤ s) (hs' : s ≤ k + 1) : c s ≠ B := by
    intro start
    have run : ∀ i : ℕ, i ≤ k + 1 → c (s + i) = B := by
      intro i
      induction i with
      | zero => intro _; exact start
      | succ i ih =>
        intro hi
        have q := hb (s + i) (by omega) (by omega) (ih (by omega))
        rcases eitherColor hd (c (s + i.succ)) with bad | good
        · have p := ha (s + i.succ) (by omega) (by omega) bad
          rw [show s + i.succ + k = s + i + (k + 1) by omega] at p
          exact ((eitherColor hd _).elim p q).elim
        · exact good
    exact hb s hs (by omega) start (run (k + 1) le_rfl)
  have col (s : ℕ) (hs : 1 ≤ s) (hs' : s ≤ k + 1) : c s = A :=
    (eitherColor hd _).resolve_right (exclude s hs hs')
  exact ha 1 le_rfl (by omega) (col 1 le_rfl (by omega)) (col _ (by omega) (by omega))

theorem distance (h : Free b c) (hi : 1 ≤ k) (hx : k * b < b ^ 2)
    (t : ℕ) (ht : 1 ≤ t)
    (hz : t + k < k * b) (eq : c t = c (k * b)) :
    c (t + k) ≠ c (k * b) := by
  intro ez
  apply edge h (k * b) t (t + k) _ ⟨eq.symm,eq.trans ez.symm⟩
  · exact ⟨by omega, hx, ht, by omega, by omega, by omega,
      by omega, by omega, by omega, by ring⟩

theorem adjacent (h : Free b c) (hb : 4 ≤ b) (hk : 1 ≤ k) (hkb : k + 1 < b) :
    c (k * b) = c ((k + 1) * b) := by
  by_cases reg : 3 * k + 2 < k * b
  · have hx : (k + 1) * b < b ^ 2 := by
      rw [sq]
      exact Nat.mul_lt_mul_of_pos_right hkb (by omega)
    have hy : k * b < (k + 1) * b := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    apply cascade (c (k * b)) (c ((k + 1) * b)) hk (c := c)
    · exact fun t ht hz => distance h hk (hy.trans hx) t ht (by omega)
    · exact fun t ht hz => distance h (by omega) hx t ht (by omega)
  · have lo : 4 * k ≤ k * b := by rw [Nat.mul_comm k b]; exact Nat.mul_le_mul_right k hb
    have kp : k = 1 ∨ k = 2 := by omega
    rcases kp with rfl | rfl
    · rw [one_mul] at reg
      have e : b = 4 ∨ b = 5 := by omega
      rcases e with rfl | rfl
      · exact (four h).1
      · exact five h
    · have e : b = 4 := by omega
      subst b
      exact (four h).2

theorem rigid (h : Free b c) (hb : 4 ≤ b) :
    (∀ i : ℕ, 1 ≤ i → i < b → c (i * b) = c b) ∧
    c 1 = (!(c b)) ∧ c (b + 1) = (!(c b)) := by
  have common : ∀ i : ℕ, 1 ≤ i → i < b → c (i * b) = c b := by
    intro i
    induction i with
    | zero => omega
    | succ i ih =>
      intro hi hi'
      by_cases hz : i = 0
      · subst i
        simp
      exact (adjacent h hb (by omega) hi').symm.trans (ih (by omega) (by omega))
  refine ⟨common, ?_⟩
  have hp : 0 < b := by omega
  have left : 2 * b < (b - 1) * b := Nat.mul_lt_mul_of_pos_right (by omega) hp
  have right : (b - 1) * b < b ^ 2 := by rw [sq];exact Nat.mul_lt_mul_of_pos_right (by omega) hp
  have last := common (b - 1) (by omega) (by omega)
  have block (t : ℕ) (ht : 1 ≤ t) (hz : t + (b - 1) ≤ 2 * b)
      (hc : c (t + (b - 1)) = c b) : c t = (!(c b)) := by
    have ne : c t ≠ c b := fun eq =>
      distance h (by omega) right t ht (by omega) (eq.trans last.symm) (hc.trans last.symm)
    revert ne
    cases c t <;> cases c b <;> decide
  constructor
  · apply block 1 le_rfl (by omega)
    rw [show 1 + (b - 1) = b by omega]
  · apply block (b + 1) (by omega) (by omega)
    rw [show b + 1 + (b - 1) = 2 * b by omega]
    exact common 2 (by omega) (by omega)

end TowellSquare

theorem solution (b : ℕ) (hb : 4 ≤ b) (c : ℕ → Bool)
    (h : ¬ ∃ x y z : ℕ, x ∈ Set.Ico 1 (b ^ 2) ∧ y ∈ Set.Ico 1 (b ^ 2) ∧
      z ∈ Set.Ico 1 (b ^ 2) ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      x + b * y = b * z ∧ c x = c y ∧ c y = c z) :
    (∀ i : ℕ, 1 ≤ i → i < b → c (i * b) = c b) ∧
    c 1 = (!(c b)) ∧ c (b + 1) = (!(c b)) := by
  exact TowellSquare.rigid h hb
