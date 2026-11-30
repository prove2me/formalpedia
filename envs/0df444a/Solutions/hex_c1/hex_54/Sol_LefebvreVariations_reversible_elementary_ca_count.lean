-- Prove2me | solution 1 for LefebvreVariations.reversible_elementary_ca_count
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-28T17:42:13.471742+00:00
-- url     : https://prove2.me/submissions/8c0ede2e-a3b2-4326-a0ff-1e898b8d82bd

import Mathlib


namespace MirCA

abbrev Rule := (Fin 3 → Bool) → Bool

def G (f : Rule) (c : ℤ → Bool) (z : ℤ) : Bool :=
  f (fun i : Fin 3 => c (z + ((i : ℕ) : ℤ) - 1))

def mk8 (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) (v : Fin 3 → Bool) : Bool :=
  match v 0, v 1, v 2 with
  | false, false, false => b0
  | false, false, true => b1
  | false, true, false => b2
  | false, true, true => b3
  | true, false, false => b4
  | true, false, true => b5
  | true, true, false => b6
  | true, true, true => b7

theorem rule_eq (f : Rule) :
    f = mk8 (f ![false, false, false]) (f ![false, false, true]) (f ![false, true, false])
      (f ![false, true, true]) (f ![true, false, false]) (f ![true, false, true])
      (f ![true, true, false]) (f ![true, true, true]) := by
  funext v
  obtain ⟨a, b, c, rfl⟩ : ∃ a b c : Bool, v = ![a, b, c] :=
    ⟨v 0, v 1, v 2, by ext i; fin_cases i <;> rfl⟩
  cases a <;> cases b <;> cases c <;> rfl

def nb (m k : ℕ) : Fin 3 → Bool := ![m.testBit ((k + 5) % 6), m.testBit k, m.testBit ((k + 1) % 6)]

def check (f : Rule) (w : ℕ × ℕ) : Bool :=
  (List.range 6).any (fun k => w.1.testBit k != w.2.testBit k) &&
  (List.range 6).all (fun k => f (nb w.1 k) == f (nb w.2 k))

def per (m : ℕ) (z : ℤ) : Bool := m.testBit (z % 6).toNat

theorem G_per (f : Rule) (m : ℕ) (z : ℤ) : G f (per m) z = f (nb m (z % 6).toNat) := by
  unfold G
  congr 1
  funext i
  fin_cases i
  · simp only [per, nb]
    simp
    congr 1
    omega
  · simp only [per, nb]
    simp
  · simp only [per, nb]
    simp
    congr 1
    omega

theorem not_inj_of_check (f : Rule) (w : ℕ × ℕ) (h : check f w = true) :
    ¬ Function.Injective (G f) := by
  intro hinj
  simp only [check, Bool.and_eq_true, List.any_eq_true, List.all_eq_true, List.mem_range,
    bne_iff_ne, ne_eq, beq_iff_eq] at h
  obtain ⟨⟨k, hk, hne⟩, hall⟩ := h
  have hG : G f (per w.1) = G f (per w.2) := by
    funext z
    rw [G_per, G_per]
    exact hall _ (by omega)
  have := congrFun (hinj hG) (k : ℤ)
  apply hne
  simpa [per, Int.emod_eq_of_lt (by omega : (0 : ℤ) ≤ k) (by omega : (k : ℤ) < 6)] using this

def witList : List (ℕ × ℕ) := [(0, 1), (5, 7), (1, 3), (5, 7), (0, 3), (5, 17), (3, 7), (13, 14), (0, 1), (11, 15), (1, 5), (2, 3), (1, 3), (9, 11), (1, 3), (0, 0), (2, 3), (5, 7), (5, 7), (5, 7), (6, 7), (7, 11), (11, 16), (0, 1), (4, 5), (11, 15), (11, 15), (2, 3), (13, 19), (3, 5), (10, 17), (0, 1), (0, 1), (9, 15), (1, 3), (9, 11), (0, 3), (5, 16), (3, 7), (4, 5), (0, 1), (10, 17), (3, 7), (2, 3), (1, 3), (5, 16), (1, 3), (4, 5), (2, 3), (9, 13), (7, 16), (0, 0), (6, 7), (1, 5), (9, 18), (0, 1), (5, 6), (21, 22), (9, 13), (2, 3), (31, 32), (1, 5), (9, 18), (0, 1), (0, 1), (13, 15), (1, 5), (13, 15), (2, 3), (9, 13), (21, 22), (5, 6), (0, 1), (9, 18), (1, 5), (21, 42), (5, 7), (5, 7), (5, 7), (2, 3), (4, 5), (1, 3), (13, 15), (1, 3), (2, 3), (0, 0), (15, 16), (0, 1), (4, 5), (21, 42), (5, 16), (0, 3), (5, 7), (1, 3), (5, 7), (0, 1), (0, 1), (10, 17), (3, 5), (13, 19), (2, 3), (5, 16), (31, 32), (4, 5), (0, 1), (11, 16), (31, 33), (8, 11), (11, 13), (11, 13), (11, 13), (2, 3), (6, 7), (1, 3), (9, 11), (1, 3), (2, 3), (1, 5), (15, 16), (0, 1), (29, 43), (1, 13), (5, 17), (0, 3), (11, 13), (1, 3), (9, 11), (0, 1), (0, 1), (9, 11), (1, 3), (11, 13), (0, 3), (5, 17), (1, 13), (29, 43), (0, 1), (15, 16), (1, 5), (2, 3), (1, 3), (9, 11), (1, 3), (6, 7), (2, 3), (11, 13), (11, 13), (11, 13), (8, 11), (31, 33), (11, 16), (0, 1), (4, 5), (31, 32), (5, 16), (2, 3), (13, 19), (3, 5), (10, 17), (0, 1), (0, 1), (5, 7), (1, 3), (5, 7), (0, 3), (5, 16), (21, 42), (4, 5), (0, 1), (15, 16), (0, 0), (2, 3), (1, 3), (13, 15), (1, 3), (4, 5), (2, 3), (5, 7), (5, 7), (5, 7), (21, 42), (1, 5), (9, 18), (0, 1), (5, 6), (21, 22), (9, 13), (2, 3), (13, 15), (1, 5), (13, 15), (0, 1), (0, 1), (9, 18), (1, 5), (31, 32), (2, 3), (9, 13), (21, 22), (5, 6), (0, 1), (9, 18), (1, 5), (6, 7), (0, 0), (7, 16), (9, 13), (2, 3), (4, 5), (1, 3), (5, 16), (1, 3), (2, 3), (3, 7), (10, 17), (0, 1), (4, 5), (3, 7), (5, 16), (0, 3), (9, 11), (1, 3), (9, 15), (0, 1), (0, 1), (10, 17), (3, 5), (13, 19), (2, 3), (11, 15), (11, 15), (4, 5), (0, 1), (11, 16), (7, 11), (6, 7), (5, 7), (5, 7), (5, 7), (2, 3), (0, 0), (1, 3), (9, 11), (1, 3), (2, 3), (1, 5), (11, 15), (0, 1), (13, 14), (3, 7), (5, 17), (0, 3), (5, 7), (1, 3), (5, 7), (0, 1)]

def code (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : ℕ :=
  b0.toNat + 2 * b1.toNat + 4 * b2.toNat + 8 * b3.toNat + 16 * b4.toNat + 32 * b5.toNat +
    64 * b6.toNat + 128 * b7.toNat

def pat : Fin 6 → Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool
  | 0 => (false, false, false, false, true, true, true, true)
  | 1 => (true, true, true, true, false, false, false, false)
  | 2 => (false, false, true, true, false, false, true, true)
  | 3 => (true, true, false, false, true, true, false, false)
  | 4 => (false, true, false, true, false, true, false, true)
  | 5 => (true, false, true, false, true, false, true, false)

def g : Fin 6 → Rule
  | 0 => fun v => v 0
  | 1 => fun v => !v 0
  | 2 => fun v => v 1
  | 3 => fun v => !v 1
  | 4 => fun v => v 2
  | 5 => fun v => !v 2

def good (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : Bool :=
  (List.finRange 6).any (fun j => (b0, b1, b2, b3, b4, b5, b6, b7) == pat j) ||
    check (mk8 b0 b1 b2 b3 b4 b5 b6 b7) (witList.getD (code b0 b1 b2 b3 b4 b5 b6 b7) (0, 0))

theorem table_b : ∀ b0 b1 b2 b3 b4 b5 b6 b7 : Bool, good b0 b1 b2 b3 b4 b5 b6 b7 = true := by
  decide +kernel

theorem table (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) :
    (∃ j : Fin 6, (b0, b1, b2, b3, b4, b5, b6, b7) = pat j) ∨
    check (mk8 b0 b1 b2 b3 b4 b5 b6 b7) (witList.getD (code b0 b1 b2 b3 b4 b5 b6 b7) (0, 0)) = true := by
  have := table_b b0 b1 b2 b3 b4 b5 b6 b7
  simpa [good, List.any_eq_true] using this

theorem mk8_pat (j : Fin 6) :
    mk8 (pat j).1 (pat j).2.1 (pat j).2.2.1 (pat j).2.2.2.1 (pat j).2.2.2.2.1
      (pat j).2.2.2.2.2.1 (pat j).2.2.2.2.2.2.1 (pat j).2.2.2.2.2.2.2 = g j := by
  funext v
  obtain ⟨a, b, c, rfl⟩ : ∃ a b c : Bool, v = ![a, b, c] :=
    ⟨v 0, v 1, v 2, by ext i; fin_cases i <;> rfl⟩
  fin_cases j <;> cases a <;> cases b <;> cases c <;> rfl

theorem bij_shift (s : ℤ) (n : Bool) :
    Function.Bijective (fun (c : ℤ → Bool) (z : ℤ) => xor n (c (z + s))) := by
  rw [Function.bijective_iff_has_inverse]
  refine ⟨fun c z => xor n (c (z - s)), ?_, ?_⟩
  · intro c; funext z; simp
  · intro c; funext z; simp

theorem g_bij (j : Fin 6) : Function.Bijective (G (g j)) := by
  fin_cases j
  · convert bij_shift (-1) false using 1; funext c z; simp [G, g]; ring_nf
  · convert bij_shift (-1) true using 1; funext c z; simp [G, g]; ring_nf
  · convert bij_shift 0 false using 1; funext c z; simp [G, g]
  · convert bij_shift 0 true using 1; funext c z; simp [G, g]
  · convert bij_shift 1 false using 1; funext c z; simp [G, g]; ring_nf
  · convert bij_shift 1 true using 1; funext c z; simp [G, g]; ring_nf

theorem g_inj : Function.Injective g := by
  intro i j h
  have key : ∀ i : Fin 6, (g i ![false, false, false], g i ![true, false, false],
      g i ![false, true, false], g i ![false, false, true]) =
      ((pat i).1, (pat i).2.2.2.2.1, (pat i).2.2.1, (pat i).2.1) := by
    intro i; fin_cases i <;> rfl
  have h1 := key i
  rw [h] at h1
  rw [key j] at h1
  revert h1
  fin_cases i <;> fin_cases j <;> simp [pat]

theorem set_eq : {f : Rule | Function.Bijective (G f)} = Set.range g := by
  ext f
  simp only [Set.mem_ofPred_eq, Set.mem_range]
  constructor
  · intro hf
    rw [rule_eq f] at hf ⊢
    rcases table (f ![false, false, false]) (f ![false, false, true]) (f ![false, true, false])
      (f ![false, true, true]) (f ![true, false, false]) (f ![true, false, true])
      (f ![true, true, false]) (f ![true, true, true]) with ⟨j, hj⟩ | hc
    · refine ⟨j, ?_⟩
      rw [← mk8_pat, ← hj]
    · exact absurd hf.1 (not_inj_of_check _ _ hc)
  · rintro ⟨j, rfl⟩
    exact g_bij j

end MirCA

theorem solution :
    Set.ncard {f : (Fin 3 → Bool) → Bool |
      Function.Bijective (fun (c : ℤ → Bool) (z : ℤ) =>
        f (fun i : Fin 3 => c (z + ((i : ℕ) : ℤ) - 1)))} = 6 := by
  have := MirCA.set_eq
  unfold MirCA.G at this
  rw [this, Set.ncard_range_of_injective MirCA.g_inj]
  simp
