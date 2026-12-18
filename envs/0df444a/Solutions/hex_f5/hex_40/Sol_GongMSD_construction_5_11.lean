-- Prove2me | solution 1 for GongMSD.construction_5_11
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:34:53.531792+00:00
-- url     : https://prove2.me/submissions/fe818fa5-fcff-4593-95f3-e88099145ca7

import Mathlib
import Definitions.hex_d7.hex_c7.Def_GongMSD_Constructions

set_option autoImplicit false

noncomputable section

open Matrix
open scoped BigOperators

open GongMSD

namespace A19C511

abbrev F16 := BinField 4

theorem two16 : (2 : F16) = 0 := by
  have h11 : (1 : F16) + 1 = 0 := CharTwo.add_self_eq_zero 1
  rw [← h11]; norm_num

theorem zmod2_cases (b : ZMod 2) : b = 0 ∨ b = 1 := by revert b; decide

/-! ### A computable model of `F_16`: bit `i` is the coefficient of `α^i`, `α⁴ = α + 1` -/

def madd (a b : Fin 16) : Fin 16 := ⟨a.val ^^^ b.val, Nat.xor_lt_two_pow (n := 4) a.isLt b.isLt⟩

def mmul (a b : Fin 16) : Fin 16 :=
  ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
    ![0, 2, 4, 6, 8, 10, 12, 14, 3, 1, 7, 5, 11, 9, 15, 13],
    ![0, 3, 6, 5, 12, 15, 10, 9, 11, 8, 13, 14, 7, 4, 1, 2],
    ![0, 4, 8, 12, 3, 7, 11, 15, 6, 2, 14, 10, 5, 1, 13, 9],
    ![0, 5, 10, 15, 7, 2, 13, 8, 14, 11, 4, 1, 9, 12, 3, 6],
    ![0, 6, 12, 10, 11, 13, 7, 1, 5, 3, 9, 15, 14, 8, 2, 4],
    ![0, 7, 14, 9, 15, 8, 1, 6, 13, 10, 3, 4, 2, 5, 12, 11],
    ![0, 8, 3, 11, 6, 14, 5, 13, 12, 4, 15, 7, 10, 2, 9, 1],
    ![0, 9, 1, 8, 2, 11, 3, 10, 4, 13, 5, 12, 6, 15, 7, 14],
    ![0, 10, 7, 13, 14, 4, 9, 3, 15, 5, 8, 2, 1, 11, 6, 12],
    ![0, 11, 5, 14, 10, 1, 15, 4, 7, 12, 2, 9, 13, 6, 8, 3],
    ![0, 12, 11, 7, 5, 9, 14, 2, 10, 6, 1, 13, 15, 3, 4, 8],
    ![0, 13, 9, 4, 1, 12, 8, 5, 2, 15, 11, 6, 3, 14, 10, 7],
    ![0, 14, 15, 1, 13, 3, 2, 12, 9, 7, 6, 8, 4, 10, 11, 5],
    ![0, 15, 13, 2, 9, 6, 4, 11, 1, 14, 12, 3, 8, 7, 5, 10]] a b

def bitT (m : Fin 16) (i : Fin 4) : ZMod 2 :=
  ![![0, 0, 0, 0], ![1, 0, 0, 0], ![0, 1, 0, 0], ![1, 1, 0, 0], ![0, 0, 1, 0], ![1, 0, 1, 0],
    ![0, 1, 1, 0], ![1, 1, 1, 0], ![0, 0, 0, 1], ![1, 0, 0, 1], ![0, 1, 0, 1], ![1, 1, 0, 1],
    ![0, 0, 1, 1], ![1, 0, 1, 1], ![0, 1, 1, 1], ![1, 1, 1, 1]] m i

theorem bit_madd : ∀ a b : Fin 16, ∀ i : Fin 4, bitT (madd a b) i = bitT a i + bitT b i := by
  decide

def emb (α : F16) (m : Fin 16) : F16 := ∑ i : Fin 4, algebraMap (ZMod 2) F16 (bitT m i) * α ^ i.val

theorem emb_add (α : F16) (a b : Fin 16) : emb α (madd a b) = emb α a + emb α b := by
  simp only [emb, bit_madd, map_add, add_mul, Finset.sum_add_distrib]

theorem emb_zero (α : F16) : emb α 0 = 0 := by simp [emb, bitT, Fin.sum_univ_four]

theorem emb_one (α : F16) : emb α 1 = 1 := by simp [emb, bitT, Fin.sum_univ_four]

theorem emb_two (α : F16) : emb α 2 = α := by simp [emb, bitT, Fin.sum_univ_four]

theorem emb_ite (α : F16) (c : Prop) [Decidable c] (x : Fin 16) :
    emb α (if c then x else 0) = if c then emb α x else 0 := by
  split_ifs <;> simp [emb_zero]

def m2 (a : Fin 16) : Fin 16 := mmul a 2

theorem mmul_decomp : ∀ a b : Fin 16, mmul a b =
    madd (madd (madd (if bitT b 0 = 1 then a else 0) (if bitT b 1 = 1 then m2 a else 0))
      (if bitT b 2 = 1 then m2 (m2 a) else 0)) (if bitT b 3 = 1 then m2 (m2 (m2 a)) else 0) := by
  decide

section
variable (α : F16) (hα : α ^ 4 = α + 1)
include hα

theorem emb_m2 (a : Fin 16) : emb α (m2 a) = emb α a * α := by
  have h2 := two16
  fin_cases a <;> simp [emb, m2, mmul, bitT, Fin.sum_univ_four] <;> grind

theorem emb_mul (a b : Fin 16) : emb α (mmul a b) = emb α a * emb α b := by
  rw [mmul_decomp a b]
  simp only [emb_add, emb_ite, emb_m2 α hα]
  have hb : emb α b = ∑ i : Fin 4, algebraMap (ZMod 2) F16 (bitT b i) * α ^ i.val := rfl
  rw [hb, Fin.sum_univ_four]
  have key : ∀ (i : Fin 4) (x : F16), (if bitT b i = 1 then x else 0) =
      algebraMap (ZMod 2) F16 (bitT b i) * x := by
    intro i x
    rcases zmod2_cases (bitT b i) with h | h <;> simp [h]
  rw [key 0, key 1, key 2, key 3]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one]
  have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  rw [h3]
  ring

theorem emb_inj : Function.Injective (emb α) := by
  have hinv : ∀ m : Fin 16, m ≠ 0 → ∃ m', mmul m m' = 1 := by decide
  have hz : ∀ m : Fin 16, emb α m = 0 → m = 0 := by
    intro m hm
    by_contra hne
    obtain ⟨m', hm'⟩ := hinv m hne
    have := emb_mul α hα m m'
    rw [hm', emb_one, hm, zero_mul] at this
    exact one_ne_zero this
  intro a b h
  have hs : madd a b = 0 := by
    apply hz
    rw [emb_add, h, ← two_mul, two16, zero_mul]
  have : ∀ a b : Fin 16, madd a b = 0 → a = b := by decide
  exact this a b hs

theorem emb_bij : Function.Bijective (emb α) :=
  (Fintype.bijective_iff_injective_and_card _).mpr ⟨emb_inj α hα, by
    rw [Fintype.card_fin, Fintype.card_eq_nat_card, GaloisField.card 2 4 (by norm_num)]; norm_num⟩

end

def mpowN (x : Fin 16) : ℕ → Fin 16
  | 0 => 1
  | n + 1 => mmul (mpowN x n) x

theorem emb_pow (α : F16) (hα : α ^ 4 = α + 1) (x : Fin 16) (n : ℕ) :
    emb α (mpowN x n) = emb α x ^ n := by
  induction n with
  | zero => simp [mpowN, emb_one]
  | succ n ih => rw [mpowN, emb_mul α hα, ih, pow_succ]


/-! ### The 64 affine points of `y⁴ + y = x⁵` -/

def hp : Fin 64 → Fin 16 × Fin 16 :=
  ![(0, 0), (0, 1), (0, 6), (0, 7), (1, 2), (1, 3), (1, 4), (1, 5), (2, 10), (2, 11), (2, 12), (2, 13),
    (3, 10), (3, 11), (3, 12), (3, 13), (4, 8), (4, 9), (4, 14), (4, 15), (5, 8), (5, 9), (5, 14), (5, 15),
    (6, 8), (6, 9), (6, 14), (6, 15), (7, 10), (7, 11), (7, 12), (7, 13), (8, 2), (8, 3), (8, 4), (8, 5),
    (9, 8), (9, 9), (9, 14), (9, 15), (10, 2), (10, 3), (10, 4), (10, 5), (11, 10), (11, 11), (11, 12),
    (11, 13), (12, 2), (12, 3), (12, 4), (12, 5), (13, 10), (13, 11), (13, 12), (13, 13), (14, 8), (14, 9),
    (14, 14), (14, 15), (15, 2), (15, 3), (15, 4), (15, 5)]

def hermM (q : Fin 16 × Fin 16) : Prop := madd (mpowN q.2 4) q.2 = mpowN q.1 5

instance (q : Fin 16 × Fin 16) : Decidable (hermM q) := by unfold hermM; infer_instance

set_option maxRecDepth 100000 in
theorem hp_herm : ∀ k, hermM (hp k) := by decide +kernel

set_option maxRecDepth 100000 in
theorem hp_inj : Function.Injective hp := by decide +kernel

set_option maxRecDepth 100000 in
theorem hp_surj : ∀ q : Fin 16 × Fin 16, hermM q → ∃ k, hp k = q := by decide +kernel

abbrev HPt := {p : F16 × F16 // IsHermitian16 p}

section
variable (α : F16) (hα : α ^ 4 = α + 1)
include hα

theorem herm_iff (x y : Fin 16) : IsHermitian16 (emb α x, emb α y) ↔ hermM (x, y) := by
  unfold IsHermitian16 hermM
  simp only
  rw [← emb_pow α hα, ← emb_pow α hα, ← emb_add]
  exact (emb_inj α hα).eq_iff

def kF (k : Fin 64) : HPt :=
  ⟨(emb α (hp k).1, emb α (hp k).2), (herm_iff α hα _ _).mpr (hp_herm k)⟩

theorem kF_bij : Function.Bijective (kF α hα) := by
  constructor
  · intro k k' h
    apply hp_inj
    have h1 := congrArg (fun p : HPt => p.1.1) h
    have h2 := congrArg (fun p : HPt => p.1.2) h
    simp only [kF] at h1 h2
    exact Prod.ext (emb_inj α hα h1) (emb_inj α hα h2)
  · rintro ⟨⟨u, v⟩, huv⟩
    obtain ⟨x, rfl⟩ := (emb_bij α hα).2 u
    obtain ⟨y, rfl⟩ := (emb_bij α hα).2 v
    obtain ⟨k, hk⟩ := hp_surj (x, y) ((herm_iff α hα x y).mp huv)
    exact ⟨k, Subtype.ext (by simp [kF, hk])⟩

end

/-! ### The trace `F_16 → F_2` -/

theorem trace_formula (x : F16) : algebraMap (ZMod 2) F16 (tr x) = x + x ^ 2 + x ^ 4 + x ^ 8 := by
  unfold tr
  rw [FiniteField.algebraMap_trace_eq_sum_pow, GaloisField.finrank 2 (by norm_num : (4:ℕ) ≠ 0)]
  simp [Finset.sum_range_succ]

def trM (m : Fin 16) : Fin 16 := madd (madd m (mpowN m 2)) (madd (mpowN m 4) (mpowN m 8))

theorem trM_01 : ∀ m : Fin 16, trM m = 0 ∨ trM m = 1 := by decide

theorem tr_emb (α : F16) (hα : α ^ 4 = α + 1) (m : Fin 16) :
    tr (emb α m) = if trM m = 1 then 1 else 0 := by
  apply (algebraMap (ZMod 2) F16).injective
  rw [trace_formula]
  have : emb α (trM m) = emb α m + emb α m ^ 2 + emb α m ^ 4 + emb α m ^ 8 := by
    simp only [trM, emb_add, emb_pow α hα]; ring
  rw [← this]
  rcases trM_01 m with h | h
  · rw [h, if_neg (by decide), emb_zero, map_zero]
  · rw [h, if_pos rfl, emb_one, map_one]

/-! ### The rows of `mat510` on the model -/

def betaM : Fin 4 → Fin 16 := ![8, 15, 11, 13]

def cM (t : Fin 5) (q : Fin 16 × Fin 16) : Fin 16 := ![mmul q.1 q.2, mpowN q.1 3, 1, q.1, q.2] t

def rowM (a : Fin 20) (k : Fin 64) : ZMod 2 :=
  if trM (mmul (betaM ⟨a.val % 4, Nat.mod_lt _ (by norm_num)⟩) (cM ⟨a.val / 4, by omega⟩ (hp k))) = 1
  then 1 else 0

theorem mat510_kF (α : F16) (hα : α ^ 4 = α + 1) (a : Fin 20) (k : Fin 64) :
    mat510 α a (kF α hα k) = rowM a k := by
  have hβ : ∀ j : Fin 4, ![α ^ 3, α ^ 12, α ^ 7, α ^ 13] j = emb α (betaM j) := by
    have e : ∀ n : ℕ, α ^ n = emb α (mpowN 2 n) := fun n => by rw [emb_pow α hα, emb_two]
    intro j; fin_cases j
    · rw [e 3]; rfl
    · rw [e 12]; rfl
    · rw [e 7]; rfl
    · rw [e 13]; rfl
  have hc : ∀ t : Fin 5, ![(kF α hα k).1.1 * (kF α hα k).1.2, (kF α hα k).1.1 ^ 3, 1,
      (kF α hα k).1.1, (kF α hα k).1.2] t = emb α (cM t (hp k)) := by
    intro t; fin_cases t
    · simp [kF, cM, emb_mul α hα]
    · simp [kF, cM, emb_pow α hα]
    · simp [cM, emb_one]
    · simp [kF, cM]
    · simp [kF, cM]
  unfold mat510
  simp only
  rw [hβ, hc, ← emb_mul α hα, tr_emb α hα]
  rfl

/-! ### The lifted parity expansion -/

theorem lift_add (u v : ZMod 2) :
    liftBit 8 (u + v) = liftBit 8 u + liftBit 8 v - 2 * liftBit 8 u * liftBit 8 v := by
  unfold liftBit; revert u v; decide

theorem lift_mul (u v : ZMod 2) : liftBit 8 (u * v) = liftBit 8 u * liftBit 8 v := by
  unfold liftBit; revert u v; decide

theorem sum2_succ {n : ℕ} (F : Fin (n + 1) → Fin (n + 1) → ZMod 8) :
    ∑ a, ∑ b, (if a < b then F a b else 0) =
      ∑ a : Fin n, ∑ b : Fin n, (if a < b then F a.castSucc b.castSucc else 0) +
        ∑ a : Fin n, F a.castSucc (Fin.last n) := by
  simp only [Fin.sum_univ_castSucc, Fin.castSucc_lt_castSucc_iff, Fin.castSucc_lt_last, if_true,
    lt_irrefl, if_false, add_zero, Finset.sum_add_distrib]
  have h1 : ∀ b : Fin n, ¬ (Fin.last n < b.castSucc) := fun b => not_lt.mpr (Fin.castSucc_lt_last b).le
  simp only [h1, if_false, Finset.sum_const_zero, add_zero]

theorem sum3_succ {n : ℕ} (F : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → ZMod 8) :
    ∑ a, ∑ b, ∑ c, (if a < b ∧ b < c then F a b c else 0) =
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
          (if a < b ∧ b < c then F a.castSucc b.castSucc c.castSucc else 0) +
        ∑ a : Fin n, ∑ b : Fin n, (if a < b then F a.castSucc b.castSucc (Fin.last n) else 0) := by
  have h1 : ∀ b : Fin n, ¬ (Fin.last n < b.castSucc) := fun b => not_lt.mpr (Fin.castSucc_lt_last b).le
  simp only [Fin.sum_univ_castSucc, Fin.castSucc_lt_castSucc_iff, Fin.castSucc_lt_last, and_true,
    lt_irrefl, and_false, false_and, if_false, add_zero, h1, Finset.sum_const_zero,
    Finset.sum_add_distrib]

theorem lift_sum : ∀ (n : ℕ) (x : Fin n → ZMod 2),
    liftBit 8 (∑ a, x a) = ∑ a, liftBit 8 (x a) -
      2 * ∑ a, ∑ b, (if a < b then liftBit 8 (x a) * liftBit 8 (x b) else 0) +
      4 * ∑ a, ∑ b, ∑ c, (if a < b ∧ b < c then
        liftBit 8 (x a) * liftBit 8 (x b) * liftBit 8 (x c) else 0) := by
  intro n
  induction n with
  | zero => intro x; simp [liftBit]
  | succ n ih =>
    intro x
    have h8 : (8 : ZMod 8) = 0 := by decide
    rw [Fin.sum_univ_castSucc, lift_add, ih (fun a => x a.castSucc), Fin.sum_univ_castSucc,
      sum2_succ, sum3_succ]
    set y := liftBit 8 (x (Fin.last n))
    set T1 := ∑ a : Fin n, liftBit 8 (x a.castSucc)
    set T2 := ∑ a : Fin n, ∑ b : Fin n,
      (if a < b then liftBit 8 (x a.castSucc) * liftBit 8 (x b.castSucc) else 0)
    set T3 := ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, (if a < b ∧ b < c then
      liftBit 8 (x a.castSucc) * liftBit 8 (x b.castSucc) * liftBit 8 (x c.castSucc) else 0)
    have e1 : ∑ a : Fin n, liftBit 8 (x a.castSucc) * y = T1 * y := by rw [Finset.sum_mul]
    have e2 : ∑ a : Fin n, ∑ b : Fin n,
        (if a < b then liftBit 8 (x a.castSucc) * liftBit 8 (x b.castSucc) * y else 0) = T2 * y := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      split_ifs <;> ring
    rw [e1, e2]
    linear_combination (-T3 * y) * h8


/-! ### Row masks and weights -/

def rowMask : Fin 20 → ℕ :=
  ![776314349086073760, 7136579577094785360, 14265623094561975392, 17991025833348643472,
    18446726550242922480, 17361658038489968880, 17294086456172544240, 67554063128985840,
    18446744073709551615, 18446744073709551615, 18446744073709551615, 18446744073709551615,
    1085102596360827120, 17298062221247451120, 1085350949055099120, 1148435428713435120,
    11914935108187280810, 6509203005112997210, 7378697629483820646, 10851873455899842966]

def G (a : Fin 20) (k : Fin 64) : ZMod 2 := if (rowMask a).testBit k.val then 1 else 0

set_option maxRecDepth 100000 in
theorem rowM_eq : ∀ a k, rowM a k = G a k := by
  unfold rowM G; decide +kernel

def h1 : Fin 20 → ZMod 8 := ![4, 4, 2, 2, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def h2 : Fin 20 → Fin 20 → ZMod 8 :=
  ![![0, 5, 2, 2, 0, 0, 5, 2, 4, 4, 4, 4, 0, 2, 2, 0, 2, 2, 2, 2],
    ![0, 0, 2, 2, 0, 0, 2, 5, 4, 4, 4, 4, 2, 0, 0, 2, 2, 2, 2, 2],
    ![0, 0, 0, 7, 0, 0, 2, 7, 6, 6, 6, 6, 6, 0, 0, 6, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 7, 2, 6, 6, 6, 6, 0, 6, 6, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 2, 4, 4, 4, 4, 4, 0, 0, 4, 2, 2, 2, 2],
    ![0, 0, 0, 0, 0, 0, 0, 0, 4, 4, 4, 4, 0, 4, 4, 0, 2, 2, 2, 2],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

def act (a : Fin 20) : Prop := ¬ (a.val = 4 ∨ a.val = 5)

instance (a : Fin 20) : Decidable (act a) := by unfold act; infer_instance

def T6 : Finset (Fin 20 × Fin 20 × Fin 20) :=
  {(0, 2, 6), (0, 2, 7), (0, 3, 6), (1, 2, 7), (1, 3, 6), (1, 3, 7)}

set_option maxRecDepth 100000 in
theorem W1f : ∀ a : Fin 20, ∑ k : Fin 64, liftBit 8 (G a k) = 2 * h1 a := by
  unfold liftBit G; decide +kernel

set_option maxRecDepth 100000 in
theorem W2f : ∀ a b : Fin 20, a < b → act a → act b →
    -(2 * ∑ k : Fin 64, liftBit 8 (G a k) * liftBit 8 (G b k)) = 4 * h2 a b := by
  unfold liftBit G; decide +kernel

set_option maxRecDepth 100000 in
theorem W3f : ∀ a b c : Fin 20, a < b → b < c → act a → act b → act c →
    4 * ∑ k : Fin 64, liftBit 8 (G a k) * liftBit 8 (G b k) * liftBit 8 (G c k) =
      if (a, b, c) ∈ T6 then 4 else 0 := by
  unfold liftBit G; decide +kernel

theorem T6_sub : ∀ a b c : Fin 20, (a, b, c) ∈ T6 → a < b ∧ b < c ∧ act a ∧ act b ∧ act c := by
  decide


/-! ### The transversal `T` exponent -/

theorem lift_zero : liftBit 8 (0 : ZMod 2) = 0 := by unfold liftBit; decide

open Classical in
theorem texp (α : F16) (hα : α ^ 4 = α + 1) (zz : Fin 20 → ZMod 2) (hzz : ∀ a, ¬ act a → zz a = 0) :
    tExponent (fun _ => 1) (mat510 α) zz =
      2 * ∑ a : Fin 20, (if act a then h1 a else 0) * liftBit 8 (zz a) +
      4 * ∑ a : Fin 20, ∑ b : Fin 20, (if a < b ∧ act a ∧ act b then h2 a b else 0) *
        liftBit 8 (zz a) * liftBit 8 (zz b) +
      4 * ∑ a : Fin 20, ∑ b : Fin 20, ∑ c : Fin 20,
        (if (a, b, c) ∈ T6 then liftBit 8 (zz a * zz b * zz c) else 0) := by
  have hL : ∀ a, ¬ act a → liftBit 8 (zz a) = 0 := fun a ha => by rw [hzz a ha, lift_zero]
  unfold tExponent
  simp only [one_mul]
  rw [← (kF_bij α hα).sum_comp]
  simp only [mat510_kF, rowM_eq]
  simp only [lift_sum 20, lift_mul]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hA : ∑ k : Fin 64, ∑ a : Fin 20, liftBit 8 (zz a) * liftBit 8 (G a k) =
      2 * ∑ a : Fin 20, (if act a then h1 a else 0) * liftBit 8 (zz a) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.mul_sum, W1f a]
    by_cases ha : act a
    · rw [if_pos ha]; ring
    · rw [if_neg ha, hL a ha]; ring
  have hB : ∑ k : Fin 64, 2 * ∑ a : Fin 20, ∑ b : Fin 20,
      (if a < b then liftBit 8 (zz a) * liftBit 8 (G a k) *
        (liftBit 8 (zz b) * liftBit 8 (G b k)) else 0) =
      -(4 * ∑ a : Fin 20, ∑ b : Fin 20, (if a < b ∧ act a ∧ act b then h2 a b else 0) *
        liftBit 8 (zz a) * liftBit 8 (zz b)) := by
    simp only [Finset.mul_sum, ← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hab : a < b
    · by_cases hact : act a ∧ act b
      · have hc : a < b ∧ act a ∧ act b := ⟨hab, hact⟩
        rw [if_pos hc]
        simp only [if_pos hab]
        have := W2f a b hab hact.1 hact.2
        calc ∑ k : Fin 64, 2 * (liftBit 8 (zz a) * liftBit 8 (G a k) *
              (liftBit 8 (zz b) * liftBit 8 (G b k)))
            = liftBit 8 (zz a) * liftBit 8 (zz b) *
                (2 * ∑ k : Fin 64, liftBit 8 (G a k) * liftBit 8 (G b k)) := by
              rw [Finset.mul_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun k _ => by ring
          _ = -(4 * (h2 a b * liftBit 8 (zz a) * liftBit 8 (zz b))) := by
              rw [← neg_neg (2 * ∑ k : Fin 64, liftBit 8 (G a k) * liftBit 8 (G b k)), this]; ring
      · rw [if_neg (fun h => hact h.2)]
        simp only [if_pos hab]
        have h0 : liftBit 8 (zz a) * liftBit 8 (zz b) = 0 := by
          by_cases ha : act a
          · rw [hL b (fun hb => hact ⟨ha, hb⟩), mul_zero]
          · rw [hL a ha, zero_mul]
        calc ∑ k : Fin 64, 2 * (liftBit 8 (zz a) * liftBit 8 (G a k) *
              (liftBit 8 (zz b) * liftBit 8 (G b k)))
            = ∑ k : Fin 64, 2 * (liftBit 8 (zz a) * liftBit 8 (zz b)) *
                (liftBit 8 (G a k) * liftBit 8 (G b k)) :=
              Finset.sum_congr rfl fun k _ => by ring
          _ = -(4 * (0 * liftBit 8 (zz a) * liftBit 8 (zz b))) := by
              rw [h0]; simp
    · simp only [hab, if_false, mul_zero, Finset.sum_const_zero, false_and]
      simp
  have hC : ∑ k : Fin 64, 4 * ∑ a : Fin 20, ∑ b : Fin 20, ∑ c : Fin 20,
      (if a < b ∧ b < c then liftBit 8 (zz a) * liftBit 8 (G a k) *
        (liftBit 8 (zz b) * liftBit 8 (G b k)) *
          (liftBit 8 (zz c) * liftBit 8 (G c k)) else 0) =
      4 * ∑ a : Fin 20, ∑ b : Fin 20, ∑ c : Fin 20,
        (if (a, b, c) ∈ T6 then liftBit 8 (zz a * zz b * zz c) else 0) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hsplit : ∑ k : Fin 64, 4 * (if a < b ∧ b < c then liftBit 8 (zz a) * liftBit 8 (G a k) *
        (liftBit 8 (zz b) * liftBit 8 (G b k)) * (liftBit 8 (zz c) * liftBit 8 (G c k)) else 0) =
        if a < b ∧ b < c then liftBit 8 (zz a) * liftBit 8 (zz b) * liftBit 8 (zz c) *
          (4 * ∑ k : Fin 64, liftBit 8 (G a k) * liftBit 8 (G b k) * liftBit 8 (G c k)) else 0 := by
      split_ifs
      · rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
      · simp
    rw [hsplit]
    by_cases habc : a < b ∧ b < c
    · rw [if_pos habc]
      by_cases hact : act a ∧ act b ∧ act c
      · rw [W3f a b c habc.1 habc.2 hact.1 hact.2.1 hact.2.2]
        split_ifs <;> simp [lift_mul] <;> ring
      · have h0 : liftBit 8 (zz a) * liftBit 8 (zz b) * liftBit 8 (zz c) = 0 := by
          by_cases ha : act a
          · by_cases hb : act b
            · rw [hL c (fun hc => hact ⟨ha, hb, hc⟩), mul_zero]
            · rw [hL b hb, mul_zero, zero_mul]
          · rw [hL a ha, zero_mul, zero_mul]
        rw [h0, zero_mul, if_neg]
        · simp
        · intro hT; obtain ⟨-, -, h1', h2', h3'⟩ := T6_sub a b c hT; exact hact ⟨h1', h2', h3'⟩
    · rw [if_neg habc, if_neg]
      · simp
      · intro hT; obtain ⟨h1', h2', -⟩ := T6_sub a b c hT; exact habc ⟨h1', h2'⟩
  rw [hA, hB, hC]; simp only [lift_mul]; ring

/-! ### The logical exponent: the `F_4` trace of `z₁z₂z₃` -/

theorem two4 : (2 : BinField 2) = 0 := by
  have h11 : (1 : BinField 2) + 1 = 0 := CharTwo.add_self_eq_zero 1
  rw [← h11]; norm_num

theorem trace_formula4 (x : BinField 2) : algebraMap (ZMod 2) (BinField 2) (tr x) = x + x ^ 2 := by
  unfold tr
  rw [FiniteField.algebraMap_trace_eq_sum_pow, GaloisField.finrank 2 (by norm_num : (2:ℕ) ≠ 0)]
  simp [Finset.sum_range_succ]

theorem tr4_add (x y : BinField 2) : tr (x + y) = tr x + tr y := by
  unfold tr; exact map_add _ x y

theorem tr4_smul (c : ZMod 2) (x : BinField 2) :
    tr (algebraMap (ZMod 2) (BinField 2) c * x) = c * tr x := by
  unfold tr; rw [← Algebra.smul_def, map_smul, smul_eq_mul]

theorem trace_v (ω : BinField 2) (hω : ω ^ 2 = ω + 1) (z : Fin 20 → ZMod 2) :
    tr (bitsVal ![ω, ω ^ 2] ![z 1, z 0] * bitsVal ![ω, ω ^ 2] ![z 2, z 3] *
        bitsVal ![ω, ω ^ 2] ![z 6, z 7]) =
      z 0 * z 2 * z 6 + z 0 * z 2 * z 7 + z 0 * z 3 * z 6 + z 1 * z 2 * z 7 + z 1 * z 3 * z 6 +
        z 1 * z 3 * z 7 := by
  have h2 := two4
  have hω3 : ω ^ 3 = 1 := by linear_combination (ω + 1) * hω + ω * h2
  have hexp : bitsVal ![ω, ω ^ 2] ![z 1, z 0] * bitsVal ![ω, ω ^ 2] ![z 2, z 3] *
        bitsVal ![ω, ω ^ 2] ![z 6, z 7] =
      algebraMap (ZMod 2) (BinField 2) (z 1 * z 2 * z 6 + z 0 * z 3 * z 7) * 1 +
      algebraMap (ZMod 2) (BinField 2) (z 1 * z 2 * z 7 + z 1 * z 3 * z 6 + z 0 * z 2 * z 6) * ω +
      algebraMap (ZMod 2) (BinField 2) (z 1 * z 3 * z 7 + z 0 * z 2 * z 7 + z 0 * z 3 * z 6) * ω ^ 2 := by
    simp only [bitsVal, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, map_add, map_mul]
    set A0 := algebraMap (ZMod 2) (BinField 2) (z 0)
    set A1 := algebraMap (ZMod 2) (BinField 2) (z 1)
    set A2 := algebraMap (ZMod 2) (BinField 2) (z 2)
    set A3 := algebraMap (ZMod 2) (BinField 2) (z 3)
    set A6 := algebraMap (ZMod 2) (BinField 2) (z 6)
    set A7 := algebraMap (ZMod 2) (BinField 2) (z 7)
    linear_combination (A1 * A2 * A6 + (A1 * A2 * A7 + A1 * A3 * A6 + A0 * A2 * A6) * ω +
      (A1 * A3 * A7 + A0 * A2 * A7 + A0 * A3 * A6) * ω ^ 2 + A0 * A3 * A7 * (ω ^ 3 + 1)) * hω3
  have t1 : tr (1 : BinField 2) = 0 := by
    apply (algebraMap (ZMod 2) (BinField 2)).injective
    rw [trace_formula4, map_zero]; linear_combination h2
  have tω : tr ω = 1 := by
    apply (algebraMap (ZMod 2) (BinField 2)).injective
    rw [trace_formula4, map_one]; linear_combination hω + ω * h2
  have tω2 : tr (ω ^ 2) = 1 := by
    apply (algebraMap (ZMod 2) (BinField 2)).injective
    rw [trace_formula4, map_one]
    linear_combination hω + ω * h2 + ω * hω3
  rw [hexp, tr4_add, tr4_add, tr4_smul, tr4_smul, tr4_smul, t1, tω, tω2]
  ring


theorem four_lift_add (u w : ZMod 2) : 4 * liftBit 8 (u + w) = 4 * liftBit 8 u + 4 * liftBit 8 w := by
  unfold liftBit; revert u w; decide

open Classical in
theorem part1 (α : F16) (hα : α ^ 4 = α + 1) (ω : BinField 2) (hω : ω ^ 2 = ω + 1) :
    ImplementsUpToClifford 8
      (fun z => tExponent (fun _ => 1) (mat510 α) (fun a => if a.val = 4 ∨ a.val = 5 then 0 else z a))
      (fun z =>
        let v : Fin 3 → BinField 2 := ![bitsVal ![ω, ω ^ 2] ![z 1, z 0], bitsVal ![ω, ω ^ 2] ![z 2, z 3],
          bitsVal ![ω, ω ^ 2] ![z 6, z 7]]
        4 * liftBit 8 (tr (v 0 * v 1 * v 2))) := by
  refine ⟨0, fun j => if act j then h1 j else 0,
    fun j l => if j < l ∧ act j ∧ act l then h2 j l else 0, fun z => ?_⟩
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  set zz : Fin 20 → ZMod 2 := fun a => if a.val = 4 ∨ a.val = 5 then 0 else z a with hzzdef
  have hzz : ∀ a, ¬ act a → zz a = 0 := by
    intro a ha
    unfold act at ha
    simp only [hzzdef, if_pos (not_not.mp ha)]
  have hza : ∀ a, act a → zz a = z a := by
    intro a ha
    unfold act at ha
    simp only [hzzdef, if_neg ha]
  rw [texp α hα zz hzz, trace_v ω hω z]
  have hz1 : ∀ a, (if act a then h1 a else 0) * liftBit 8 (zz a) =
      (if act a then h1 a else 0) * liftBit 8 (z a) := by
    intro a
    by_cases ha : act a
    · rw [hza a ha]
    · simp [ha]
  have hz2 : ∀ a b, (if a < b ∧ act a ∧ act b then h2 a b else 0) * liftBit 8 (zz a) * liftBit 8 (zz b) =
      (if a < b ∧ act a ∧ act b then h2 a b else 0) * liftBit 8 (z a) * liftBit 8 (z b) := by
    intro a b
    by_cases h : a < b ∧ act a ∧ act b
    · rw [hza a h.2.1, hza b h.2.2]
    · simp [h]
  have hz3 : ∀ a b c, (if (a, b, c) ∈ T6 then liftBit 8 (zz a * zz b * zz c) else 0) =
      (if (a, b, c) ∈ T6 then liftBit 8 (z a * z b * z c) else 0) := by
    intro a b c
    by_cases h : (a, b, c) ∈ T6
    · obtain ⟨-, -, ha, hb, hc⟩ := T6_sub a b c h
      rw [hza a ha, hza b hb, hza c hc]
    · simp [h]
  simp only [hz1, hz2, hz3]
  have hsum : ∀ f : Fin 20 × Fin 20 × Fin 20 → ZMod 8,
      ∑ a : Fin 20, ∑ b : Fin 20, ∑ c : Fin 20, (if (a, b, c) ∈ T6 then f (a, b, c) else 0) =
        ∑ t ∈ T6, f t := by
    intro f
    have : ∑ a : Fin 20, ∑ b : Fin 20, ∑ c : Fin 20, (if (a, b, c) ∈ T6 then f (a, b, c) else 0) =
        ∑ t : Fin 20 × Fin 20 × Fin 20, (if t ∈ T6 then f t else 0) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Fintype.sum_prod_type]
    rw [this, Finset.sum_ite_mem, Finset.univ_inter]
  rw [hsum (fun t => liftBit 8 (z t.1 * z t.2.1 * z t.2.2))]
  simp only [T6]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  simp only [four_lift_add]
  have e2 : ((8 / 4 : ℕ) : ZMod 8) = 2 := by decide
  have e4 : ((8 / 2 : ℕ) : ZMod 8) = 4 := by decide
  rw [e2, e4]
  ring

/-! ### Z-distance -/

theorem orth_span {F : Type*} [Field F] {ι : Type*} [Fintype ι] (v : ι → F) (S : Set (ι → F)) :
    IsOrthTo v (Submodule.span F S) ↔ ∀ w ∈ S, v ⬝ᵥ w = 0 := by
  constructor
  · intro h w hw; exact h w (Submodule.subset_span hw)
  · intro h w hw
    induction hw using Submodule.span_induction with
    | mem x hx => exact h x hx
    | zero => simp
    | add x y _ _ hx hy => rw [dotProduct_add, hx, hy, add_zero]
    | smul a x _ hx => rw [dotProduct_smul, hx, smul_zero]

theorem tr16_smul (c : ZMod 2) (x : F16) : tr (algebraMap (ZMod 2) F16 c * x) = c * tr x := by
  unfold tr; rw [← Algebra.smul_def, map_smul, smul_eq_mul]

theorem tr16_sum {ι : Type*} (s : Finset ι) (f : ι → F16) : tr (∑ i ∈ s, f i) = ∑ i ∈ s, tr (f i) := by
  unfold tr; exact map_sum _ f s

def βE (α : F16) : Fin 4 → F16 := ![α ^ 3, α ^ 12, α ^ 7, α ^ 13]

theorem βE_emb (α : F16) (hα : α ^ 4 = α + 1) (j : Fin 4) : βE α j = emb α (betaM j) := by
  have e : ∀ n : ℕ, α ^ n = emb α (mpowN 2 n) := fun n => by rw [emb_pow α hα, emb_two]
  fin_cases j
  · simp only [βE]; rw [e 3]; rfl
  · simp only [βE]; rw [e 12]; rfl
  · simp only [βE]; rw [e 7]; rfl
  · simp only [βE]; rw [e 13]; rfl

theorem nondeg_model : ∀ m : Fin 16, (∀ j : Fin 4, trM (mmul (betaM j) m) ≠ 1) → m = 0 := by decide

theorem nondeg (α : F16) (hα : α ^ 4 = α + 1) (u : F16) (h : ∀ j : Fin 4, tr (βE α j * u) = 0) :
    u = 0 := by
  obtain ⟨m, rfl⟩ := (emb_bij α hα).2 u
  have : m = 0 := by
    apply nondeg_model
    intro j hj
    have := h j
    rw [βE_emb α hα, ← emb_mul α hα, tr_emb α hα, if_pos hj] at this
    exact one_ne_zero this
  rw [this, emb_zero]

theorem stab_row (α : F16) (p : HPt) (t : Fin 3) (j : Fin 4) :
    mat510 α ⟨4 * (t.val + 2) + j.val, by omega⟩ p =
      tr (βE α j * ![1, p.1.1, p.1.2] t) := by
  unfold mat510 βE
  simp only
  fin_cases t <;> fin_cases j <;> rfl

open Classical in
theorem low (α : F16) (hα : α ^ 4 = α + 1) (v : HPt → ZMod 2)
    (hS : IsOrthTo v (stabSpace (mat510 α) 8)) (hL : ¬ IsOrthTo v (rowSpace (mat510 α))) :
    4 ≤ hammingNorm v := by
  have hS' : ∀ t : Fin 3, ∑ p, algebraMap (ZMod 2) F16 (v p) * ![1, p.1.1, p.1.2] t = 0 := by
    intro t
    apply nondeg α hα
    intro j
    have := hS (mat510 α ⟨4 * (t.val + 2) + j.val, by omega⟩)
      (Submodule.subset_span ⟨_, by simp; omega, rfl⟩)
    unfold dotProduct at this
    simp only [stab_row] at this
    rw [Finset.mul_sum, tr16_sum]
    rw [← this]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [mul_left_comm, tr16_smul]
  have h1 : ∑ p, v p = 0 := by
    have := hS' 0
    simp only [Matrix.cons_val_zero, mul_one, ← map_sum] at this
    exact (algebraMap (ZMod 2) F16).injective (by rw [this, map_zero])
  have hx := hS' 1
  have hy := hS' 2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at hx hy
  by_contra hlt
  push Not at hlt
  set s := Finset.univ.filter (fun p => v p ≠ 0) with hs
  have hcard : s.card ≤ 3 := by
    have : hammingNorm v = s.card := by rw [hammingNorm]
    omega
  have hv1 : ∀ p, v p ≠ 0 → v p = 1 := fun p hp => by
    rcases zmod2_cases (v p) with h | h
    · exact absurd h hp
    · exact h
  have hsum : ∀ {M : Type} [AddCommMonoid M] (f : HPt → ZMod 2 → M), (∀ p, f p 0 = 0) →
      ∑ p, f p (v p) = ∑ p ∈ s, f p 1 := by
    intro M _ f hf
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p => v p ≠ 0)]
    have e1 : ∑ p ∈ Finset.univ.filter (fun p => ¬ v p ≠ 0), f p (v p) = 0 :=
      Finset.sum_eq_zero fun p hp => by
        simp only [Finset.mem_filter, not_not] at hp; rw [hp.2, hf]
    rw [e1, add_zero]
    refine Finset.sum_congr rfl fun p hp => ?_
    simp only [hs, Finset.mem_filter] at hp
    rw [hv1 p hp.2]
  have hv0 : v = 0 := by
    interval_cases hc : s.card
    · funext p
      simp only [Pi.zero_apply]
      by_contra hp
      have : p ∈ s := by simp only [hs, Finset.mem_filter, Finset.mem_univ, true_and]; exact hp
      rw [Finset.card_eq_zero.mp hc] at this; simp at this
    · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hc
      have := hsum (fun _ b => b) (fun _ => rfl)
      rw [h1, hp, Finset.sum_singleton] at this
      exact absurd this.symm one_ne_zero
    · obtain ⟨p, q, hpq, hpq'⟩ := Finset.card_eq_two.mp hc
      exfalso; apply hpq
      have ex := hsum (fun p b => algebraMap (ZMod 2) F16 b * p.1.1) (fun p => by simp)
      have ey := hsum (fun p b => algebraMap (ZMod 2) F16 b * p.1.2) (fun p => by simp)
      rw [hx, hpq', Finset.sum_pair hpq] at ex
      rw [hy, hpq', Finset.sum_pair hpq] at ey
      simp only [map_one, one_mul] at ex ey
      have e : ∀ a b : F16, 0 = a + b → a = b := by
        intro a b h
        have h2 := two16
        linear_combination (-1 : F16) * h + (-b) * h2
      exact Subtype.ext (Prod.ext (e _ _ ex) (e _ _ ey))
    · obtain ⟨p, q, r, hpq, hpr, hqr, hpqr⟩ := Finset.card_eq_three.mp hc
      have := hsum (fun _ b => b) (fun _ => rfl)
      rw [h1, hpqr, Finset.sum_insert (by simp [hpq, hpr]), Finset.sum_pair hqr] at this
      exact absurd this (by decide)
  apply hL
  rw [hv0]; intro w _; simp


def Sw : Finset (Fin 64) := {0, 1, 4, 5}

set_option maxRecDepth 100000 in
theorem witness_model : ∀ a : Fin 20,
    ∑ k : Fin 64, (if k ∈ Sw then (1 : ZMod 2) else 0) * G a k =
      ![1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] a := by
  unfold G; decide +kernel

open Classical in
theorem zdist (α : F16) (hα : α ^ 4 = α + 1) : zDistance (mat510 α) 8 = 4 := by
  unfold zDistance zDistanceOf
  let e := Equiv.ofBijective _ (kF_bij α hα)
  let v0 : HPt → ZMod 2 := fun p => if e.symm p ∈ Sw then 1 else 0
  have hdot : ∀ a : Fin 20, v0 ⬝ᵥ mat510 α a =
      ![1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] a := by
    intro a
    unfold dotProduct
    rw [← (kF_bij α hα).sum_comp (fun p => v0 p * mat510 α a p)]
    have hs : ∀ k, e.symm (kF α hα k) = k := fun k => e.symm_apply_apply k
    simp only [v0, hs, mat510_kF, rowM_eq]
    exact witness_model a
  apply le_antisymm
  · refine iInf_le_of_le v0 (iInf_le_of_le ?_ (iInf_le_of_le ?_ ?_))
    · unfold stabSpace; rw [orth_span]; rintro _ ⟨a, ha, rfl⟩
      rw [hdot]
      fin_cases a <;> simp at ha ⊢
    · intro h
      have := h (mat510 α 0) (Submodule.subset_span ⟨0, rfl⟩)
      rw [hdot] at this
      simp at this
    · have hsub : (Finset.univ.filter fun p => v0 p ≠ 0) ⊆ Sw.image (kF α hα) := by
        intro p hp
        have hp' : v0 p ≠ 0 := by simpa using hp
        rw [Finset.mem_image]
        refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
        by_contra hc
        exact hp' (by simp only [v0, if_neg hc])
      have : hammingNorm v0 ≤ 4 := by
        unfold hammingNorm
        exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by decide))
      exact_mod_cast this
  · exact le_iInf fun w => le_iInf fun a => le_iInf fun b => by exact_mod_cast low α hα w a b

end A19C511

open A19C511 in
open Classical in
theorem solution (α : BinField 4) (hα : α ^ 4 = α + 1) (ω : BinField 2)
    (hω : ω ^ 2 = ω + 1) :
    ImplementsUpToClifford 8
      (fun z => tExponent (fun _ => 1) (mat510 α) (fun a => if a.val = 4 ∨ a.val = 5 then 0 else z a))
      (fun z =>
        let v : Fin 3 → BinField 2 := ![bitsVal ![ω, ω ^ 2] ![z 1, z 0], bitsVal ![ω, ω ^ 2] ![z 2, z 3],
          bitsVal ![ω, ω ^ 2] ![z 6, z 7]]
        4 * liftBit 8 (tr (v 0 * v 1 * v 2))) ∧
    zDistance (mat510 α) 8 = 4 :=
  ⟨part1 α hα ω hω, zdist α hα⟩
