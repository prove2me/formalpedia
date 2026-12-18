-- Prove2me | solution 1 for GongMSD.construction_5_8
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:41:05.825768+00:00
-- url     : https://prove2.me/submissions/fcff9720-0098-4e07-834c-21b300b88a12

import Mathlib
import Definitions.hex_d7.hex_c7.Def_GongMSD_Constructions

set_option autoImplicit false

noncomputable section

open Matrix
open scoped BigOperators

open GongMSD

namespace A19C58

abbrev F8 := BinField 3

theorem two_eq_zero : (2 : F8) = 0 := by
  have h11 : (1 : F8) + 1 = 0 := CharTwo.add_self_eq_zero 1
  rw [← h11]; norm_num

theorem card_F8 : Fintype.card F8 = 8 := by
  rw [Fintype.card_eq_nat_card, GaloisField.card 2 3 (by norm_num)]; norm_num

/-- `F_8` contains a root of `X³ + X + 1`. -/
theorem exists_alpha : ∃ α : F8, α ^ 3 = α + 1 := by
  have h2 := two_eq_zero
  obtain ⟨x, hx0, hx1⟩ : ∃ x : F8, x ≠ 0 ∧ x ≠ 1 := by
    by_contra h
    push Not at h
    have hsub : (Finset.univ : Finset F8) ⊆ {0, 1} := by
      intro x _
      by_cases hx : x = 0
      · simp [hx]
      · simp [h x hx]
    have := Finset.card_le_card hsub
    rw [Finset.card_univ, card_F8] at this
    have h' := Finset.card_le_two (a := (0 : F8)) (b := 1)
    omega
  have h7 : x ^ 7 = 1 := by
    have := FiniteField.pow_card_sub_one_eq_one x hx0
    rwa [card_F8] at this
  have hfac : (x ^ 3 + x + 1) * (x ^ 3 + x ^ 2 + 1) = 0 := by
    have hx1' : x - 1 ≠ 0 := sub_ne_zero.mpr hx1
    have : (x - 1) * ((x ^ 3 + x + 1) * (x ^ 3 + x ^ 2 + 1)) = 0 := by
      linear_combination h7 + (x ^ 4 - x ^ 3) * h2
    exact (mul_eq_zero.mp this).resolve_left hx1'
  rcases mul_eq_zero.mp hfac with h | h
  · exact ⟨x, by linear_combination h - (x + 1) * h2⟩
  · refine ⟨x⁻¹, ?_⟩
    field_simp
    linear_combination (-1 : F8) * h + h2

/-! ### A computable model of `F_8`: bit `k` is the coefficient of `α^k` -/

def madd (a b : Fin 8) : Fin 8 :=
  ![![0, 1, 2, 3, 4, 5, 6, 7],
    ![1, 0, 3, 2, 5, 4, 7, 6],
    ![2, 3, 0, 1, 6, 7, 4, 5],
    ![3, 2, 1, 0, 7, 6, 5, 4],
    ![4, 5, 6, 7, 0, 1, 2, 3],
    ![5, 4, 7, 6, 1, 0, 3, 2],
    ![6, 7, 4, 5, 2, 3, 0, 1],
    ![7, 6, 5, 4, 3, 2, 1, 0]] a b

def mmul (a b : Fin 8) : Fin 8 :=
  ![![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 2, 3, 4, 5, 6, 7],
    ![0, 2, 4, 6, 3, 1, 7, 5],
    ![0, 3, 6, 5, 7, 4, 1, 2],
    ![0, 4, 3, 7, 6, 2, 5, 1],
    ![0, 5, 1, 4, 2, 7, 3, 6],
    ![0, 6, 7, 1, 5, 3, 2, 4],
    ![0, 7, 5, 2, 1, 6, 4, 3]] a b

def emb (α : F8) : Fin 8 → F8 :=
  ![0, 1, α, α + 1, α ^ 2, α ^ 2 + 1, α ^ 2 + α, α ^ 2 + α + 1]

theorem emb_add (α : F8) (a b : Fin 8) : emb α (madd a b) = emb α a + emb α b := by
  have h2 := two_eq_zero
  fin_cases a <;> fin_cases b <;> simp [madd, emb] <;> grind

section
variable (α : F8) (hα : α ^ 3 = α + 1)
include hα

theorem emb_mul (a b : Fin 8) : emb α (mmul a b) = emb α a * emb α b := by
  have h2 := two_eq_zero
  fin_cases a <;> fin_cases b <;> simp [mmul, emb] <;> grind

theorem emb_inj : Function.Injective (emb α) := by
  have h2 := two_eq_zero
  intro a b h
  fin_cases a <;> fin_cases b <;> simp [emb] at h ⊢ <;> grind

theorem emb_bij : Function.Bijective (emb α) :=
  (Fintype.bijective_iff_injective_and_card _).mpr ⟨emb_inj α hα, by simp [card_F8]⟩

end

def mpowN (x : Fin 8) : ℕ → Fin 8
  | 0 => 1
  | n + 1 => mmul (mpowN x n) x

theorem emb_pow (α : F8) (hα : α ^ 3 = α + 1) (x : Fin 8) (n : ℕ) :
    emb α (mpowN x n) = emb α x ^ n := by
  induction n with
  | zero => simp [mpowN, emb]
  | succ n ih => rw [mpowN, emb_mul α hα, ih, pow_succ]

/-- exponents modulo the multiplicative order `7`, keeping `0` -/
def red (h : ℕ) : ℕ := if h = 0 then 0 else (h - 1) % 7 + 1

theorem red_lt (h : ℕ) : red h < 8 := by
  unfold red; split_ifs <;> omega

theorem pow_red (x : F8) (h : ℕ) : x ^ h = x ^ red h := by
  unfold red
  split_ifs with h0
  · rw [h0]
  · by_cases hx : x = 0
    · rw [hx, zero_pow h0, zero_pow (by omega)]
    · have h7 : x ^ 7 = 1 := by
        have := FiniteField.pow_card_sub_one_eq_one x hx
        rwa [card_F8] at this
      have e : h = 7 * ((h - 1) / 7) + ((h - 1) % 7 + 1) := by omega
      rw [e, pow_add, pow_mul, h7, one_pow, one_mul]
      congr 1
      omega


/-! ### The 24 points of the Klein quartic -/

def kpts : Fin 24 → Fin 3 → Fin 8 :=
  ![![0, 0, 1], ![0, 1, 0], ![1, 0, 0], ![1, 1, 2], ![1, 1, 4], ![1, 1, 6], ![1, 2, 1], ![1, 2, 4],
    ![1, 2, 5], ![1, 3, 3], ![1, 3, 4], ![1, 3, 7], ![1, 4, 1], ![1, 4, 6], ![1, 4, 7], ![1, 5, 3],
    ![1, 5, 5], ![1, 5, 6], ![1, 6, 1], ![1, 6, 2], ![1, 6, 3], ![1, 7, 2], ![1, 7, 5], ![1, 7, 7]]

def canonM (k : Fin 3 → Fin 8) : Prop :=
  k 0 = 1 ∨ (k 0 = 0 ∧ k 1 = 1) ∨ (k 0 = 0 ∧ k 1 = 0 ∧ k 2 = 1)

instance (k : Fin 3 → Fin 8) : Decidable (canonM k) := by unfold canonM; infer_instance

def kleinM (k : Fin 3 → Fin 8) : Prop :=
  madd (madd (mmul (mpowN (k 1) 3) (k 2)) (mmul (mpowN (k 0) 3) (k 1))) (mmul (mpowN (k 2) 3) (k 0)) = 0

instance (k : Fin 3 → Fin 8) : Decidable (kleinM k) := by unfold kleinM; infer_instance

theorem kpts_ok : ∀ i, canonM (kpts i) ∧ kleinM (kpts i) := by decide

theorem kpts_inj : Function.Injective kpts := by decide

set_option maxRecDepth 100000 in
theorem kpts_surj : ∀ k : Fin 3 → Fin 8, canonM k → kleinM k → ∃ i, kpts i = k := by
  decide +kernel

theorem klein_of (α : F8) (hα : α ^ 3 = α + 1) (k : Fin 3 → Fin 8) (hc : canonM k) (hk : kleinM k) :
    IsKleinPoint (fun j => emb α (k j)) := by
  constructor
  · rcases hc with h | ⟨h0, h1⟩ | ⟨h0, h1, h2⟩
    · left; simp [h, emb]
    · right; left; simp [h0, h1, emb]
    · right; right; simp [h0, h1, h2, emb]
  · have := congrArg (emb α) hk
    simp only [emb_add α, emb_mul α hα, emb_pow α hα] at this
    exact this

def kF (α : F8) (hα : α ^ 3 = α + 1) (i : Fin 24) : {v : Fin 3 → F8 // IsKleinPoint v} :=
  ⟨fun j => emb α (kpts i j), klein_of α hα (kpts i) (kpts_ok i).1 (kpts_ok i).2⟩

theorem kF_bij (α : F8) (hα : α ^ 3 = α + 1) : Function.Bijective (kF α hα) := by
  constructor
  · intro i j h
    apply kpts_inj
    funext k
    have := congrArg (fun v : {v : Fin 3 → F8 // IsKleinPoint v} => v.1 k) h
    exact emb_inj α hα this
  · rintro ⟨v, hv⟩
    choose k hk using fun j => (emb_bij α hα).2 (v j)
    have h1 : ∀ j, v j = 1 ↔ k j = 1 := fun j => by
      rw [← hk j]; exact ⟨fun h => emb_inj α hα (h.trans rfl), fun h => by rw [h]; rfl⟩
    have h0 : ∀ j, v j = 0 ↔ k j = 0 := fun j => by
      rw [← hk j]; exact ⟨fun h => emb_inj α hα (h.trans rfl), fun h => by rw [h]; rfl⟩
    have hc : canonM k := by
      have := hv.1; unfold IsCanonProj at this; unfold canonM
      simpa only [h1, h0] using this
    have hkl : kleinM k := by
      apply emb_inj α hα
      simp only [emb_add α, emb_mul α hα, emb_pow α hα, hk]
      exact hv.2
    obtain ⟨i, hi⟩ := kpts_surj k hc hkl
    refine ⟨i, Subtype.ext ?_⟩
    funext j
    simp [kF, hi, hk]

/-! ### Monomials and their sums over the curve -/

def monoM (e : Fin 3 → ℕ) (k : Fin 3 → Fin 8) : Fin 8 :=
  mmul (mmul (mpowN (k 0) (e 0)) (mpowN (k 1) (e 1))) (mpowN (k 2) (e 2))

theorem evMon3_kF (α : F8) (hα : α ^ 3 = α + 1) (e : Fin 3 → ℕ) (i : Fin 24) :
    evMon3 e (kF α hα i).1 = emb α (monoM e (kpts i)) := by
  simp only [evMon3, kF, monoM, emb_mul α hα, emb_pow α hα]

def msum24 (f : Fin 24 → Fin 8) : Fin 8 := (List.finRange 24).foldr (fun i acc => madd (f i) acc) 0

theorem emb_foldr (α : F8) (f : Fin 24 → Fin 8) (l : List (Fin 24)) :
    emb α (l.foldr (fun i acc => madd (f i) acc) 0) = (l.map fun i => emb α (f i)).sum := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [List.foldr_cons, emb_add, ih]

theorem emb_msum24 (α : F8) (f : Fin 24 → Fin 8) : emb α (msum24 f) = ∑ i, emb α (f i) := by
  rw [msum24, emb_foldr, Fin.sum_univ_def]

def Sm (e : Fin 3 → ℕ) : Fin 8 := msum24 (fun i => monoM e (kpts i))

def SmTab : Fin 8 → Fin 8 → Fin 8 → Fin 8 :=
  ![![![0, 1, 1, 1, 1, 1, 1, 0], ![1, 0, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 1, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 1, 0], ![1, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1]],
  ![![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 1, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 1]],
  ![![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 1, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 1]],
  ![![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 1, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 1]],
  ![![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 1, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 1]],
  ![![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 1, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 1]],
  ![![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 1, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 1]],
  ![![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 1, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 1]]]

set_option maxRecDepth 100000 in
theorem SmTab_eq : ∀ a b c : Fin 8, SmTab a b c = Sm ![a.val, b.val, c.val] := by
  decide +kernel

open Classical in
theorem sum_evMon3 (α : F8) (hα : α ^ 3 = α + 1) (h : Fin 3 → ℕ) :
    ∑ v : {v : Fin 3 → F8 // IsKleinPoint v}, evMon3 h v.1 =
      emb α (SmTab ⟨red (h 0), red_lt _⟩ ⟨red (h 1), red_lt _⟩ ⟨red (h 2), red_lt _⟩) := by
  have e1 : ∀ v : {v : Fin 3 → F8 // IsKleinPoint v}, evMon3 h v.1 = evMon3 ![red (h 0), red (h 1), red (h 2)] v.1 := by
    intro v
    simp only [evMon3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    rw [← pow_red, ← pow_red, ← pow_red]
  simp only [e1]
  rw [← (kF_bij α hα).sum_comp (fun v => evMon3 ![red (h 0), red (h 1), red (h 2)] v.1)]
  simp only [evMon3_kF α hα]
  rw [← emb_msum24, SmTab_eq]
  rfl

/-- the rows of `mat58gen E` as exponent vectors -/
def Eext {r : ℕ} (E : Fin r → Fin 3 → ℕ) : Fin (r + 3) → Fin 3 → ℕ :=
  Fin.append E (fun j => Pi.single j 1)

theorem mat58gen_eq {r : ℕ} (E : Fin r → Fin 3 → ℕ) (a : Fin (r + 3))
    (v : {v : Fin 3 → F8 // IsKleinPoint v}) : mat58gen E a v = evMon3 (Eext E a) v.1 := by
  refine Fin.addCases (fun i => ?_) (fun j => ?_) a
  · simp only [mat58gen, Eext, Fin.append_left]
  · simp only [mat58gen, Eext, Fin.append_right]

def T41 (e f g : Fin 3 → ℕ) : Fin 8 :=
  SmTab ⟨red (4 * e 0 + 2 * f 0 + g 0), red_lt _⟩ ⟨red (4 * e 1 + 2 * f 1 + g 1), red_lt _⟩
    ⟨red (4 * e 2 + 2 * f 2 + g 2), red_lt _⟩

open Classical in
theorem Eq41_iff (α : F8) (hα : α ^ 3 = α + 1) {r : ℕ} (E : Fin r → Fin 3 → ℕ) :
    Eq41 (mat58gen (F := F8) E) r ↔
      ∀ a b c, T41 (Eext E a) (Eext E b) (Eext E c) = if a = b ∧ b = c ∧ a.val < r then 1 else 0 := by
  unfold Eq41 TwistedTriorth
  refine forall_congr' fun a => forall_congr' fun b => forall_congr' fun c => ?_
  have hsum : ∑ i, (fun _ => (1 : F8)) i * mat58gen E a i ^ 4 * mat58gen E b i ^ 2 * mat58gen E c i =
      emb α (T41 (Eext E a) (Eext E b) (Eext E c)) := by
    have e2 : ∀ v : {v : Fin 3 → F8 // IsKleinPoint v},
        (fun _ => (1 : F8)) v * mat58gen E a v ^ 4 * mat58gen E b v ^ 2 * mat58gen E c v =
          evMon3 (fun j => 4 * Eext E a j + 2 * Eext E b j + Eext E c j) v.1 := by
      intro v
      simp only [mat58gen_eq, evMon3]
      ring
    simp only [e2]
    rw [sum_evMon3 α hα]
    rfl
  rw [hsum]
  have hrhs : (if a = b ∧ b = c ∧ a.val < r then (fun _ => (1 : F8)) a else 0) =
      emb α (if a = b ∧ b = c ∧ a.val < r then 1 else 0) := by
    split_ifs <;> rfl
  rw [hrhs]
  exact (emb_inj α hα).eq_iff


/-! ### Eq. (41), full rank and Z-distance for the printed matrix -/

set_option maxRecDepth 100000 in
theorem eq41_model : ∀ a b c : Fin (4 + 3),
    T41 (Eext exps58 a) (Eext exps58 b) (Eext exps58 c) = if a = b ∧ b = c ∧ a.val < 4 then 1 else 0 := by
  decide +kernel

/-- dual functions on the 24 points: `Σ_i g_b(P_i) D_a(P_i) = δ_{ab}` -/
def Dm : Fin 7 → Fin 24 → Fin 8 :=
  ![![2, 0, 1, 4, 3, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 1, 1, 5, 7, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 1, 3, 5, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![2, 1, 0, 5, 2, 1, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

set_option maxRecDepth 100000 in
theorem dual_model : ∀ a b : Fin 7,
    msum24 (fun i => mmul (monoM (Eext exps58 b) (kpts i)) (Dm a i)) = if b = a then 1 else 0 := by
  decide +kernel

section
variable (α : F8) (hα : α ^ 3 = α + 1)
include hα

theorem row_kF {r : ℕ} (E : Fin r → Fin 3 → ℕ) (a : Fin (r + 3)) (i : Fin 24) :
    mat58gen E a (kF α hα i) = emb α (monoM (Eext E a) (kpts i)) := by
  rw [mat58gen_eq, evMon3_kF α hα]

theorem xgen : IsXGenerator (mat58gen (F := F8) exps58) 4 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro g hg a
  have hpt : ∀ i : Fin 24, ∑ b, g b * emb α (monoM (Eext exps58 b) (kpts i)) = 0 := by
    intro i
    have := congrFun hg (kF α hα i)
    simpa [Finset.sum_apply, row_kF α hα] using this
  have : ∑ i : Fin 24, (∑ b, g b * emb α (monoM (Eext exps58 b) (kpts i))) * emb α (Dm a i) = 0 := by
    simp [hpt]
  rw [← this]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  have e : ∀ b, ∑ i : Fin 24, g b * emb α (monoM (Eext exps58 b) (kpts i)) * emb α (Dm a i) =
      g b * emb α (if b = a then 1 else 0) := by
    intro b
    rw [← dual_model a b, emb_msum24, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [emb_mul α hα]; ring
  simp only [e]
  have e2 : ∀ b : Fin 7, g b * emb α (if b = a then 1 else 0) = if b = a then g b else 0 := by
    intro b; split_ifs <;> simp [emb]
  simp only [e2, Finset.sum_ite_eq', Finset.mem_univ, if_true]

end

open Classical in
theorem eq41 (α : F8) (hα : α ^ 3 = α + 1) : Eq41 (mat58gen (F := F8) exps58) 4 :=
  (Eq41_iff α hα exps58).mpr eq41_model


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

theorem zdist_eq {F : Type*} [Field F] [DecidableEq F] {ι : Type*} [Fintype ι]
    (L S : Submodule F (ι → F)) (d : ℕ)
    (hlow : ∀ v : ι → F, IsOrthTo v S → ¬ IsOrthTo v L → d ≤ hammingNorm v)
    (v : ι → F) (h1 : IsOrthTo v S) (h2 : ¬ IsOrthTo v L) (h3 : hammingNorm v ≤ d) :
    zDistanceOf L S = d := by
  apply le_antisymm
  · exact iInf_le_of_le v (iInf_le_of_le h1 (iInf_le_of_le h2 (by exact_mod_cast h3)))
  · exact le_iInf fun w => le_iInf fun a => le_iInf fun b => by exact_mod_cast hlow w a b

theorem two_supp {ι F : Type*} [Fintype ι] [Field F] [DecidableEq F] (i0 : ι) (v : ι → F)
    (h : hammingNorm v ≤ 2) : ∃ i j : ι, ∀ k, k ≠ i → k ≠ j → v k = 0 := by
  classical
  set s := Finset.univ.filter (fun i => v i ≠ 0) with hs
  have hc : s.card ≤ 2 := by
    have : hammingNorm v = s.card := by rw [hammingNorm]
    omega
  have key : ∀ k, k ∉ s → v k = 0 := by
    intro k hk; simpa [hs] using hk
  interval_cases hcs : s.card
  · rw [Finset.card_eq_zero] at hcs
    exact ⟨i0, i0, fun k _ _ => key k (by simp [hcs])⟩
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcs
    exact ⟨a, a, fun k hk _ => key k (by simp [ha, hk])⟩
  · obtain ⟨a, b, -, hab⟩ := Finset.card_eq_two.mp hcs
    exact ⟨a, b, fun k hk hk' => key k (by simp [hab, hk, hk'])⟩

set_option maxRecDepth 100000 in
theorem indep_model : ∀ i i' : Fin 24, i ≠ i' → ∀ a b : Fin 8,
    (∀ j : Fin 3, madd (mmul a (kpts i j)) (mmul b (kpts i' j)) = 0) → a = 0 ∧ b = 0 := by
  decide +kernel

theorem single_model : ∀ i : Fin 24, ∀ a : Fin 8, (∀ j : Fin 3, mmul a (kpts i j) = 0) → a = 0 := by
  decide

def cm (i : Fin 24) : Fin 8 := if i = 0 then 1 else if i = 3 then 3 else if i = 4 then 3 else 0

set_option maxRecDepth 100000 in
theorem witness_model : ∀ a : Fin 7,
    msum24 (fun i => mmul (cm i) (monoM (Eext exps58 a) (kpts i))) = ![7, 1, 6, 7, 0, 0, 0] a := by
  decide +kernel

section
variable (α : F8) (hα : α ^ 3 = α + 1)
include hα

theorem stab_row (j : Fin 3) (u : {v : Fin 3 → F8 // IsKleinPoint v}) :
    mat58gen (F := F8) exps58 (Fin.natAdd 4 j) u = u.1 j := by
  rw [mat58gen_eq]
  simp only [Eext, Fin.append_right, evMon3]
  fin_cases j <;> simp

open Classical in
theorem low (v : {v : Fin 3 → F8 // IsKleinPoint v} → F8)
    (hS : IsOrthTo v (stabSpace (mat58gen (F := F8) exps58) 4))
    (hL : ¬ IsOrthTo v (rowSpace (mat58gen (F := F8) exps58))) : 3 ≤ hammingNorm v := by
  have hcoord : ∀ j : Fin 3, ∑ u, v u * u.1 j = 0 := by
    intro j
    have := hS (mat58gen exps58 (Fin.natAdd 4 j)) (Submodule.subset_span ⟨_, by simp, rfl⟩)
    simpa [dotProduct, stab_row α hα] using this
  by_contra hlt
  push Not at hlt
  obtain ⟨p, q, hpq⟩ := two_supp (kF α hα 0) v (by omega)
  obtain ⟨i, rfl⟩ := (kF_bij α hα).2 p
  obtain ⟨i', rfl⟩ := (kF_bij α hα).2 q
  obtain ⟨a, ha⟩ := (emb_bij α hα).2 (v (kF α hα i))
  obtain ⟨b, hb⟩ := (emb_bij α hα).2 (v (kF α hα i'))
  have hv0 : v = 0 := by
    by_cases hii : i = i'
    · subst hii
      have hz : ∀ j : Fin 3, mmul a (kpts i j) = 0 := by
        intro j
        have := hcoord j
        rw [Fintype.sum_eq_single (kF α hα i) (fun u hu => by rw [hpq u hu hu, zero_mul])] at this
        apply emb_inj α hα
        rw [emb_mul α hα, ha]; exact this
      have := single_model i a hz
      funext u
      by_cases hu : u = kF α hα i
      · rw [hu, ← ha, this]; rfl
      · exact hpq u hu hu
    · have hne : kF α hα i ≠ kF α hα i' := fun h => hii ((kF_bij α hα).1 h)
      have hz : ∀ j : Fin 3, madd (mmul a (kpts i j)) (mmul b (kpts i' j)) = 0 := by
        intro j
        have := hcoord j
        rw [Fintype.sum_eq_add (kF α hα i) (kF α hα i') hne
          (fun u hu => by rw [hpq u hu.1 hu.2, zero_mul])] at this
        apply emb_inj α hα
        rw [emb_add α, emb_mul α hα, emb_mul α hα, ha, hb]; exact this
      obtain ⟨h1, h2⟩ := indep_model i i' hii a b hz
      funext u
      by_cases hu : u = kF α hα i
      · rw [hu, ← ha, h1]; rfl
      · by_cases hu' : u = kF α hα i'
        · rw [hu', ← hb, h2]; rfl
        · exact hpq u hu hu'
  apply hL
  rw [hv0]; intro w _; simp

open Classical in
theorem zdist : zDistance (mat58gen (F := F8) exps58) 4 = 3 := by
  unfold zDistance
  let e := Equiv.ofBijective _ (kF_bij α hα)
  let v0 : {v : Fin 3 → F8 // IsKleinPoint v} → F8 := fun u => emb α (cm (e.symm u))
  have hdot : ∀ a : Fin 7, v0 ⬝ᵥ mat58gen exps58 a = emb α (![7, 1, 6, 7, 0, 0, 0] a) := by
    intro a
    unfold dotProduct
    rw [← (kF_bij α hα).sum_comp (fun u => v0 u * mat58gen exps58 a u)]
    have hs : ∀ i, e.symm (kF α hα i) = i := fun i => e.symm_apply_apply i
    simp only [v0, hs, row_kF α hα, ← emb_mul α hα]
    rw [← emb_msum24, witness_model]
  refine zdist_eq _ _ 3 (low α hα) v0 ?_ ?_ ?_
  · unfold stabSpace; rw [orth_span]; rintro _ ⟨a, ha, rfl⟩
    rw [hdot]
    fin_cases a <;> simp at ha ⊢ <;> rfl
  · intro h
    have := h (mat58gen exps58 0) (Submodule.subset_span ⟨0, rfl⟩)
    rw [hdot] at this
    exact absurd (emb_inj α hα (this.trans rfl : emb α 7 = emb α 0)) (by decide)
  · unfold hammingNorm
    have hsub : (Finset.univ.filter fun u => v0 u ≠ 0) ⊆
        ({0, 3, 4} : Finset (Fin 24)).image (kF α hα) := by
      intro u hu
      have hu' : v0 u ≠ 0 := by simpa using hu
      rw [Finset.mem_image]
      refine ⟨e.symm u, ?_, e.apply_symm_apply u⟩
      by_contra hc
      apply hu'
      simp only [v0]
      have hcm : cm (e.symm u) = 0 := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
        simp [cm, hc.1, hc.2.1, hc.2.2]
      rw [hcm]; rfl
    refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
    decide

end


/-! ### Single logical rows: the 16 admissible monomials -/

def toE (e : Fin 3 → Fin 7) : Fin 3 → ℕ := fun i => (e i).val

def singleP (e : Fin 3 → Fin 7) : Prop :=
  (∑ i, (e i).val) % 7 = 1 ∧
    ∀ a b c : Fin (1 + 3), T41 (Eext (fun (_ : Fin 1) (i : Fin 3) => (e i).val) a)
      (Eext (fun (_ : Fin 1) (i : Fin 3) => (e i).val) b)
      (Eext (fun (_ : Fin 1) (i : Fin 3) => (e i).val) c) =
        if a = b ∧ b = c ∧ a.val < 1 then 1 else 0

instance (e : Fin 3 → Fin 7) : Decidable (singleP e) := by unfold singleP; infer_instance

def A16fs : Finset (Fin 3 → Fin 7) := Finset.univ.filter singleP

set_option maxRecDepth 100000 in
theorem A16_card : A16fs.card = 16 := by decide +kernel

open Classical in
theorem count (α : F8) (hα : α ^ 3 = α + 1) :
    (Finset.univ.filter fun e : Fin 3 → Fin 7 =>
        (∑ i, (e i).val) % 7 = 1 ∧ Eq41 (mat58gen (F := F8) (r := 1) fun _ i => (e i).val) 1).card = 16 := by
  rw [← A16_card]
  congr 1
  ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, A16fs, singleP]
  rw [Eq41_iff α hα]

/-! ### Jointly compatible sets -/

def pairP (e f : Fin 3 → Fin 7) : Prop :=
  ∀ a b c : Fin (2 + 3), T41 (Eext ![toE e, toE f] a) (Eext ![toE e, toE f] b)
    (Eext ![toE e, toE f] c) = if a = b ∧ b = c ∧ a.val < 2 then 1 else 0

instance (e f : Fin 3 → Fin 7) : Decidable (pairP e f) := by unfold pairP; infer_instance

def Alist : Fin 16 → Fin 3 → Fin 7 :=
  ![![0, 2, 6], ![0, 4, 4], ![0, 6, 2], ![1, 2, 5], ![1, 3, 4], ![2, 0, 6], ![2, 5, 1], ![2, 6, 0],
    ![3, 4, 1], ![4, 0, 4], ![4, 1, 3], ![4, 4, 0], ![5, 1, 2], ![5, 5, 5], ![6, 0, 2], ![6, 2, 0]]

set_option maxRecDepth 100000 in
theorem Alist_spec : ∀ e : Fin 3 → Fin 7, singleP e → ∃ i, Alist i = e := by decide +kernel

def Cm : Fin 16 → Fin 16 → Bool :=
  ![![false, false, false, false, true, true, true, false, false, true, true, false, false, false, false, false],
    ![false, false, false, true, false, true, false, true, false, true, false, true, false, false, false, false],
    ![false, false, false, false, false, false, false, true, false, false, false, true, false, false, false, false],
    ![false, true, false, false, false, false, true, false, false, false, false, false, true, true, true, false],
    ![true, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false],
    ![true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
    ![true, false, false, true, false, false, false, false, false, false, false, true, true, true, false, false],
    ![false, true, true, false, true, false, false, false, true, false, false, false, true, false, false, false],
    ![false, false, false, false, false, false, false, true, false, false, false, false, false, false, true, false],
    ![true, true, false, false, false, false, false, false, false, false, false, true, true, false, false, true],
    ![true, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false],
    ![false, true, true, false, false, false, true, false, false, true, false, false, false, false, true, false],
    ![false, false, false, true, false, false, true, true, false, true, false, false, false, true, false, false],
    ![false, false, false, true, false, false, true, false, false, false, false, false, true, false, false, false],
    ![false, false, false, true, false, false, false, false, true, false, true, true, false, false, false, true],
    ![false, false, false, false, false, false, false, false, false, true, false, false, false, false, true, false]]

set_option maxRecDepth 100000 in
theorem Cm_spec : ∀ i j : Fin 16, pairP (Alist i) (Alist j) → Cm i j = true := by decide +kernel

theorem no5 : ∀ i0 i1 : Fin 16, Cm i0 i1 = true → ∀ i2 : Fin 16, Cm i0 i2 = true → Cm i1 i2 = true →
    ∀ i3 : Fin 16, Cm i0 i3 = true → Cm i1 i3 = true → Cm i2 i3 = true →
    ∀ i4 : Fin 16, Cm i0 i4 = true → Cm i1 i4 = true → Cm i2 i4 = true → Cm i3 i4 = true → False := by
  decide

def inS (i : Fin 16) : Prop := i = 3 ∨ i = 6 ∨ i = 12 ∨ i = 13

instance (i : Fin 16) : Decidable (inS i) := by unfold inS; infer_instance

theorem four : ∀ i0 i1 : Fin 16, Cm i0 i1 = true → ∀ i2 : Fin 16, Cm i0 i2 = true → Cm i1 i2 = true →
    ∀ i3 : Fin 16, Cm i0 i3 = true → Cm i1 i3 = true → Cm i2 i3 = true →
    inS i0 ∧ inS i1 ∧ inS i2 ∧ inS i3 := by
  decide

theorem inS_range (i : Fin 16) (h : inS i) : toE (Alist i) ∈ Set.range exps58 := by
  rcases h with rfl | rfl | rfl | rfl
  · exact ⟨0, by funext j; fin_cases j <;> rfl⟩
  · exact ⟨1, by funext j; fin_cases j <;> rfl⟩
  · exact ⟨2, by funext j; fin_cases j <;> rfl⟩
  · exact ⟨3, by funext j; fin_cases j <;> rfl⟩

theorem restrict {r s : ℕ} (E : Fin r → Fin 3 → ℕ) (E' : Fin s → Fin 3 → ℕ) (ψ : Fin s → Fin r)
    (hψ : Function.Injective ψ) (hE : ∀ t, E' t = E (ψ t))
    (hm : ∀ a b c : Fin (r + 3), T41 (Eext E a) (Eext E b) (Eext E c) =
      if a = b ∧ b = c ∧ a.val < r then 1 else 0) :
    ∀ a b c : Fin (s + 3), T41 (Eext E' a) (Eext E' b) (Eext E' c) =
      if a = b ∧ b = c ∧ a.val < s then 1 else 0 := by
  let φ : Fin (s + 3) → Fin (r + 3) :=
    Fin.addCases (fun t => Fin.castAdd 3 (ψ t)) (fun j => Fin.natAdd r j)
  have hφE : ∀ a, Eext E' a = Eext E (φ a) := by
    intro a
    refine Fin.addCases (fun t => ?_) (fun j => ?_) a
    · simp only [φ, Eext, Fin.addCases_left, Fin.append_left, hE]
    · simp only [φ, Eext, Fin.addCases_right, Fin.append_right]
  have hφval : ∀ a : Fin (s + 3), (φ a).val = if h : a.val < s then (ψ ⟨a.val, h⟩).val else r + (a.val - s) := by
    intro a
    refine Fin.addCases (fun t => ?_) (fun j => ?_) a
    · simp [φ]
    · simp [φ]
  have hφinj : Function.Injective φ := by
    intro a b hab
    have hv := congrArg Fin.val hab
    rw [hφval, hφval] at hv
    apply Fin.ext
    by_cases ha : a.val < s <;> by_cases hb : b.val < s <;> simp only [ha, hb, dite_true, dite_false] at hv
    · have := hψ (Fin.ext hv); simpa using congrArg Fin.val this
    · have := (ψ ⟨a.val, ha⟩).isLt; omega
    · have := (ψ ⟨b.val, hb⟩).isLt; omega
    · omega
  have hφlt : ∀ a : Fin (s + 3), (φ a).val < r ↔ a.val < s := by
    intro a
    rw [hφval]
    by_cases ha : a.val < s
    · simp only [ha, dite_true, iff_true]; exact (ψ _).isLt
    · simp only [ha, dite_false, iff_false]; omega
  intro a b c
  rw [hφE, hφE, hφE, hm]
  simp only [hφinj.eq_iff, hφlt]

open Classical in
theorem maximal (α : F8) (hα : α ^ 3 = α + 1) : ∀ (r : ℕ) (E : Fin r → Fin 3 → ℕ),
    Function.Injective E → (∀ t i, E t i ≤ 6) → (∀ t, (∑ i, E t i) % 7 = 1) →
      Eq41 (mat58gen (F := F8) E) r → r ≤ 4 ∧ (r = 4 → Set.range E = Set.range exps58) := by
  intro r E hinj hle hsum hEq
  have hm := (Eq41_iff α hα E).mp hEq
  let eF : Fin r → Fin 3 → Fin 7 := fun t i => ⟨E t i, by have := hle t i; omega⟩
  have htoE : ∀ t, toE (eF t) = E t := fun t => funext fun i => rfl
  have hsingle : ∀ t, singleP (eF t) := by
    intro t
    refine ⟨hsum t, ?_⟩
    exact restrict E (fun _ i => (eF t i).val) (fun _ => t) (fun a b _ => Subsingleton.elim a b)
      (fun _ => rfl) hm
  have hpair : ∀ t t', t ≠ t' → pairP (eF t) (eF t') := by
    intro t t' htt
    refine restrict E ![toE (eF t), toE (eF t')] ![t, t'] ?_ ?_ hm
    · intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all
    · intro u; fin_cases u <;> rfl
  choose idx hidx using fun t => Alist_spec (eF t) (hsingle t)
  have hC : ∀ t t', t ≠ t' → Cm (idx t) (idx t') = true := by
    intro t t' h
    apply Cm_spec
    rw [hidx, hidx]; exact hpair t t' h
  constructor
  · by_contra hr
    push Not at hr
    let t : Fin 5 → Fin r := fun k => ⟨k.val, by omega⟩
    have htne : ∀ k l : Fin 5, k ≠ l → t k ≠ t l := by
      intro k l hkl h; apply hkl; ext; simpa [t] using congrArg Fin.val h
    exact no5 (idx (t 0)) (idx (t 1)) (hC _ _ (htne 0 1 (by decide)))
      (idx (t 2)) (hC _ _ (htne 0 2 (by decide))) (hC _ _ (htne 1 2 (by decide)))
      (idx (t 3)) (hC _ _ (htne 0 3 (by decide))) (hC _ _ (htne 1 3 (by decide)))
        (hC _ _ (htne 2 3 (by decide)))
      (idx (t 4)) (hC _ _ (htne 0 4 (by decide))) (hC _ _ (htne 1 4 (by decide)))
        (hC _ _ (htne 2 4 (by decide))) (hC _ _ (htne 3 4 (by decide)))
  · intro hr4
    subst hr4
    obtain ⟨h0, h1, h2, h3⟩ := four (idx 0) (idx 1) (hC 0 1 (by decide))
      (idx 2) (hC 0 2 (by decide)) (hC 1 2 (by decide))
      (idx 3) (hC 0 3 (by decide)) (hC 1 3 (by decide)) (hC 2 3 (by decide))
    have hS : ∀ t : Fin 4, inS (idx t) := by
      intro t; fin_cases t
      · exact h0
      · exact h1
      · exact h2
      · exact h3
    have hmem : ∀ t : Fin 4, E t ∈ Set.range exps58 := by
      intro t
      have := inS_range (idx t) (hS t)
      rwa [hidx t, htoE t] at this
    choose g hg using hmem
    have hginj : Function.Injective g := by
      intro t t' h
      apply hinj
      rw [← hg t, ← hg t', h]
    have hgsurj := Finite.injective_iff_surjective.mp hginj
    ext x
    constructor
    · rintro ⟨t, rfl⟩; exact ⟨g t, hg t⟩
    · rintro ⟨u, rfl⟩
      obtain ⟨t, rfl⟩ := hgsurj u
      exact ⟨t, (hg t).symm⟩

end A19C58

open A19C58 in
open Classical in
theorem solution :
    IsXGenerator (mat58gen (F := BinField 3) exps58) 4 ∧ Eq41 (mat58gen (F := BinField 3) exps58) 4 ∧
      zDistance (mat58gen (F := BinField 3) exps58) 4 = 3 ∧
      (Finset.univ.filter fun e : Fin 3 → Fin 7 =>
          (∑ i, (e i).val) % 7 = 1 ∧
            Eq41 (mat58gen (F := BinField 3) (r := 1) fun _ i => (e i).val) 1).card = 16 ∧
      ∀ (r : ℕ) (E : Fin r → Fin 3 → ℕ), Function.Injective E → (∀ t i, E t i ≤ 6) →
        (∀ t, (∑ i, E t i) % 7 = 1) → Eq41 (mat58gen (F := BinField 3) E) r →
          r ≤ 4 ∧ (r = 4 → Set.range E = Set.range exps58) := by
  obtain ⟨α, hα⟩ := exists_alpha
  exact ⟨xgen α hα, eq41 α hα, zdist α hα, count α hα, maximal α hα⟩
