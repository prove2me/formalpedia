-- Prove2me | solution 1 for AtomicOrbitalSim.lemma_16
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:27:08.410491+00:00
-- url     : https://prove2.me/submissions/04bb71a6-6b49-4f8f-a4d8-1f0d1a01f69d

import Mathlib
import Definitions.hex_c1.hex_6f.Def_AtomicOrbitalSim_Basic
import Definitions.hex_9d.hex_b7.Def_AtomicOrbitalSim_Fermion

set_option autoImplicit false

open AtomicOrbitalSim Matrix

section CAR

variable {N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `E_{xy} = a†_x a_y`. -/
private noncomputable def Eop (a : Fin N → Matrix ι ι ℂ) (e : Fin N × Fin N) : Matrix ι ι ℂ :=
  (a e.1)ᴴ * a e.2

private lemma car1 {a : Fin N → Matrix ι ι ℂ} (ha : IsCARFamily a) (p q : Fin N) :
    a p * (a q)ᴴ = (if p = q then (1 : Matrix ι ι ℂ) else 0) - (a q)ᴴ * a p := by
  have h := ha.1 p q
  rw [← h]
  abel

private lemma car2 {a : Fin N → Matrix ι ι ℂ} (ha : IsCARFamily a) (p q : Fin N) :
    a p * a q = -(a q * a p) := by
  have h := ha.2 p q
  rw [eq_neg_iff_add_eq_zero]
  exact h

private lemma car3 {a : Fin N → Matrix ι ι ℂ} (ha : IsCARFamily a) (p q : Fin N) :
    (a p)ᴴ * (a q)ᴴ = -((a q)ᴴ * (a p)ᴴ) := by
  have h := congrArg Matrix.conjTranspose (ha.2 q p)
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_zero] at h
  rw [eq_neg_iff_add_eq_zero]
  exact h

/-- `[E_pq, E_xy] = δ_qx E_py − δ_yp E_xq`. -/
private lemma Ecomm {a : Fin N → Matrix ι ι ℂ} (ha : IsCARFamily a) (p q x y : Fin N) :
    Eop a (p, q) * Eop a (x, y) - Eop a (x, y) * Eop a (p, q) =
      ((if q = x then 1 else 0 : ℝ) : ℂ) • Eop a (p, y) -
        ((if y = p then 1 else 0 : ℝ) : ℂ) • Eop a (x, q) := by
  simp only [Eop]
  have h1 : (a p)ᴴ * a q * ((a x)ᴴ * a y) =
      (if q = x then (1 : Matrix ι ι ℂ) else 0) * ((a p)ᴴ * a y) -
        (a p)ᴴ * (a x)ᴴ * (a q * a y) := by
    calc (a p)ᴴ * a q * ((a x)ᴴ * a y) = (a p)ᴴ * (a q * (a x)ᴴ) * a y := by
          simp only [mul_assoc]
      _ = _ := by
          rw [car1 ha q x]
          split_ifs <;> simp only [sub_mul, mul_sub, one_mul, mul_one, zero_mul, mul_zero,
            zero_sub, mul_neg, neg_mul, mul_assoc]
  have h2 : (a x)ᴴ * a y * ((a p)ᴴ * a q) =
      (if y = p then (1 : Matrix ι ι ℂ) else 0) * ((a x)ᴴ * a q) -
        (a x)ᴴ * (a p)ᴴ * (a y * a q) := by
    calc (a x)ᴴ * a y * ((a p)ᴴ * a q) = (a x)ᴴ * (a y * (a p)ᴴ) * a q := by
          simp only [mul_assoc]
      _ = _ := by
          rw [car1 ha y p]
          split_ifs <;> simp only [sub_mul, mul_sub, one_mul, mul_one, zero_mul, mul_zero,
            zero_sub, mul_neg, neg_mul, mul_assoc]
  have h3 : (a p)ᴴ * (a x)ᴴ * (a q * a y) = (a x)ᴴ * (a p)ᴴ * (a y * a q) := by
    rw [car3 ha p x, car2 ha q y, neg_mul_neg]
  rw [h1, h2, h3]
  split_ifs <;> simp <;> abel

/-- `E_xx E_xy = E_xy`. -/
private lemma Epad {a : Fin N → Matrix ι ι ℂ} (ha : IsCARFamily a) (x y : Fin N) :
    Eop a (x, x) * Eop a (x, y) = Eop a (x, y) := by
  simp only [Eop]
  have hsq : (a x)ᴴ * (a x)ᴴ = 0 := by
    have h := car3 ha x x
    have h2 : (2 : ℂ) • ((a x)ᴴ * (a x)ᴴ) = 0 := by
      rw [two_smul]
      nth_rewrite 1 [h]
      simp
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  calc (a x)ᴴ * a x * ((a x)ᴴ * a y) = (a x)ᴴ * (a x * (a x)ᴴ) * a y := by simp only [mul_assoc]
    _ = (a x)ᴴ * a y - (a x)ᴴ * (a x)ᴴ * (a x * a y) := by
        rw [car1 ha x x, if_pos rfl]
        simp only [mul_sub, sub_mul, mul_one, mul_assoc]
    _ = (a x)ᴴ * a y := by rw [hsq, zero_mul, sub_zero]

/-- Value of an `E`-word. -/
private noncomputable def wordVal (a : Fin N → Matrix ι ι ℂ) (w : List (Fin N × Fin N)) :
    Matrix ι ι ℂ := (w.map (Eop a)).prod

/-- Value of a list of weighted `E`-words. -/
private noncomputable def lval (a : Fin N → Matrix ι ι ℂ) (L : List (ℝ × List (Fin N × Fin N))) :
    Matrix ι ι ℂ := (L.map (fun t => ((t.1 : ℝ) : ℂ) • wordVal a t.2)).sum

private lemma lval_nil (a : Fin N → Matrix ι ι ℂ) : lval a [] = 0 := rfl

private lemma lval_cons (a : Fin N → Matrix ι ι ℂ) (t : ℝ × List (Fin N × Fin N)) (L) :
    lval a (t :: L) = ((t.1 : ℝ) : ℂ) • wordVal a t.2 + lval a L := by
  simp [lval]

private lemma lval_append (a : Fin N → Matrix ι ι ℂ) (L₁ L₂ : List (ℝ × List (Fin N × Fin N))) :
    lval a (L₁ ++ L₂) = lval a L₁ + lval a L₂ := by
  simp [lval]

private lemma lval_flatMap {α : Type*} (a : Fin N → Matrix ι ι ℂ) (L : List α)
    (f : α → List (ℝ × List (Fin N × Fin N))) :
    lval a (L.flatMap f) = (L.map (fun x => lval a (f x))).sum := by
  induction L with
  | nil => rfl
  | cons x L ih => simp [List.flatMap_cons, lval_append, ih]

private lemma lval_scale (a : Fin N → Matrix ι ι ℂ) (c : ℝ) (L : List (ℝ × List (Fin N × Fin N))) :
    lval a (L.map (fun t => (c * t.1, t.2))) = ((c : ℝ) : ℂ) • lval a L := by
  induction L with
  | nil => simp [lval]
  | cons t L ih =>
    simp only [List.map_cons, lval_cons, ih, smul_add, smul_smul]
    push_cast
    ring_nf

private lemma lval_consw (a : Fin N → Matrix ι ι ℂ) (e : Fin N × Fin N)
    (L : List (ℝ × List (Fin N × Fin N))) :
    lval a (L.map (fun t => (t.1, e :: t.2))) = Eop a e * lval a L := by
  induction L with
  | nil => simp [lval]
  | cons t L ih =>
    simp only [List.map_cons, lval_cons, ih, mul_add, wordVal, List.map_cons, List.prod_cons,
      Matrix.mul_smul]

private lemma lval_snocw (a : Fin N → Matrix ι ι ℂ) (e : Fin N × Fin N)
    (L : List (ℝ × List (Fin N × Fin N))) :
    lval a (L.map (fun t => (t.1, t.2 ++ [e]))) = lval a L * Eop a e := by
  induction L with
  | nil => simp [lval]
  | cons t L ih =>
    simp only [List.map_cons, lval_cons, ih, add_mul, wordVal, List.map_append, List.prod_append,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, Matrix.smul_mul]

/-- `ℓ¹` norm of the coefficients. -/
private def l1 (L : List (ℝ × List (Fin N × Fin N))) : ℝ := (L.map (fun t => |t.1|)).sum

private lemma l1_append (L₁ L₂ : List (ℝ × List (Fin N × Fin N))) :
    l1 (L₁ ++ L₂) = l1 L₁ + l1 L₂ := by simp [l1]

private lemma l1_flatMap {α : Type*} (L : List α) (f : α → List (ℝ × List (Fin N × Fin N))) :
    l1 (L.flatMap f) = (L.map (fun x => l1 (f x))).sum := by
  induction L with
  | nil => rfl
  | cons x L ih => simp [List.flatMap_cons, l1_append, ih]

private lemma l1_scale (c : ℝ) (L : List (ℝ × List (Fin N × Fin N))) :
    l1 (L.map (fun t => (c * t.1, t.2))) = |c| * l1 L := by
  induction L with
  | nil => simp [l1]
  | cons t L ih =>
    simp only [l1, List.map_cons, List.sum_cons, abs_mul] at ih ⊢
    rw [ih]
    ring

private lemma l1_consw (e : Fin N × Fin N) (L : List (ℝ × List (Fin N × Fin N))) :
    l1 (L.map (fun t => (t.1, e :: t.2))) = l1 L := by
  simp [l1, Function.comp_def]

private lemma l1_snocw (e : Fin N × Fin N) (L : List (ℝ × List (Fin N × Fin N))) :
    l1 (L.map (fun t => (t.1, t.2 ++ [e]))) = l1 L := by
  simp [l1, Function.comp_def]

private lemma l1_nonneg (L : List (ℝ × List (Fin N × Fin N))) : 0 ≤ l1 L := by
  unfold l1
  apply List.sum_nonneg
  intro x hx
  simp only [List.mem_map] at hx
  obtain ⟨t, _, rfl⟩ := hx
  exact abs_nonneg _

/-- Indicator count for the commutator with `E_pq`. -/
private def dsum (p q : Fin N) (w : List (Fin N × Fin N)) : ℝ :=
  (w.map (fun f => (if q = f.1 then (1:ℝ) else 0) + (if f.2 = p then (1:ℝ) else 0))).sum

/-- `[E_pq, w]`, length preserving. -/
private def commE1 (p q : Fin N) : List (Fin N × Fin N) → List (ℝ × List (Fin N × Fin N))
  | [] => []
  | e :: rest => (if q = e.1 then (1:ℝ) else 0, (p, e.2) :: rest) ::
      (-(if e.2 = p then (1:ℝ) else 0), (e.1, q) :: rest) ::
      (commE1 p q rest).map (fun t => (t.1, e :: t.2))

/-- `[E_pq, w]`, padded by one factor. -/
private def commE2 (p q : Fin N) : List (Fin N × Fin N) → List (ℝ × List (Fin N × Fin N))
  | [] => []
  | e :: rest => (if q = e.1 then (1:ℝ) else 0, (p, p) :: (p, e.2) :: rest) ::
      (-(if e.2 = p then (1:ℝ) else 0), (e.1, e.1) :: (e.1, q) :: rest) ::
      (commE2 p q rest).map (fun t => (t.1, e :: t.2))

private lemma commE1_val {a : Fin N → Matrix ι ι ℂ} (ha : IsCARFamily a) (p q : Fin N)
    (w : List (Fin N × Fin N)) :
    lval a (commE1 p q w) = Eop a (p, q) * wordVal a w - wordVal a w * Eop a (p, q) := by
  induction w with
  | nil => simp [commE1, lval, wordVal]
  | cons e rest ih =>
    have hc := Ecomm ha p q e.1 e.2
    simp only [commE1, lval_cons, lval_consw, ih]
    simp only [wordVal, List.map_cons, List.prod_cons] at hc ⊢
    have key : Eop a (p, q) * (Eop a e * (List.map (Eop a) rest).prod) -
        Eop a e * (List.map (Eop a) rest).prod * Eop a (p, q) =
        (Eop a (p, q) * Eop a (e.1, e.2) - Eop a (e.1, e.2) * Eop a (p, q)) *
          (List.map (Eop a) rest).prod +
        Eop a e * (Eop a (p, q) * (List.map (Eop a) rest).prod -
          (List.map (Eop a) rest).prod * Eop a (p, q)) := by
      simp only [Prod.mk.eta]
      noncomm_ring
    rw [key, hc]
    push_cast
    simp only [sub_mul, Matrix.smul_mul, neg_smul]
    abel

private lemma commE2_val {a : Fin N → Matrix ι ι ℂ} (ha : IsCARFamily a) (p q : Fin N)
    (w : List (Fin N × Fin N)) :
    lval a (commE2 p q w) = Eop a (p, q) * wordVal a w - wordVal a w * Eop a (p, q) := by
  induction w with
  | nil => simp [commE2, lval, wordVal]
  | cons e rest ih =>
    have hc := Ecomm ha p q e.1 e.2
    have hp1 := Epad ha p e.2
    have hp2 := Epad ha e.1 q
    simp only [commE2, lval_cons, lval_consw, ih]
    simp only [wordVal, List.map_cons, List.prod_cons] at hc ⊢
    have key : Eop a (p, q) * (Eop a e * (List.map (Eop a) rest).prod) -
        Eop a e * (List.map (Eop a) rest).prod * Eop a (p, q) =
        (Eop a (p, q) * Eop a (e.1, e.2) - Eop a (e.1, e.2) * Eop a (p, q)) *
          (List.map (Eop a) rest).prod +
        Eop a e * (Eop a (p, q) * (List.map (Eop a) rest).prod -
          (List.map (Eop a) rest).prod * Eop a (p, q)) := by
      simp only [Prod.mk.eta]
      noncomm_ring
    rw [key, hc, ← mul_assoc (Eop a (p, p)), hp1, ← mul_assoc (Eop a (e.1, e.1)), hp2]
    push_cast
    simp only [sub_mul, Matrix.smul_mul, neg_smul]
    abel

private lemma commE1_len (p q : Fin N) (w : List (Fin N × Fin N)) :
    ∀ t ∈ commE1 p q w, t.2.length = w.length := by
  induction w with
  | nil => simp [commE1]
  | cons e rest ih =>
    intro t ht
    simp only [commE1, List.mem_cons, List.mem_map] at ht
    rcases ht with rfl | rfl | ⟨t', ht', rfl⟩
    · simp
    · simp
    · simp [ih t' ht']

private lemma commE2_len (p q : Fin N) (w : List (Fin N × Fin N)) :
    ∀ t ∈ commE2 p q w, t.2.length = w.length + 1 := by
  induction w with
  | nil => simp [commE2]
  | cons e rest ih =>
    intro t ht
    simp only [commE2, List.mem_cons, List.mem_map] at ht
    rcases ht with rfl | rfl | ⟨t', ht', rfl⟩
    · simp
    · simp
    · simp [ih t' ht']

private lemma commE1_l1 (p q : Fin N) (w : List (Fin N × Fin N)) :
    l1 (commE1 p q w) = dsum p q w := by
  induction w with
  | nil => simp [commE1, l1, dsum]
  | cons e rest ih =>
    simp only [commE1, l1, List.map_cons, List.sum_cons] at ih ⊢
    rw [List.map_map]
    have : (fun t : ℝ × List (Fin N × Fin N) => |t.1|) ∘ (fun t => (t.1, e :: t.2)) =
        (fun t : ℝ × List (Fin N × Fin N) => |t.1|) := by funext t; rfl
    rw [this, ih]
    simp only [dsum, List.map_cons, List.sum_cons, abs_neg]
    split_ifs <;> simp <;> ring

private lemma commE2_l1 (p q : Fin N) (w : List (Fin N × Fin N)) :
    l1 (commE2 p q w) = dsum p q w := by
  induction w with
  | nil => simp [commE2, l1, dsum]
  | cons e rest ih =>
    simp only [commE2, l1, List.map_cons, List.sum_cons] at ih ⊢
    rw [List.map_map]
    have : (fun t : ℝ × List (Fin N × Fin N) => |t.1|) ∘ (fun t => (t.1, e :: t.2)) =
        (fun t : ℝ × List (Fin N × Fin N) => |t.1|) := by funext t; rfl
    rw [this, ih]
    simp only [dsum, List.map_cons, List.sum_cons, abs_neg]
    split_ifs <;> simp <;> ring

/-- `T_pq` as a combination of `E`'s. -/
private def Texp (p q : Fin N) : List (ℝ × (Fin N × Fin N)) :=
  if p = q then [(1, (p, p))] else [(1, (p, q)), (1, (q, p))]

private noncomputable def Tsum (a : Fin N → Matrix ι ι ℂ) (L : List (ℝ × (Fin N × Fin N))) :
    Matrix ι ι ℂ := (L.map (fun ce => ((ce.1 : ℝ) : ℂ) • Eop a ce.2)).sum

private lemma Texp_val (a : Fin N → Matrix ι ι ℂ) (p q : Fin N) :
    opT a p q = Tsum a (Texp p q) := by
  unfold opT Texp Tsum Eop
  split_ifs <;> simp

private lemma Texp_coef (p q : Fin N) : ∀ ce ∈ Texp p q, ce.1 = 1 := by
  intro ce hce
  unfold Texp at hce
  split_ifs at hce <;> simp at hce <;> rcases hce with rfl | rfl <;> rfl

private lemma Texp_length (p q : Fin N) : (Texp p q).length ≤ 2 := by
  unfold Texp
  split_ifs <;> simp

/-- Padded commutator of a combination of `E`'s with a word. -/
private lemma lval_comm2 {a : Fin N → Matrix ι ι ℂ} (ha : IsCARFamily a)
    (L : List (ℝ × (Fin N × Fin N))) (w : List (Fin N × Fin N)) :
    lval a (L.flatMap (fun ce => (commE2 ce.2.1 ce.2.2 w).map (fun t => (ce.1 * t.1, t.2)))) =
      Tsum a L * wordVal a w - wordVal a w * Tsum a L := by
  induction L with
  | nil => simp [lval, Tsum]
  | cons ce L ih =>
    rw [List.flatMap_cons, lval_append, lval_scale, ih, commE2_val ha]
    simp only [Tsum, List.map_cons, List.sum_cons, add_mul, mul_add, Matrix.smul_mul,
      Matrix.mul_smul, smul_sub]
    abel

private lemma lval_comm1_inner {a : Fin N → Matrix ι ι ℂ} (ha : IsCARFamily a)
    (ce : ℝ × (Fin N × Fin N)) (M : List (ℝ × (Fin N × Fin N))) (w : List (Fin N × Fin N)) :
    lval a (M.flatMap (fun ce' =>
        ((commE1 ce'.2.1 ce'.2.2 w).map (fun t => (ce.1 * ce'.1 * t.1, ce.2 :: t.2))) ++
        ((commE1 ce.2.1 ce.2.2 w).map (fun t => (ce.1 * ce'.1 * t.1, t.2 ++ [ce'.2]))))) =
      ((ce.1 : ℝ) : ℂ) • (Eop a ce.2 * Tsum a M * wordVal a w -
        wordVal a w * (Eop a ce.2 * Tsum a M)) := by
  induction M with
  | nil => simp [lval, Tsum]
  | cons ce' M ihM =>
    rw [List.flatMap_cons, lval_append, lval_append, ihM]
    have h1 : lval a ((commE1 ce'.2.1 ce'.2.2 w).map
        (fun t => (ce.1 * ce'.1 * t.1, ce.2 :: t.2))) =
        ((ce.1 * ce'.1 : ℝ) : ℂ) • (Eop a ce.2 * (Eop a ce'.2 * wordVal a w -
          wordVal a w * Eop a ce'.2)) := by
      have e : (commE1 ce'.2.1 ce'.2.2 w).map (fun t => (ce.1 * ce'.1 * t.1, ce.2 :: t.2)) =
          ((commE1 ce'.2.1 ce'.2.2 w).map (fun t => (t.1, ce.2 :: t.2))).map
            (fun t => (ce.1 * ce'.1 * t.1, t.2)) := by
        rw [List.map_map]
        rfl
      rw [e, lval_scale, lval_consw, commE1_val ha]
    have h2 : lval a ((commE1 ce.2.1 ce.2.2 w).map
        (fun t => (ce.1 * ce'.1 * t.1, t.2 ++ [ce'.2]))) =
        ((ce.1 * ce'.1 : ℝ) : ℂ) • ((Eop a ce.2 * wordVal a w -
          wordVal a w * Eop a ce.2) * Eop a ce'.2) := by
      have e : (commE1 ce.2.1 ce.2.2 w).map (fun t => (ce.1 * ce'.1 * t.1, t.2 ++ [ce'.2])) =
          ((commE1 ce.2.1 ce.2.2 w).map (fun t => (t.1, t.2 ++ [ce'.2]))).map
            (fun t => (ce.1 * ce'.1 * t.1, t.2)) := by
        rw [List.map_map]
        rfl
      rw [e, lval_scale, lval_snocw, commE1_val ha]
    rw [h1, h2]
    have e3 : Eop a ce.2 * (Eop a ce'.2 * wordVal a w - wordVal a w * Eop a ce'.2) +
        (Eop a ce.2 * wordVal a w - wordVal a w * Eop a ce.2) * Eop a ce'.2 =
        Eop a ce.2 * Eop a ce'.2 * wordVal a w - wordVal a w * (Eop a ce.2 * Eop a ce'.2) := by
      noncomm_ring
    have e5 : ((ce.1 * ce'.1 : ℝ) : ℂ) • (Eop a ce.2 * (Eop a ce'.2 * wordVal a w -
          wordVal a w * Eop a ce'.2)) + ((ce.1 * ce'.1 : ℝ) : ℂ) • ((Eop a ce.2 * wordVal a w -
          wordVal a w * Eop a ce.2) * Eop a ce'.2) =
        ((ce.1 * ce'.1 : ℝ) : ℂ) • (Eop a ce.2 * Eop a ce'.2 * wordVal a w -
          wordVal a w * (Eop a ce.2 * Eop a ce'.2)) := by
      rw [← smul_add, e3]
    rw [e5]
    simp only [Tsum, List.map_cons, List.sum_cons]
    push_cast
    simp only [mul_add, add_mul, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_sub, smul_smul]
    abel

private lemma lval_comm1 {a : Fin N → Matrix ι ι ℂ} (ha : IsCARFamily a)
    (L M : List (ℝ × (Fin N × Fin N))) (w : List (Fin N × Fin N)) :
    lval a (L.flatMap (fun ce => M.flatMap (fun ce' =>
      ((commE1 ce'.2.1 ce'.2.2 w).map (fun t => (ce.1 * ce'.1 * t.1, ce.2 :: t.2))) ++
      ((commE1 ce.2.1 ce.2.2 w).map (fun t => (ce.1 * ce'.1 * t.1, t.2 ++ [ce'.2])))))) =
      Tsum a L * Tsum a M * wordVal a w - wordVal a w * (Tsum a L * Tsum a M) := by
  induction L with
  | nil => simp [lval, Tsum]
  | cons ce L ih =>
    rw [List.flatMap_cons, lval_append, ih, lval_comm1_inner ha]
    simp only [Tsum, List.map_cons, List.sum_cons, add_mul, mul_add, Matrix.smul_mul,
      Matrix.mul_smul, smul_sub]
    abel

end CAR

section Main

variable {N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The index type of the Hamiltonian terms. -/
private abbrev Gam (N : ℕ) := (Fin N × Fin N) ⊕ ((Fin N × Fin N) × (Fin N × Fin N))

private noncomputable def coefG (h : Fin N → Fin N → ℝ) (h' : Fin N → Fin N → Fin N → Fin N → ℝ) :
    Gam N → ℝ
  | Sum.inl (p, q) => h p q
  | Sum.inr ((p, q), (r, s)) => |h' p q r s|

/-- The commutator of the operator part of `H_γ` with a word. -/
private def commG (w : List (Fin N × Fin N)) : Gam N → List (ℝ × List (Fin N × Fin N))
  | Sum.inl (p, q) =>
      (Texp p q).flatMap (fun ce => (commE2 ce.2.1 ce.2.2 w).map (fun t => (ce.1 * t.1, t.2)))
  | Sum.inr ((p, q), (r, s)) => (Texp p q).flatMap (fun ce => (Texp r s).flatMap (fun ce' =>
      ((commE1 ce'.2.1 ce'.2.2 w).map (fun t => (ce.1 * ce'.1 * t.1, ce.2 :: t.2))) ++
      ((commE1 ce.2.1 ce.2.2 w).map (fun t => (ce.1 * ce'.1 * t.1, t.2 ++ [ce'.2])))))

private lemma commG_val {a : Fin N → Matrix ι ι ℂ} (ha : IsCARFamily a)
    (h : Fin N → Fin N → ℝ) (h' : Fin N → Fin N → Fin N → Fin N → ℝ) (γ : Gam N)
    (w : List (Fin N × Fin N)) :
    ((coefG h h' γ : ℝ) : ℂ) • lval a (commG w γ) =
      hamTerm a h h' γ * wordVal a w - wordVal a w * hamTerm a h h' γ := by
  rcases γ with ⟨p, q⟩ | ⟨⟨p, q⟩, ⟨r, s⟩⟩
  · simp only [coefG, commG, hamTerm]
    rw [lval_comm2 ha, Texp_val, Matrix.smul_mul, Matrix.mul_smul, smul_sub]
  · simp only [coefG, commG, hamTerm]
    rw [lval_comm1 ha, Texp_val, Texp_val, Matrix.smul_mul, Matrix.mul_smul, smul_sub]

private lemma commG_len (w : List (Fin N × Fin N)) (γ : Gam N) :
    ∀ t ∈ commG w γ, t.2.length = w.length + 1 := by
  rcases γ with ⟨p, q⟩ | ⟨⟨p, q⟩, ⟨r, s⟩⟩
  · intro t ht
    simp only [commG, List.mem_flatMap, List.mem_map] at ht
    obtain ⟨ce, _, t', ht', rfl⟩ := ht
    exact commE2_len _ _ w t' ht'
  · intro t ht
    simp only [commG, List.mem_flatMap, List.mem_append, List.mem_map] at ht
    obtain ⟨ce, _, ce', _, (⟨t', ht', rfl⟩ | ⟨t', ht', rfl⟩)⟩ := ht
    · simp [commE1_len _ _ w t' ht']
    · simp [commE1_len _ _ w t' ht']

/-- One commutator step. -/
private noncomputable def step (h : Fin N → Fin N → ℝ) (h' : Fin N → Fin N → Fin N → Fin N → ℝ)
    (L : List (ℝ × List (Fin N × Fin N))) : List (ℝ × List (Fin N × Fin N)) :=
  (Finset.univ : Finset (Gam N)).toList.flatMap (fun γ => L.flatMap (fun t =>
    (commG t.2 γ).map (fun t' => (coefG h h' γ * t.1 * t'.1, t'.2))))

/-- Level-zero words (padded to length two). -/
private def w0G : Gam N → List (ℝ × List (Fin N × Fin N))
  | Sum.inl (p, q) => (Texp p q).map (fun ce => (ce.1, [(ce.2.1, ce.2.1), ce.2]))
  | Sum.inr ((p, q), (r, s)) =>
      (Texp p q).flatMap (fun ce => (Texp r s).map (fun ce' => (ce.1 * ce'.1, [ce.2, ce'.2])))

private noncomputable def W0 (h : Fin N → Fin N → ℝ) (h' : Fin N → Fin N → Fin N → Fin N → ℝ) :
    List (ℝ × List (Fin N × Fin N)) :=
  (Finset.univ : Finset (Gam N)).toList.flatMap (fun γ =>
    (w0G γ).map (fun t => (coefG h h' γ * t.1, t.2)))

private noncomputable def Wl (h : Fin N → Fin N → ℝ) (h' : Fin N → Fin N → Fin N → Fin N → ℝ) :
    ℕ → List (ℝ × List (Fin N × Fin N))
  | 0 => W0 h h'
  | k + 1 => step h h' (Wl h h' k)

private lemma sum_pair_aux (a : Fin N → Matrix ι ι ℂ) (c : ℝ) (e : Fin N × Fin N)
    (M : List (ℝ × (Fin N × Fin N))) :
    lval a (M.map (fun ce' => (c * ce'.1, [e, ce'.2]))) = ((c : ℝ) : ℂ) • (Eop a e * Tsum a M) := by
  induction M with
  | nil => simp [lval, Tsum]
  | cons ce' M ih =>
    rw [List.map_cons, lval_cons, ih]
    simp only [Tsum, List.map_cons, List.sum_cons, wordVal, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, mul_add, Matrix.mul_smul, smul_add, smul_smul]
    push_cast
    ring_nf

private lemma w0G_val {a : Fin N → Matrix ι ι ℂ} (ha : IsCARFamily a)
    (h : Fin N → Fin N → ℝ) (h' : Fin N → Fin N → Fin N → Fin N → ℝ) (γ : Gam N) :
    ((coefG h h' γ : ℝ) : ℂ) • lval a (w0G γ) = hamTerm a h h' γ := by
  rcases γ with ⟨p, q⟩ | ⟨⟨p, q⟩, ⟨r, s⟩⟩
  · simp only [coefG, w0G, hamTerm]
    rw [Texp_val]
    congr 1
    unfold Tsum lval
    rw [List.map_map]
    congr 1
    apply List.map_congr_left
    intro ce _
    simp only [Function.comp_apply, wordVal, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one]
    rw [Epad ha]
  · simp only [coefG, w0G, hamTerm]
    rw [Texp_val, Texp_val]
    congr 1
    rw [lval_flatMap]
    simp only [sum_pair_aux]
    conv_rhs => rw [Tsum, ← List.sum_map_mul_right]
    congr 1
    apply List.map_congr_left
    intro ce _
    rw [Matrix.smul_mul]

private lemma lval_comm_step {a : Fin N → Matrix ι ι ℂ} (ha : IsCARFamily a)
    (h : Fin N → Fin N → ℝ) (h' : Fin N → Fin N → Fin N → Fin N → ℝ) (γ : Gam N)
    (L : List (ℝ × List (Fin N × Fin N))) :
    lval a (L.flatMap (fun t => (commG t.2 γ).map (fun t' => (coefG h h' γ * t.1 * t'.1, t'.2)))) =
      hamTerm a h h' γ * lval a L - lval a L * hamTerm a h h' γ := by
  induction L with
  | nil => simp [lval]
  | cons t L ih =>
    rw [List.flatMap_cons, lval_append, lval_scale, ih, lval_cons]
    have hc := commG_val ha h h' γ t.2
    have e : ((coefG h h' γ * t.1 : ℝ) : ℂ) • lval a (commG t.2 γ) =
        ((t.1 : ℝ) : ℂ) • (((coefG h h' γ : ℝ) : ℂ) • lval a (commG t.2 γ)) := by
      rw [smul_smul]
      push_cast
      ring_nf
    rw [e, hc]
    simp only [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
    abel

private lemma Wl_val {a : Fin N → Matrix ι ι ℂ} (ha : IsCARFamily a)
    (h : Fin N → Fin N → ℝ) (h' : Fin N → Fin N → Fin N → Fin N → ℝ) (k : ℕ) :
    lval a (Wl h h' k) = nestedComm a h h' k := by
  induction k with
  | zero =>
    simp only [Wl, W0, nestedComm]
    rw [lval_flatMap, Finset.sum_map_toList]
    refine Finset.sum_congr rfl (fun γ _ => ?_)
    rw [lval_scale, w0G_val ha]
  | succ k ih =>
    simp only [Wl, step, nestedComm]
    rw [lval_flatMap, Finset.sum_map_toList]
    refine Finset.sum_congr rfl (fun γ _ => ?_)
    rw [lval_comm_step ha, ih]

private lemma Wl_len (h : Fin N → Fin N → ℝ) (h' : Fin N → Fin N → Fin N → Fin N → ℝ) (k : ℕ) :
    ∀ t ∈ Wl h h' k, t.2.length = k + 2 := by
  induction k with
  | zero =>
    intro t ht
    simp only [Wl, W0, List.mem_flatMap, List.mem_map] at ht
    obtain ⟨γ, _, t', ht', rfl⟩ := ht
    rcases γ with ⟨p, q⟩ | ⟨⟨p, q⟩, ⟨r, s⟩⟩
    · simp only [w0G, List.mem_map] at ht'
      obtain ⟨ce, _, rfl⟩ := ht'
      rfl
    · simp only [w0G, List.mem_flatMap, List.mem_map] at ht'
      obtain ⟨ce, _, ce', _, rfl⟩ := ht'
      rfl
  | succ k ih =>
    intro t ht
    simp only [Wl, step, List.mem_flatMap, List.mem_map] at ht
    obtain ⟨γ, _, t₀, ht₀, t', ht', rfl⟩ := ht
    simp only
    rw [commG_len t₀.2 γ t' ht', ih t₀ ht₀]

private def Dsum (p q : Fin N) (w : List (Fin N × Fin N)) : ℝ :=
  (w.map (fun f => (if q = f.1 then (1:ℝ) else 0) + (if f.2 = p then (1:ℝ) else 0) +
    (if p = f.1 then (1:ℝ) else 0) + (if f.2 = q then (1:ℝ) else 0))).sum

private lemma dsum_nonneg (p q : Fin N) (w : List (Fin N × Fin N)) : 0 ≤ dsum p q w := by
  unfold dsum
  apply List.sum_nonneg
  intro x hx
  simp only [List.mem_map] at hx
  obtain ⟨f, _, rfl⟩ := hx
  have h1 : (0:ℝ) ≤ if q = f.1 then 1 else 0 := by split_ifs <;> norm_num
  have h2 : (0:ℝ) ≤ if f.2 = p then 1 else 0 := by split_ifs <;> norm_num
  linarith

private lemma texp_dsum (p q : Fin N) (w : List (Fin N × Fin N)) :
    ((Texp p q).map (fun ce => dsum ce.2.1 ce.2.2 w)).sum ≤ Dsum p q w := by
  unfold Texp
  split_ifs with hpq
  · subst hpq
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    unfold dsum Dsum
    apply List.sum_le_sum
    intro f _
    have h1 : (0:ℝ) ≤ if p = f.1 then 1 else 0 := by split_ifs <;> norm_num
    have h2 : (0:ℝ) ≤ if f.2 = p then 1 else 0 := by split_ifs <;> norm_num
    linarith
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    unfold dsum Dsum
    rw [← List.sum_map_add]
    apply le_of_eq
    congr 1
    apply List.map_congr_left
    intro f _
    ring

private lemma l1_mapc (c : ℝ) (g : List (Fin N × Fin N) → List (Fin N × Fin N))
    (L : List (ℝ × List (Fin N × Fin N))) :
    l1 (L.map (fun t => (c * t.1, g t.2))) = |c| * l1 L := by
  induction L with
  | nil => simp [l1]
  | cons t L ih =>
    simp only [l1, List.map_cons, List.sum_cons, abs_mul] at ih ⊢
    rw [ih]
    ring

private lemma l1_commG_inl (w : List (Fin N × Fin N)) (p q : Fin N) :
    l1 (commG w (Sum.inl (p, q))) = ((Texp p q).map (fun ce => dsum ce.2.1 ce.2.2 w)).sum := by
  simp only [commG]
  rw [l1_flatMap]
  congr 1
  apply List.map_congr_left
  intro ce hce
  have := l1_mapc ce.1 id (commE2 ce.2.1 ce.2.2 w)
  simp only [id] at this
  rw [this, commE2_l1, Texp_coef p q ce hce, abs_one, one_mul]

private lemma l1_commG_inr (w : List (Fin N × Fin N)) (p q r s : Fin N) :
    l1 (commG w (Sum.inr ((p, q), (r, s)))) ≤ 2 * Dsum r s w + 2 * Dsum p q w := by
  simp only [commG]
  rw [l1_flatMap]
  have hin : ∀ ce ∈ Texp p q, l1 ((Texp r s).flatMap (fun ce' =>
      ((commE1 ce'.2.1 ce'.2.2 w).map (fun t => (ce.1 * ce'.1 * t.1, ce.2 :: t.2))) ++
      ((commE1 ce.2.1 ce.2.2 w).map (fun t => (ce.1 * ce'.1 * t.1, t.2 ++ [ce'.2]))))) =
      ((Texp r s).map (fun ce' => dsum ce'.2.1 ce'.2.2 w)).sum +
        (Texp r s).length * dsum ce.2.1 ce.2.2 w := by
    intro ce hce
    rw [l1_flatMap]
    have e : ∀ ce' ∈ Texp r s, l1 (((commE1 ce'.2.1 ce'.2.2 w).map
        (fun t => (ce.1 * ce'.1 * t.1, ce.2 :: t.2))) ++
        ((commE1 ce.2.1 ce.2.2 w).map (fun t => (ce.1 * ce'.1 * t.1, t.2 ++ [ce'.2])))) =
        dsum ce'.2.1 ce'.2.2 w + dsum ce.2.1 ce.2.2 w := by
      intro ce' hce'
      rw [l1_append, l1_mapc (ce.1 * ce'.1) (fun x => ce.2 :: x),
        l1_mapc (ce.1 * ce'.1) (fun x => x ++ [ce'.2]), commE1_l1, commE1_l1,
        Texp_coef p q ce hce, Texp_coef r s ce' hce']
      simp
    rw [List.map_congr_left e, List.sum_map_add]
    simp
  rw [List.map_congr_left hin, List.sum_map_add]
  have h1 := texp_dsum r s w
  have h2 := texp_dsum p q w
  have hl1 := Texp_length p q
  have hl2 := Texp_length r s
  have hD1 : 0 ≤ ((Texp r s).map (fun ce' => dsum ce'.2.1 ce'.2.2 w)).sum :=
    List.sum_nonneg (fun x hx => by
      simp only [List.mem_map] at hx
      obtain ⟨ce, _, rfl⟩ := hx
      exact dsum_nonneg _ _ _)
  have hD2 : 0 ≤ ((Texp p q).map (fun ce => dsum ce.2.1 ce.2.2 w)).sum :=
    List.sum_nonneg (fun x hx => by
      simp only [List.mem_map] at hx
      obtain ⟨ce, _, rfl⟩ := hx
      exact dsum_nonneg _ _ _)
  simp only [List.map_const', List.sum_replicate, nsmul_eq_mul]
  rw [List.sum_map_mul_left]
  have hl1' : ((Texp p q).length : ℝ) ≤ 2 := by exact_mod_cast hl1
  have hl2' : ((Texp r s).length : ℝ) ≤ 2 := by exact_mod_cast hl2
  have m1 := mul_le_mul hl1' h1 hD1 (by norm_num)
  have m2 := mul_le_mul hl2' h2 hD2 (by norm_num)
  linarith

private lemma Dsum_cons (p q : Fin N) (f : Fin N × Fin N) (w : List (Fin N × Fin N)) :
    Dsum p q (f :: w) = ((if q = f.1 then (1:ℝ) else 0) + (if f.2 = p then (1:ℝ) else 0) +
      (if p = f.1 then (1:ℝ) else 0) + (if f.2 = q then (1:ℝ) else 0)) + Dsum p q w := by
  simp [Dsum]

private lemma Dsum_nil (p q : Fin N) : Dsum p q [] = 0 := by simp [Dsum]

private lemma hterm (h : Fin N → Fin N → ℝ) (G : ℝ) (hR1 : ∀ p, ∑ q, |h p q| ≤ G)
    (hR2 : ∀ q, ∑ p, |h p q| ≤ G) (f : Fin N × Fin N) :
    ∑ pq : Fin N × Fin N, |h pq.1 pq.2| * ((if pq.2 = f.1 then (1:ℝ) else 0) +
      (if f.2 = pq.1 then (1:ℝ) else 0) + (if pq.1 = f.1 then (1:ℝ) else 0) +
      (if f.2 = pq.2 then (1:ℝ) else 0)) ≤ 4 * G := by
  simp only [Fintype.sum_prod_type, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  have h1 := hR2 f.1
  have h2 := hR1 f.2
  have h3 := hR1 f.1
  have h4 := hR2 f.2
  linarith

private lemma hsum_D (h : Fin N → Fin N → ℝ) (G : ℝ) (hR1 : ∀ p, ∑ q, |h p q| ≤ G)
    (hR2 : ∀ q, ∑ p, |h p q| ≤ G) (w : List (Fin N × Fin N)) :
    ∑ pq : Fin N × Fin N, |h pq.1 pq.2| * Dsum pq.1 pq.2 w ≤ 4 * w.length * G := by
  induction w with
  | nil => simp [Dsum_nil]
  | cons f w ih =>
    simp only [Dsum_cons, mul_add, Finset.sum_add_distrib]
    have := hterm h G hR1 hR2 f
    simp only [mul_add, Finset.sum_add_distrib] at this
    simp only [List.length_cons]
    push_cast
    linarith

private lemma hterm'_rs (h' : Fin N → Fin N → Fin N → Fin N → ℝ) (G : ℝ)
    (hR5 : ∀ r, ∑ p, ∑ q, ∑ s, |h' p q r s| ≤ G) (hR6 : ∀ s, ∑ p, ∑ q, ∑ r, |h' p q r s| ≤ G)
    (f : Fin N × Fin N) :
    ∑ γ : (Fin N × Fin N) × (Fin N × Fin N), |h' γ.1.1 γ.1.2 γ.2.1 γ.2.2| *
      ((if γ.2.2 = f.1 then (1:ℝ) else 0) + (if f.2 = γ.2.1 then (1:ℝ) else 0) +
       (if γ.2.1 = f.1 then (1:ℝ) else 0) + (if f.2 = γ.2.2 then (1:ℝ) else 0)) ≤ 4 * G := by
  simp only [Fintype.sum_prod_type, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  have h1 := hR6 f.1
  have h2 := hR5 f.2
  have h3 := hR5 f.1
  have h4 := hR6 f.2
  linarith

private lemma hterm'_pq (h' : Fin N → Fin N → Fin N → Fin N → ℝ) (G : ℝ)
    (hR3 : ∀ p, ∑ q, ∑ r, ∑ s, |h' p q r s| ≤ G) (hR4 : ∀ q, ∑ p, ∑ r, ∑ s, |h' p q r s| ≤ G)
    (f : Fin N × Fin N) :
    ∑ γ : (Fin N × Fin N) × (Fin N × Fin N), |h' γ.1.1 γ.1.2 γ.2.1 γ.2.2| *
      ((if γ.1.2 = f.1 then (1:ℝ) else 0) + (if f.2 = γ.1.1 then (1:ℝ) else 0) +
       (if γ.1.1 = f.1 then (1:ℝ) else 0) + (if f.2 = γ.1.2 then (1:ℝ) else 0)) ≤ 4 * G := by
  simp only [Fintype.sum_prod_type, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  have h1 := hR4 f.1
  have h2 := hR3 f.2
  have h3 := hR3 f.1
  have h4 := hR4 f.2
  linarith

private lemma hsum_D' (h' : Fin N → Fin N → Fin N → Fin N → ℝ) (G : ℝ)
    (hR3 : ∀ p, ∑ q, ∑ r, ∑ s, |h' p q r s| ≤ G) (hR4 : ∀ q, ∑ p, ∑ r, ∑ s, |h' p q r s| ≤ G)
    (hR5 : ∀ r, ∑ p, ∑ q, ∑ s, |h' p q r s| ≤ G) (hR6 : ∀ s, ∑ p, ∑ q, ∑ r, |h' p q r s| ≤ G)
    (w : List (Fin N × Fin N)) :
    ∑ γ : (Fin N × Fin N) × (Fin N × Fin N), |h' γ.1.1 γ.1.2 γ.2.1 γ.2.2| *
      (2 * Dsum γ.2.1 γ.2.2 w + 2 * Dsum γ.1.1 γ.1.2 w) ≤ 16 * w.length * G := by
  induction w with
  | nil => simp [Dsum_nil]
  | cons f w ih =>
    have e : ∀ γ : (Fin N × Fin N) × (Fin N × Fin N), |h' γ.1.1 γ.1.2 γ.2.1 γ.2.2| *
        (2 * Dsum γ.2.1 γ.2.2 (f :: w) + 2 * Dsum γ.1.1 γ.1.2 (f :: w)) =
        2 * (|h' γ.1.1 γ.1.2 γ.2.1 γ.2.2| *
          ((if γ.2.2 = f.1 then (1:ℝ) else 0) + (if f.2 = γ.2.1 then (1:ℝ) else 0) +
           (if γ.2.1 = f.1 then (1:ℝ) else 0) + (if f.2 = γ.2.2 then (1:ℝ) else 0))) +
        2 * (|h' γ.1.1 γ.1.2 γ.2.1 γ.2.2| *
          ((if γ.1.2 = f.1 then (1:ℝ) else 0) + (if f.2 = γ.1.1 then (1:ℝ) else 0) +
           (if γ.1.1 = f.1 then (1:ℝ) else 0) + (if f.2 = γ.1.2 then (1:ℝ) else 0))) +
        |h' γ.1.1 γ.1.2 γ.2.1 γ.2.2| * (2 * Dsum γ.2.1 γ.2.2 w + 2 * Dsum γ.1.1 γ.1.2 w) := by
      intro γ
      rw [Dsum_cons, Dsum_cons]
      ring
    rw [Finset.sum_congr rfl (fun γ _ => e γ), Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]
    have h1 := hterm'_rs h' G hR5 hR6 f
    have h2 := hterm'_pq h' G hR3 hR4 f
    simp only [List.length_cons]
    push_cast
    linarith

/-- The key estimate: the commutators of all `H_γ` with one word. -/
private lemma gam_bound (h : Fin N → Fin N → ℝ) (h' : Fin N → Fin N → Fin N → Fin N → ℝ) (G : ℝ)
    (hR1 : ∀ p, ∑ q, |h p q| ≤ G) (hR2 : ∀ q, ∑ p, |h p q| ≤ G)
    (hR3 : ∀ p, ∑ q, ∑ r, ∑ s, |h' p q r s| ≤ G) (hR4 : ∀ q, ∑ p, ∑ r, ∑ s, |h' p q r s| ≤ G)
    (hR5 : ∀ r, ∑ p, ∑ q, ∑ s, |h' p q r s| ≤ G) (hR6 : ∀ s, ∑ p, ∑ q, ∑ r, |h' p q r s| ≤ G)
    (w : List (Fin N × Fin N)) :
    ∑ γ : Gam N, |coefG h h' γ| * l1 (commG w γ) ≤ 20 * w.length * G := by
  rw [Fintype.sum_sum_type]
  have hA : ∑ pq : Fin N × Fin N, |coefG h h' (Sum.inl pq)| * l1 (commG w (Sum.inl pq)) ≤
      ∑ pq : Fin N × Fin N, |h pq.1 pq.2| * Dsum pq.1 pq.2 w := by
    apply Finset.sum_le_sum
    rintro ⟨p, q⟩ _
    simp only [coefG]
    rw [l1_commG_inl]
    exact mul_le_mul_of_nonneg_left (texp_dsum p q w) (abs_nonneg _)
  have hB : ∑ γ : (Fin N × Fin N) × (Fin N × Fin N), |coefG h h' (Sum.inr γ)| *
      l1 (commG w (Sum.inr γ)) ≤ ∑ γ : (Fin N × Fin N) × (Fin N × Fin N),
        |h' γ.1.1 γ.1.2 γ.2.1 γ.2.2| * (2 * Dsum γ.2.1 γ.2.2 w + 2 * Dsum γ.1.1 γ.1.2 w) := by
    apply Finset.sum_le_sum
    rintro ⟨⟨p, q⟩, ⟨r, s⟩⟩ _
    simp only [coefG, abs_abs]
    exact mul_le_mul_of_nonneg_left (l1_commG_inr w p q r s) (abs_nonneg _)
  have h1 := hsum_D h G hR1 hR2 w
  have h2 := hsum_D' h' G hR3 hR4 hR5 hR6 w
  linarith

private lemma sum_list_comm {α : Type*} [Fintype α] (L : List (ℝ × List (Fin N × Fin N)))
    (F : α → ℝ × List (Fin N × Fin N) → ℝ) :
    ∑ γ, (L.map (F γ)).sum = (L.map (fun t => ∑ γ, F γ t)).sum := by
  induction L with
  | nil => simp
  | cons t L ih => simp [Finset.sum_add_distrib, ih]

private lemma l1_step (h : Fin N → Fin N → ℝ) (h' : Fin N → Fin N → Fin N → Fin N → ℝ) (B : ℝ)
    (L : List (ℝ × List (Fin N × Fin N)))
    (hB : ∀ t ∈ L, ∑ γ : Gam N, |coefG h h' γ| * l1 (commG t.2 γ) ≤ B) :
    l1 (step h h' L) ≤ B * l1 L := by
  unfold step
  rw [l1_flatMap, Finset.sum_map_toList]
  have e : ∀ γ : Gam N, l1 (L.flatMap (fun t => (commG t.2 γ).map
      (fun t' => (coefG h h' γ * t.1 * t'.1, t'.2)))) =
      (L.map (fun t => |t.1| * (|coefG h h' γ| * l1 (commG t.2 γ)))).sum := by
    intro γ
    rw [l1_flatMap]
    congr 1
    apply List.map_congr_left
    intro t _
    have := l1_mapc (coefG h h' γ * t.1) id (commG t.2 γ)
    simp only [id] at this
    rw [this, abs_mul]
    ring
  rw [Finset.sum_congr rfl (fun γ _ => e γ), sum_list_comm]
  unfold l1
  rw [← List.sum_map_mul_left]
  apply List.sum_le_sum
  intro t ht
  rw [← Finset.mul_sum]
  calc |t.1| * ∑ γ : Gam N, |coefG h h' γ| * l1 (commG t.2 γ) ≤ |t.1| * B :=
        mul_le_mul_of_nonneg_left (hB t ht) (abs_nonneg _)
    _ = B * |t.1| := by ring

private lemma l1_w0G (γ : Gam N) : l1 (w0G γ) ≤ 4 := by
  rcases γ with ⟨p, q⟩ | ⟨⟨p, q⟩, ⟨r, s⟩⟩
  · simp only [w0G, l1, List.map_map]
    have e : ((Texp p q).map ((fun t : ℝ × List (Fin N × Fin N) => |t.1|) ∘
        (fun ce => (ce.1, [(ce.2.1, ce.2.1), ce.2])))).sum = (Texp p q).length := by
      rw [List.map_congr_left (g := fun _ => (1:ℝ)) (fun ce hce => by
        simp [Texp_coef p q ce hce])]
      simp
    rw [e]
    have := Texp_length p q
    have : ((Texp p q).length : ℝ) ≤ 2 := by exact_mod_cast this
    linarith
  · simp only [w0G]
    rw [l1_flatMap]
    have e : ∀ ce ∈ Texp p q, l1 ((Texp r s).map (fun ce' => (ce.1 * ce'.1, [ce.2, ce'.2]))) =
        (Texp r s).length := by
      intro ce hce
      simp only [l1, List.map_map]
      rw [List.map_congr_left (g := fun _ => (1:ℝ)) (fun ce' hce' => by
        simp [Texp_coef p q ce hce, Texp_coef r s ce' hce'])]
      simp
    rw [List.map_congr_left e]
    simp only [List.map_const', List.sum_replicate, nsmul_eq_mul]
    have h1 : ((Texp p q).length : ℝ) ≤ 2 := by exact_mod_cast Texp_length p q
    have h2 : ((Texp r s).length : ℝ) ≤ 2 := by exact_mod_cast Texp_length r s
    have h0 : (0:ℝ) ≤ (Texp r s).length := Nat.cast_nonneg _
    nlinarith

private lemma l1_W0 (h : Fin N → Fin N → ℝ) (h' : Fin N → Fin N → Fin N → Fin N → ℝ) (G : ℝ)
    (hR1 : ∀ p, ∑ q, |h p q| ≤ G) (hR3 : ∀ p, ∑ q, ∑ r, ∑ s, |h' p q r s| ≤ G) :
    l1 (W0 h h') ≤ 8 * N * G := by
  unfold W0
  rw [l1_flatMap, Finset.sum_map_toList]
  have e : ∀ γ : Gam N, l1 ((w0G γ).map (fun t => (coefG h h' γ * t.1, t.2))) =
      |coefG h h' γ| * l1 (w0G γ) := by
    intro γ
    have := l1_mapc (coefG h h' γ) id (w0G γ)
    simpa only [id] using this
  rw [Finset.sum_congr rfl (fun γ _ => e γ)]
  calc ∑ γ : Gam N, |coefG h h' γ| * l1 (w0G γ) ≤ ∑ γ : Gam N, |coefG h h' γ| * 4 :=
        Finset.sum_le_sum (fun γ _ => mul_le_mul_of_nonneg_left (l1_w0G γ) (abs_nonneg _))
    _ = 4 * ∑ γ : Gam N, |coefG h h' γ| := by rw [Finset.mul_sum]; congr 1; ext γ; ring
    _ ≤ 4 * (2 * N * G) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        rw [Fintype.sum_sum_type]
        have hA : ∑ pq : Fin N × Fin N, |coefG h h' (Sum.inl pq)| ≤ N * G := by
          simp only [coefG, Fintype.sum_prod_type]
          calc ∑ p : Fin N, ∑ q : Fin N, |h p q| ≤ ∑ _p : Fin N, G :=
                Finset.sum_le_sum (fun p _ => hR1 p)
            _ = N * G := by simp
        have hB : ∑ γ : (Fin N × Fin N) × (Fin N × Fin N), |coefG h h' (Sum.inr γ)| ≤ N * G := by
          simp only [coefG, abs_abs, Fintype.sum_prod_type]
          calc ∑ p : Fin N, ∑ q : Fin N, ∑ r : Fin N, ∑ s : Fin N, |h' p q r s| ≤
                ∑ _p : Fin N, G := Finset.sum_le_sum (fun p _ => hR3 p)
            _ = N * G := by simp
        linarith
    _ = 8 * N * G := by ring

private lemma Wl_l1 (h : Fin N → Fin N → ℝ) (h' : Fin N → Fin N → Fin N → Fin N → ℝ) (G : ℝ)
    (hG : 0 ≤ G)
    (hR1 : ∀ p, ∑ q, |h p q| ≤ G) (hR2 : ∀ q, ∑ p, |h p q| ≤ G)
    (hR3 : ∀ p, ∑ q, ∑ r, ∑ s, |h' p q r s| ≤ G) (hR4 : ∀ q, ∑ p, ∑ r, ∑ s, |h' p q r s| ≤ G)
    (hR5 : ∀ r, ∑ p, ∑ q, ∑ s, |h' p q r s| ≤ G) (hR6 : ∀ s, ∑ p, ∑ q, ∑ r, |h' p q r s| ≤ G)
    (k : ℕ) :
    l1 (Wl h h' k) ≤ 8 * N * G * (20 * G) ^ k * (Nat.factorial (k + 1) : ℝ) := by
  induction k with
  | zero =>
    simp only [Wl, pow_zero, mul_one, zero_add, Nat.factorial_one, Nat.cast_one]
    exact l1_W0 h h' G hR1 hR3
  | succ k ih =>
    simp only [Wl]
    have hB : ∀ t ∈ Wl h h' k, ∑ γ : Gam N, |coefG h h' γ| * l1 (commG t.2 γ) ≤
        20 * ((k + 2 : ℕ) : ℝ) * G := by
      intro t ht
      have := gam_bound h h' G hR1 hR2 hR3 hR4 hR5 hR6 t.2
      rw [Wl_len h h' k t ht] at this
      exact this
    calc l1 (step h h' (Wl h h' k)) ≤ 20 * ((k + 2 : ℕ) : ℝ) * G * l1 (Wl h h' k) :=
          l1_step h h' _ _ hB
      _ ≤ 20 * ((k + 2 : ℕ) : ℝ) * G * (8 * N * G * (20 * G) ^ k * (Nat.factorial (k + 1) : ℝ)) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
      _ = 8 * N * G * (20 * G) ^ (k + 1) * (Nat.factorial (k + 1 + 1) : ℝ) := by
          rw [Nat.factorial_succ (k + 1)]
          push_cast
          ring

/-- `E_xy` in terms of `T` and `S`. -/
private noncomputable def Eexp (x y : Fin N) : List (ℝ × (Bool × Fin N × Fin N)) :=
  if x = y then [(1, (true, x, x))] else [(1 / 2, (true, x, y)), (1 / 2, (false, x, y))]

private lemma Eexp_val (a : Fin N → Matrix ι ι ℂ) (x y : Fin N) :
    Eop a (x, y) = ((Eexp x y).map (fun cf => ((cf.1 : ℝ) : ℂ) • factorOp a cf.2)).sum := by
  unfold Eexp
  split_ifs with hxy
  · subst hxy
    simp [factorOp, opT, Eop]
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, factorOp,
      opT, opS, if_neg hxy, Eop]
    push_cast
    rw [← smul_add]
    have : (a x)ᴴ * a y + (a y)ᴴ * a x + ((a x)ᴴ * a y - (a y)ᴴ * a x) =
        (2 : ℂ) • ((a x)ᴴ * a y) := by
      rw [two_smul]
      abel
    rw [this, smul_smul]
    norm_num

private lemma Eexp_l1 (x y : Fin N) : ((Eexp x y).map (fun cf => |cf.1|)).sum = 1 := by
  unfold Eexp
  split_ifs <;> norm_num

/-- Expansion of an `E`-word into products of `T`'s and `S`'s. -/
private noncomputable def conv : List (Fin N × Fin N) → List (ℝ × List (Bool × Fin N × Fin N))
  | [] => [(1, [])]
  | e :: rest => (Eexp e.1 e.2).flatMap (fun cf => (conv rest).map
      (fun t => (cf.1 * t.1, cf.2 :: t.2)))

private noncomputable def fval (a : Fin N → Matrix ι ι ℂ)
    (L : List (ℝ × List (Bool × Fin N × Fin N))) : Matrix ι ι ℂ :=
  (L.map (fun t => ((t.1 : ℝ) : ℂ) • (t.2.map (factorOp a)).prod)).sum

private lemma fval_append (a : Fin N → Matrix ι ι ℂ) (L₁ L₂ : List (ℝ × List (Bool × Fin N × Fin N))) :
    fval a (L₁ ++ L₂) = fval a L₁ + fval a L₂ := by simp [fval]

private lemma fval_flatMap {α : Type*} (a : Fin N → Matrix ι ι ℂ) (L : List α)
    (f : α → List (ℝ × List (Bool × Fin N × Fin N))) :
    fval a (L.flatMap f) = (L.map (fun x => fval a (f x))).sum := by
  induction L with
  | nil => rfl
  | cons x L ih => simp [List.flatMap_cons, fval_append, ih]

private lemma fval_consmap (a : Fin N → Matrix ι ι ℂ) (c : ℝ) (f : Bool × Fin N × Fin N)
    (L : List (ℝ × List (Bool × Fin N × Fin N))) :
    fval a (L.map (fun t => (c * t.1, f :: t.2))) =
      ((c : ℝ) : ℂ) • (factorOp a f * fval a L) := by
  induction L with
  | nil => simp [fval]
  | cons t L ih =>
    simp only [List.map_cons, fval, List.sum_cons] at ih ⊢
    rw [ih]
    simp only [List.prod_cons, mul_add, Matrix.mul_smul, smul_add, smul_smul]
    push_cast
    ring_nf

private lemma conv_val (a : Fin N → Matrix ι ι ℂ) (w : List (Fin N × Fin N)) :
    wordVal a w = fval a (conv w) := by
  induction w with
  | nil => simp [wordVal, conv, fval]
  | cons e rest ih =>
    simp only [conv]
    rw [fval_flatMap]
    simp only [fval_consmap]
    simp only [wordVal, List.map_cons, List.prod_cons] at ih ⊢
    rw [ih]
    conv_lhs => rw [show e = (e.1, e.2) from rfl, Eexp_val a e.1 e.2]
    rw [← List.sum_map_mul_right]
    congr 1
    apply List.map_congr_left
    intro cf _
    rw [Matrix.smul_mul]

private lemma conv_len (w : List (Fin N × Fin N)) : ∀ t ∈ conv w, t.2.length = w.length := by
  induction w with
  | nil => simp [conv]
  | cons e rest ih =>
    intro t ht
    simp only [conv, List.mem_flatMap, List.mem_map] at ht
    obtain ⟨cf, _, t', ht', rfl⟩ := ht
    simp [ih t' ht']

private lemma sum_flatMap_real {α : Type*} (L : List α) (f : α → List ℝ) :
    (L.flatMap f).sum = (L.map (fun x => (f x).sum)).sum := by
  induction L with
  | nil => rfl
  | cons x L ih => simp [List.flatMap_cons, ih]

private lemma conv_l1 (w : List (Fin N × Fin N)) : ((conv w).map (fun t => |t.1|)).sum = 1 := by
  induction w with
  | nil => simp [conv]
  | cons e rest ih =>
    simp only [conv, List.map_flatMap, List.map_map]
    rw [sum_flatMap_real]
    have e1 : ∀ cf ∈ Eexp e.1 e.2, ((conv rest).map ((fun t : ℝ × List (Bool × Fin N × Fin N) =>
        |t.1|) ∘ (fun t => (cf.1 * t.1, cf.2 :: t.2)))).sum = |cf.1| := by
      intro cf _
      have : ((fun t : ℝ × List (Bool × Fin N × Fin N) => |t.1|) ∘
          (fun t => (cf.1 * t.1, cf.2 :: t.2))) =
          (fun t : ℝ × List (Bool × Fin N × Fin N) => |cf.1| * |t.1|) := by
        funext t
        simp [abs_mul]
      rw [this, List.sum_map_mul_left, ih, mul_one]
    rw [List.map_congr_left e1, Eexp_l1]

private lemma fval_scale (a : Fin N → Matrix ι ι ℂ) (c : ℝ)
    (L : List (ℝ × List (Bool × Fin N × Fin N))) :
    fval a (L.map (fun t => (c * t.1, t.2))) = ((c : ℝ) : ℂ) • fval a L := by
  induction L with
  | nil => simp [fval]
  | cons t L ih =>
    simp only [List.map_cons, fval, List.sum_cons] at ih ⊢
    rw [ih, smul_add, smul_smul]
    push_cast
    ring_nf

private lemma final_val (a : Fin N → Matrix ι ι ℂ) (L : List (ℝ × List (Fin N × Fin N))) :
    fval a (L.flatMap (fun t => (conv t.2).map (fun t' => (t.1 * t'.1, t'.2)))) = lval a L := by
  induction L with
  | nil => simp [fval, lval]
  | cons t L ih =>
    rw [List.flatMap_cons, fval_append, ih, fval_scale, ← conv_val, lval_cons]

private lemma final_l1 (L : List (ℝ × List (Fin N × Fin N))) :
    ((L.flatMap (fun t => (conv t.2).map (fun t' => (t.1 * t'.1, t'.2)))).map
      (fun t => |t.1|)).sum = l1 L := by
  induction L with
  | nil => simp [l1]
  | cons t L ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih]
    simp only [l1, List.map_cons, List.sum_cons]
    congr 1
    rw [List.map_map]
    have : ((fun t' : ℝ × List (Bool × Fin N × Fin N) => |t'.1|) ∘
        (fun t' => (t.1 * t'.1, t'.2))) =
        (fun t' : ℝ × List (Bool × Fin N × Fin N) => |t.1| * |t'.1|) := by
      funext t'
      simp [abs_mul]
    rw [this, List.sum_map_mul_left, conv_l1, mul_one]

end Main

theorem solution (d : ℕ) (hd : 1 ≤ d) (C : ℝ) (hC : 0 < C) (k : ℕ) :
    ∃ Ck : ℝ, 0 < Ck ∧
      ∀ (N : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (a : Fin N → Matrix ι ι ℂ),
        IsCARFamily a →
        ∀ (h : Fin N → Fin N → ℝ) (h' : Fin N → Fin N → Fin N → Fin N → ℝ),
          CoeffRowSums d C h h' →
          ∃ terms : List (ℝ × List (Bool × Fin N × Fin N)),
            (∀ t ∈ terms, t.2.length = k + 2) ∧
            nestedComm a h h' k =
              (terms.map (fun t => ((t.1 : ℝ) : ℂ) • (t.2.map (factorOp a)).prod)).sum ∧
            (terms.map (fun t => |t.1|)).sum ≤
              Ck * 8 ^ k * (Nat.factorial (k + 1) : ℝ) * N * gd d N ^ (k + 1) := by
  refine ⟨8 * C ^ (k + 1) * (5 / 2) ^ k, by positivity, ?_⟩
  intro N ι _ _ a ha h h' hrow
  obtain ⟨hR1, hR2, hR3, hR4, hR5, hR6⟩ := hrow
  have hgd : 0 ≤ gd d N := by
    unfold gd
    split_ifs
    · rcases Nat.eq_zero_or_pos N with h0 | hpos
      · simp [h0]
      · exact Real.log_nonneg (by exact_mod_cast hpos)
    · positivity
  have hG0 : 0 ≤ C * gd d N := by positivity
  refine ⟨(Wl h h' k).flatMap (fun t => (conv t.2).map (fun t' => (t.1 * t'.1, t'.2))),
    ?_, ?_, ?_⟩
  · intro t ht
    simp only [List.mem_flatMap, List.mem_map] at ht
    obtain ⟨t₀, ht₀, t', ht', rfl⟩ := ht
    simp only
    rw [conv_len _ t' ht', Wl_len h h' k t₀ ht₀]
  · rw [← Wl_val ha h h' k, ← final_val a (Wl h h' k)]
    rfl
  · rw [final_l1]
    have hb := Wl_l1 h h' (C * gd d N) hG0 hR1 hR2 hR3 hR4 hR5 hR6 k
    calc l1 (Wl h h' k) ≤ 8 * N * (C * gd d N) * (20 * (C * gd d N)) ^ k *
          (Nat.factorial (k + 1) : ℝ) := hb
      _ = 8 * C ^ (k + 1) * (5 / 2) ^ k * 8 ^ k * (Nat.factorial (k + 1) : ℝ) * N *
          gd d N ^ (k + 1) := by
        rw [mul_pow, mul_pow, show (20 : ℝ) ^ k = (5 / 2) ^ k * 8 ^ k by
          rw [← mul_pow]; norm_num]
        ring
