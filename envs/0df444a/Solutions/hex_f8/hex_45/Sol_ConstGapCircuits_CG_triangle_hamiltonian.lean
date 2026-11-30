-- Prove2me | solution 1 for ConstGapCircuits.CG.triangle_hamiltonian
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:16:56.065613+00:00
-- url     : https://prove2.me/submissions/fe6b558d-a6d9-4864-889b-62182345ae69

import Definitions.hex_f5.hex_55.Def_ConstGapCircuits_CG_pauliComb

open scoped ComplexOrder
open Matrix

namespace ConstGapCircuits.CG.TRIAux
open ConstGapCircuits ConstGapCircuits.CG



theorem letterAnti_comm (a b : Fin 4) : letterAnti a b = letterAnti b a := by
  revert a b; decide

theorem letterMul_comm (a b : Fin 4) : letterMul a b = letterMul b a := by
  revert a b; decide

theorem letterMul_cancel (a b : Fin 4) : letterMul a (letterMul a b) = b := by
  revert a b; decide

theorem letterAnti_mul_right (a b : Fin 4) : letterAnti a (letterMul a b) = letterAnti a b := by
  revert a b; decide

theorem letterAnti_self (a : Fin 4) : letterAnti a a = false := by
  revert a; decide

theorem letterMul_eq_zero (a b : Fin 4) : letterMul a b = 0 ↔ a = b := by
  revert a b; decide

theorem letterAnti_zero_left (b : Fin 4) : letterAnti 0 b = false := by
  revert b; decide

theorem letter_sign_sum (a : Fin 4) :
    (∑ b : Fin 4, (if letterAnti a b = true then (-1 : ℤ) else 1)) = if a = 0 then 4 else 0 := by
  revert a; decide


variable {n d : ℕ}

theorem anti_comm (p q : Fin n → Fin 4) : anti p q ↔ anti q p := by
  unfold anti; simp only [letterAnti_comm (p _)]

theorem pmul_comm (p q : Fin n → Fin 4) : pmul p q = pmul q p := by
  funext i; simp [pmul, letterMul_comm]

theorem pmul_cancel (p q : Fin n → Fin 4) : pmul p (pmul p q) = q := by
  funext i; simp [pmul, letterMul_cancel]

theorem anti_pmul_right (p q : Fin n → Fin 4) : anti p (pmul p q) ↔ anti p q := by
  unfold anti pmul; simp only [letterAnti_mul_right]

theorem not_anti_self (p : Fin n → Fin 4) : ¬ anti p p := by
  unfold anti; simp [letterAnti_self]

theorem anti_zero_left (q : Fin n → Fin 4) : ¬ anti 0 q := by
  unfold anti; simp [letterAnti_zero_left]

theorem ne_zero_of_anti_left {p q : Fin n → Fin 4} (h : anti p q) : p ≠ 0 := by
  rintro rfl; exact anti_zero_left q h

theorem ne_zero_of_anti_right {p q : Fin n → Fin 4} (h : anti p q) : q ≠ 0 :=
  ne_zero_of_anti_left ((anti_comm p q).1 h)

theorem pmul_eq_zero_iff (p q : Fin n → Fin 4) : pmul p q = 0 ↔ p = q := by
  constructor
  · intro h; funext i
    have := congrFun h i
    simpa [pmul, letterMul_eq_zero] using this
  · rintro rfl; funext i; simp [pmul, (letterMul_eq_zero _ _).2 rfl]

theorem pmul_ne_zero_of_anti {p q : Fin n → Fin 4} (h : anti p q) : pmul p q ≠ 0 := by
  intro h0; rw [pmul_eq_zero_iff] at h0; subst h0; exact not_anti_self p h

theorem anti_pmul_left (p q : Fin n → Fin 4) : anti q (pmul p q) ↔ anti p q := by
  rw [pmul_comm, anti_pmul_right, anti_comm]

open Classical in
theorem card_anti (p : Fin n → Fin 4) (hp : p ≠ 0) :
    (Finset.univ.filter (fun q => anti p q)).card = 2 * 4 ^ (n - 1) := by
  obtain ⟨i0, hi0⟩ : ∃ i, p i ≠ 0 := by
    by_contra h; push Not at h; exact hp (funext h)
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.2 (fun h => by subst h; exact i0.elim0)
  have hsign : ∀ q : Fin n → Fin 4, (if anti p q then (-1 : ℤ) else 1) =
      ∏ i, (if letterAnti (p i) (q i) = true then (-1 : ℤ) else 1) := by
    intro q
    rw [← Finset.prod_filter, Finset.prod_const]
    unfold anti
    rcases Nat.even_or_odd ((Finset.univ.filter fun i => letterAnti (p i) (q i) = true).card) with h | h
    · rw [if_neg (Nat.not_odd_iff_even.2 h), h.neg_one_pow]
    · rw [if_pos h, h.neg_one_pow]
  have hsum : (∑ q : Fin n → Fin 4, (if anti p q then (-1 : ℤ) else 1)) = 0 := by
    simp_rw [hsign]
    rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum (fun _ => (Finset.univ : Finset (Fin 4)))
      (fun i b => if letterAnti (p i) b = true then (-1 : ℤ) else 1)]
    apply Finset.prod_eq_zero (Finset.mem_univ i0)
    rw [letter_sign_sum, if_neg hi0]
  rw [Finset.sum_ite] at hsum
  simp only [Finset.sum_const, nsmul_eq_mul, mul_neg, mul_one] at hsum
  have htot := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun q => anti p q)
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at htot
  have h4 : (4 : ℕ) ^ n = 4 * 4 ^ (n - 1) := by
    rw [← pow_succ']; congr 1; omega
  omega

attribute [local instance] Classical.propDecidable


noncomputable def S (g : (Fin n → Fin 4) → (Fin n → Fin 4) → Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  ∑ p, ∑ q, if anti p q then g p q else 0

theorem S_add (g h : (Fin n → Fin 4) → (Fin n → Fin 4) → Matrix (Fin d) (Fin d) ℂ) :
    S (fun p q => g p q + h p q) = S g + S h := by
  unfold S
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  split_ifs <;> simp

theorem S_smul (c : ℂ) (g : (Fin n → Fin 4) → (Fin n → Fin 4) → Matrix (Fin d) (Fin d) ℂ) :
    S (fun p q => c • g p q) = c • S g := by
  unfold S
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  split_ifs <;> simp

theorem S_swap (g : (Fin n → Fin 4) → (Fin n → Fin 4) → Matrix (Fin d) (Fin d) ℂ) :
    S (fun p q => g q p) = S g := by
  unfold S
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases h : anti a b
  · rw [if_pos ((anti_comm b a).2 h), if_pos h]
  · rw [if_neg (fun h' => h ((anti_comm b a).1 h')), if_neg h]

theorem S_mul (g : (Fin n → Fin 4) → (Fin n → Fin 4) → Matrix (Fin d) (Fin d) ℂ) :
    S (fun p q => g p (pmul p q)) = S g := by
  unfold S
  refine Finset.sum_congr rfl fun p _ => ?_
  let e : (Fin n → Fin 4) ≃ (Fin n → Fin 4) :=
    ⟨pmul p, pmul p, fun q => pmul_cancel p q, fun q => pmul_cancel p q⟩
  refine Fintype.sum_equiv e _ _ fun q => ?_
  show _ = if anti p (pmul p q) then g p (pmul p q) else 0
  by_cases h : anti p q
  · rw [if_pos h, if_pos ((anti_pmul_right p q).2 h)]
  · rw [if_neg h, if_neg (fun h' => h ((anti_pmul_right p q).1 h'))]

theorem S_left (F : (Fin n → Fin 4) → Matrix (Fin d) (Fin d) ℂ) (hF0 : F 0 = 0) :
    S (fun p _ => F p) = ((2 * 4 ^ (n - 1) : ℕ) : ℂ) • ∑ p, F p := by
  unfold S
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hp : p = 0
  · subst hp; simp [hF0]
  · rw [← Finset.sum_filter, Finset.sum_const, card_anti p hp]
    rw [Nat.cast_smul_eq_nsmul]

theorem proj_prod_psd (A B : Matrix (Fin d) (Fin d) ℂ) (hA : A * A = A ∧ A.IsHermitian)
    (hB : B * B = B ∧ B.IsHermitian) (hAB : A * B = B * A) : (A * B).PosSemidef := by
  have h : A * B = (B * A)ᴴ * (B * A) := by
    rw [conjTranspose_mul, hA.2.eq, hB.2.eq]
    calc A * B = A * A * B := by rw [hA.1]
      _ = A * B * A := by simp only [mul_assoc]; rw [hAB]
      _ = A * (B * B) * A := by rw [hB.1]
      _ = A * B * (B * A) := by simp only [mul_assoc]
  rw [h]; exact posSemidef_conjTranspose_mul_self _

theorem tri_expand (a b c : Matrix (Fin d) (Fin d) ℂ) (ha : a * a = a) (hb : b * b = b)
    (hc : c * c = c) :
    (a + b + c) ^ 2 - (a + b + c) = a * b + b * a + a * c + c * a + b * c + c * b := by
  rw [sq]
  simp only [add_mul, mul_add]
  rw [ha, hb, hc]
  abel

theorem main_full (hn : 1 ≤ n) (F : (Fin n → Fin 4) → Matrix (Fin d) (Fin d) ℂ)
    (hF0 : F 0 = 0)
    (hF : ∀ p, F p * F p = F p ∧ (F p).IsHermitian)
    (hcomm : ∀ p q, ¬ anti p q → F p * F q = F q * F p) (lam : ℝ)
    (hloc : ∀ p q, anti p q →
      ((F p + F q + F (pmul p q)) ^ 2 - (lam : ℂ) • (F p + F q + F (pmul p q))).PosSemidef) :
    ((∑ p, F p) ^ 2 - ((1 + (4 : ℝ) ^ (n - 1) * (lam - 1) : ℝ) : ℂ) • ∑ p, F p).PosSemidef := by
  set H := ∑ p, F p with hH
  set X : Matrix (Fin d) (Fin d) ℂ :=
    ∑ p, ∑ q, if p ≠ q ∧ ¬ anti p q then F p * F q else 0 with hX
  set A : Matrix (Fin d) (Fin d) ℂ := S (fun p q => F p * F q) with hA
  set T : (Fin n → Fin 4) → (Fin n → Fin 4) → Matrix (Fin d) (Fin d) ℂ :=
    fun p q => F p + F q + F (pmul p q) with hT
  set Y : Matrix (Fin d) (Fin d) ℂ := S (fun p q => T p q ^ 2 - (lam : ℂ) • T p q) with hY
  have h1 : H ^ 2 = H + X + A := by
    have this : ∀ p q, F p * F q = (if p = q then F q else 0) +
        (if p ≠ q ∧ ¬ anti p q then F p * F q else 0) + (if anti p q then F p * F q else 0) := by
      intro p q
      by_cases hpq : p = q
      · subst hpq; simp [not_anti_self, (hF p).1]
      · by_cases ha : anti p q
        · simp [hpq, ha]
        · simp [hpq, ha]
    rw [sq, hH, Finset.sum_mul_sum]
    rw [Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => this p q]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rfl
  have hXpsd : X.PosSemidef := by
    refine posSemidef_sum _ fun p _ => posSemidef_sum _ fun q _ => ?_
    split_ifs with h
    · exact proj_prod_psd _ _ (hF p) (hF q) (hcomm p q h.2)
    · exact PosSemidef.zero
  have hYpsd : Y.PosSemidef := by
    refine posSemidef_sum _ fun p _ => posSemidef_sum _ fun q _ => ?_
    split_ifs with h
    · exact hloc p q h
    · exact PosSemidef.zero
  have hsix : S (fun p q => T p q ^ 2 - T p q) = (6 : ℂ) • A := by
    have e1 : (fun p q => T p q ^ 2 - T p q) = fun p q =>
        F p * F q + F q * F p + F p * F (pmul p q) + F (pmul p q) * F p +
          F q * F (pmul p q) + F (pmul p q) * F q := by
      funext p q; exact tri_expand _ _ _ (hF p).1 (hF q).1 (hF _).1
    rw [e1]
    simp only [S_add]
    have s2 : S (fun p q => F q * F p) = A := S_swap (fun p q => F p * F q)
    have s3 : S (fun p q => F p * F (pmul p q)) = A := S_mul (fun p q => F p * F q)
    have s4 : S (fun p q => F (pmul p q) * F p) = A := by
      rw [S_mul (fun p q => F q * F p)]; exact s2
    have s5 : S (fun p q => F q * F (pmul p q)) = A := by
      rw [← S_swap]; simp only [pmul_comm _ _]; exact s3
    have s6 : S (fun p q => F (pmul p q) * F q) = A := by
      rw [← S_swap]; simp only [pmul_comm _ _]; exact s4
    rw [s2, s3, s4, s5, s6]
    module
  have hTsum : S T = ((6 * 4 ^ (n - 1) : ℕ) : ℂ) • H := by
    have : S T = S (fun p _ => F p) + S (fun _ q => F q) + S (fun p q => F (pmul p q)) := by
      rw [← S_add, ← S_add]
    rw [this]
    have l1 := S_left F hF0
    have l2 : S (fun (_ : Fin n → Fin 4) q => F q) = ((2 * 4 ^ (n - 1) : ℕ) : ℂ) • H := by
      rw [← S_swap]; exact l1
    have l3 : S (fun p q => F (pmul p q)) = ((2 * 4 ^ (n - 1) : ℕ) : ℂ) • H := by
      rw [S_mul (fun _ q => F q)]; exact l2
    rw [l1, l2, l3]
    push_cast
    module
  have hsplit : S (fun p q => T p q ^ 2 - T p q) = Y + ((lam : ℂ) - 1) • S T := by
    rw [hY, ← S_smul, ← S_add]
    congr 1; funext p q; module
  have h6 : (6 : ℂ) • A = Y + (((lam : ℂ) - 1) * ((6 * 4 ^ (n - 1) : ℕ) : ℂ)) • H := by
    rw [← hsix, hsplit, hTsum, smul_smul]
  have key : H ^ 2 - ((1 + (4 : ℝ) ^ (n - 1) * (lam - 1) : ℝ) : ℂ) • H =
      X + ((1 / 6 : ℝ) : ℂ) • Y := by
    have hA' : A = ((1 / 6 : ℝ) : ℂ) • Y + (((4 : ℝ) ^ (n - 1) * (lam - 1) : ℝ) : ℂ) • H := by
      have : A = ((1 / 6 : ℂ)) • ((6 : ℂ) • A) := by rw [smul_smul]; norm_num
      rw [this, h6]
      push_cast
      module
    rw [h1, hA']
    push_cast
    module
  rw [key]
  refine hXpsd.add (hYpsd.smul ?_)
  exact Complex.zero_le_real.mpr (by norm_num)


end ConstGapCircuits.CG.TRIAux

open ConstGapCircuits

theorem solution (n : ℕ) (hn : 1 ≤ n) {d : ℕ}
    (F : (Fin n → Fin 4) → Matrix (Fin d) (Fin d) ℂ)
    (hF : ∀ p, F p * F p = F p ∧ (F p).IsHermitian)
    (hcomm : ∀ p q, ¬ CG.anti p q → F p * F q = F q * F p) (lam : ℝ)
    (hloc : ∀ p q, CG.anti p q →
      ((F p + F q + F (CG.pmul p q)) ^ 2 - (lam : ℂ) • (F p + F q + F (CG.pmul p q))).PosSemidef) :
    ((∑ p : PauliIndex n, F p.val) ^ 2 -
      ((1 + (4 : ℝ) ^ (n - 1) * (lam - 1) : ℝ) : ℂ) • ∑ p : PauliIndex n, F p.val).PosSemidef := by
  classical
  set G : (Fin n → Fin 4) → Matrix (Fin d) (Fin d) ℂ := fun p => if p = 0 then 0 else F p with hG
  have hsum : ∑ p : PauliIndex n, F p.val = ∑ p, G p := by
    rw [hG, Finset.sum_ite, Finset.sum_const_zero, zero_add]
    exact (Finset.sum_subtype _ (fun x => by simp) F).symm
  rw [hsum]
  have hGa : ∀ p q, CG.anti p q → G p = F p ∧ G q = F q ∧ G (CG.pmul p q) = F (CG.pmul p q) := by
    intro p q h
    refine ⟨?_, ?_, ?_⟩
    · simp [hG, CG.TRIAux.ne_zero_of_anti_left h]
    · simp [hG, CG.TRIAux.ne_zero_of_anti_right h]
    · simp [hG, CG.TRIAux.pmul_ne_zero_of_anti h]
  refine CG.TRIAux.main_full hn G (by simp [hG]) ?_ ?_ lam ?_
  · intro p
    by_cases hp : p = 0
    · simp [hG, hp]
    · simp only [hG, if_neg hp]; exact hF p
  · intro p q h
    by_cases hp : p = 0
    · simp [hG, hp]
    by_cases hq : q = 0
    · simp [hG, hq]
    simp only [hG, if_neg hp, if_neg hq]; exact hcomm p q h
  · intro p q h
    obtain ⟨h1, h2, h3⟩ := hGa p q h
    rw [h1, h2, h3]; exact hloc p q h
