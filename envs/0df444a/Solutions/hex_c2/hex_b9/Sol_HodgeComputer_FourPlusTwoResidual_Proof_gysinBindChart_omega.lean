-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_omega
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T18:33:47.499151+00:00
-- url     : https://prove2.me/submissions/2a1177d7-d700-4d52-b544-d05b5b2c9ea9

import Definitions.hex_24.hex_da.Def_HodgeComputerFPT_GysinBindChart_Core
import Theorems.hex_d8.hex_a3.Thm_HodgeComputer_FourPlusTwoResidual_Proof_gysinBindChart_part1

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace Limits
open HodgeComputer.CechDeRham FptCech FptNormContactMap FptNormContactSeed FptGysinClass FptGysinBindAlg

namespace FptGysinBindChart

private lemma kaehler_D_R1 (a : R1) :
    KaehlerDifferential.D K R1 a = derR1 a • KaehlerDifferential.D K R1 tParamR1 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_part1.kaehler_D_R1 a
private lemma derR1Poly_coeff (P : MvPolynomial (Fin 4) R1) (m : Fin 4 →₀ ℕ) :
    (derR1Poly P).coeff m = derR1 (P.coeff m) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_part1.derR1Poly_coeff P m
private lemma derR1Poly_isHomogeneous {d : ℕ} {P : MvPolynomial (Fin 4) R1} (hP : P.IsHomogeneous d) :
    (derR1Poly P).IsHomogeneous d :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_part1.derR1Poly_isHomogeneous hP
private lemma derR1Poly_map_K (P : MvPolynomial (Fin 4) K) :
    derR1Poly (MvPolynomial.map (algebraMap K R1) P) = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_part1.derR1Poly_map_K P
private lemma z5Rect_castSucc (k j : Fin 4) : z5Rect k j.castSucc = coordRect k j :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_part1.z5Rect_castSucc k j
private lemma z5Rect_last (k : Fin 4) : z5Rect k 4 = uRect k :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_part1.z5Rect_last k
private lemma z5Rect_self (k : Fin 4) : z5Rect k k.castSucc = 1 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_part1.z5Rect_self k
private lemma D_dehom (k : Fin 4) (P : MvPolynomial (Fin 4) R1) :
    KaehlerDifferential.D K (Sec sU1xTK (rectOpen k)) (dehom k P) =
      dehom k (derR1Poly P) • KaehlerDifferential.D K (Sec sU1xTK (rectOpen k)) (tRect k) +
        ∑ j : Fin 4, dehom k (MvPolynomial.pderiv j P) •
          KaehlerDifferential.D K (Sec sU1xTK (rectOpen k)) (coordRect k j) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_part1.D_dehom k P
private lemma euler_dehom (k : Fin 4) {d : ℕ} (P : MvPolynomial (Fin 4) R1) (hP : P.IsHomogeneous d) :
    ∑ j : Fin 4, coordRect k j * dehom k (MvPolynomial.pderiv j P) = (d : Sec sU1xTK (rectOpen k)) * dehom k P :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_part1.euler_dehom k P hP
private lemma GRect_castSucc (k j : Fin 4) :
    GRect k j.castSucc = dehom k (MvPolynomial.map (algebraMap K R1) (MvPolynomial.pderiv j FptSymbols.genericH)) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_part1.GRect_castSucc k j
private lemma GRect_last (k : Fin 4) : GRect k 4 = 3 * (uRect k) ^ 2 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_part1.GRect_last k
private lemma uRect_cube_add_H (k : Fin 4) :
    (uRect k) ^ 3 + dehom k (MvPolynomial.map (algebraMap K R1) FptSymbols.genericH) = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_part1.uRect_cube_add_H k
private lemma euler_GRect (k : Fin 4) : ∑ s : Fin 5, v5Rect k s * GRect k s = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_part1.euler_GRect k
private lemma sum_GRect_D_z5Rect (k : Fin 4) :
    ∑ s : Fin 5, GRect k s • KaehlerDifferential.D K (Sec sU1xTK (rectOpen k)) (z5Rect k s) = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_part1.sum_GRect_D_z5Rect k
private lemma ftRect_one_eq (k : Fin 4) :
    ftRect k 1 = dehom k (polyCurveH (fun j => derR1 (zVarsR1 j))) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_part1.ftRect_one_eq k

lemma cPoly_isHomogeneous (k j : Fin 4) : (cPoly k j).IsHomogeneous 60 :=
  (Classical.choose_spec (genericH_deg65_homog_mem (Finsupp.single k 65)
    (by fin_cases k <;> simp))).1 j

lemma cPoly_sum_eq (k : Fin 4) :
    (MvPolynomial.X k : MvPolynomial (Fin 4) K) ^ 65 =
      ∑ j : Fin 4, cPoly k j * MvPolynomial.pderiv j FptSymbols.genericH := by
  rw [MvPolynomial.X_pow_eq_monomial]
  exact (Classical.choose_spec (genericH_deg65_homog_mem (Finsupp.single k 65)
    (by fin_cases k <;> simp))).2

theorem sum_cRect_mul_GRect (k : Fin 4) :
    ∑ j : Fin 4, cRect k j * GRect k j.castSucc = 1 := by
  have h1 := congrArg (fun P => dehom k (MvPolynomial.map (algebraMap K R1) P)) (cPoly_sum_eq k)
  simp only [map_pow, MvPolynomial.map_X, dehom_X_self, one_pow, map_sum, map_mul] at h1
  exact h1.symm

/-- **Pure Algebraic 4-Form Vanishing I (`vol4_E = 0` on `rectOpen k`):** -/
theorem vol4EVal_rect_eq_zero (k : Fin 4) :
    vol4EVal (K := K) (v5Rect k) (fun s => KaehlerDifferential.D K _ (z5Rect k s)) = 0 := by
  have hmul : ∀ r : Fin 5, GRect k r •
      vol4EVal (K := K) (v5Rect k) (fun s => KaehlerDifferential.D K _ (z5Rect k s)) = 0 := by
    intro r
    have h1 := oneForm_mul_phiFormVal (K := K) (v5Rect k) (GRect k)
      (fun s => KaehlerDifferential.D K _ (z5Rect k s)) r
    have hzero : (∑ s : Fin 5, GRect k s •
        ExteriorAlgebra.ι (Sec sU1xTK (rectOpen k)) (KaehlerDifferential.D K _ (z5Rect k s))) = 0 := by
      have : ∑ s : Fin 5, GRect k s •
          ExteriorAlgebra.ι (Sec sU1xTK (rectOpen k)) (KaehlerDifferential.D K _ (z5Rect k s)) =
          ExteriorAlgebra.ι _ (∑ s : Fin 5, GRect k s • KaehlerDifferential.D K _ (z5Rect k s)) := by
        rw [map_sum]; exact Finset.sum_congr rfl fun s _ => (map_smul _ _ _).symm
      rw [this, sum_GRect_D_z5Rect k, map_zero]
    rw [hzero, zero_mul, euler_GRect k, zero_smul, sub_zero] at h1
    exact h1.symm
  calc vol4EVal (K := K) (v5Rect k) (fun s => KaehlerDifferential.D K _ (z5Rect k s))
      = (1 : Sec sU1xTK (rectOpen k)) •
          vol4EVal (K := K) (v5Rect k) (fun s => KaehlerDifferential.D K _ (z5Rect k s)) := (one_smul _ _).symm
    _ = (∑ j : Fin 4, cRect k j * GRect k j.castSucc) •
          vol4EVal (K := K) (v5Rect k) (fun s => KaehlerDifferential.D K _ (z5Rect k s)) := by
        rw [sum_cRect_mul_GRect k]
    _ = ∑ j : Fin 4, cRect k j • (GRect k j.castSucc •
          vol4EVal (K := K) (v5Rect k) (fun s => KaehlerDifferential.D K _ (z5Rect k s))) := by
        rw [Finset.sum_smul]
        exact Finset.sum_congr rfl fun j _ => mul_smul _ _ _
    _ = 0 := Finset.sum_eq_zero fun j _ => by rw [hmul j.castSucc, smul_zero]

private lemma fin5_cover_of_eps5_ne_zero {r a b c d : Fin 5}
    (hord : a < b ∧ b < c ∧ c < d) (heps : eps5 ![r, a, b, c, d] ≠ 0) (s : Fin 5) :
    s = r ∨ s = a ∨ s = b ∨ s = c ∨ s = d := by
  have hnodup : r ≠ a ∧ r ≠ b ∧ r ≠ c ∧ r ≠ d ∧
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d :=
    ⟨fun h => heps (eps5_eq_zero_of_eq (a := 0) (b := 1) (by decide) h),
     fun h => heps (eps5_eq_zero_of_eq (a := 0) (b := 2) (by decide) h),
     fun h => heps (eps5_eq_zero_of_eq (a := 0) (b := 3) (by decide) h),
     fun h => heps (eps5_eq_zero_of_eq (a := 0) (b := 4) (by decide) h),
     ne_of_lt hord.1, ne_of_lt (lt_trans hord.1 hord.2.1),
     ne_of_lt (lt_trans (lt_trans hord.1 hord.2.1) hord.2.2),
     ne_of_lt hord.2.1, ne_of_lt (lt_trans hord.2.1 hord.2.2),
     ne_of_lt hord.2.2⟩
  by_contra hnot
  push Not at hnot
  have hcard : ({r, a, b, c, d, s} : Finset (Fin 5)).card = 6 := by
    rw [Finset.card_insert_of_notMem (by simp [hnodup.1, hnodup.2.1, hnodup.2.2.1, hnodup.2.2.2.1, Ne.symm hnot.1]),
      Finset.card_insert_of_notMem (by simp [hnodup.2.2.2.2.1, hnodup.2.2.2.2.2.1, hnodup.2.2.2.2.2.2.1, Ne.symm hnot.2.1]),
      Finset.card_insert_of_notMem (by simp [hnodup.2.2.2.2.2.2.2.1, hnodup.2.2.2.2.2.2.2.2.1, Ne.symm hnot.2.2.1]),
      Finset.card_insert_of_notMem (by simp [hnodup.2.2.2.2.2.2.2.2.2, Ne.symm hnot.2.2.2.1]),
      Finset.card_insert_of_notMem (by simp [Ne.symm hnot.2.2.2.2]),
      Finset.card_singleton]
  have hle := Finset.card_le_univ ({r, a, b, c, d, s} : Finset (Fin 5))
  rw [hcard, Fintype.card_fin] at hle
  omega

private lemma ext_iota_anticomm {A : Type*} [CommRing A] [Algebra K A]
    (x y : KaehlerDifferential K A) :
    ExteriorAlgebra.ι A x * ExteriorAlgebra.ι A y = -(ExteriorAlgebra.ι A y * ExteriorAlgebra.ι A x) := by
  have h0 := ExteriorAlgebra.ι_sq_zero (R := A) (x + y)
  rw [map_add, add_mul, mul_add, mul_add, ExteriorAlgebra.ι_sq_zero, ExteriorAlgebra.ι_sq_zero,
    zero_add, add_zero] at h0
  exact eq_neg_of_add_eq_zero_left h0

private lemma ext_quad_dup02 {A : Type*} [CommRing A] [Algebra K A]
    (a b c : KaehlerDifferential K A) :
    ExteriorAlgebra.ι A a * ExteriorAlgebra.ι A b * ExteriorAlgebra.ι A a * ExteriorAlgebra.ι A c = 0 := by
  rw [ext_iota_anticomm a b, neg_mul, neg_mul, mul_assoc (ExteriorAlgebra.ι A b),
    ExteriorAlgebra.ι_sq_zero, mul_zero, zero_mul, neg_zero]

private lemma ext_quad_dup03 {A : Type*} [CommRing A] [Algebra K A]
    (a b c : KaehlerDifferential K A) :
    ExteriorAlgebra.ι A a * ExteriorAlgebra.ι A b * ExteriorAlgebra.ι A c * ExteriorAlgebra.ι A a = 0 := by
  rw [ext_iota_anticomm a b, neg_mul, neg_mul, mul_assoc (ExteriorAlgebra.ι A b),
    ext_iota_anticomm a c, mul_neg, neg_mul, neg_neg, mul_assoc, mul_assoc,
    ExteriorAlgebra.ι_sq_zero, mul_zero, mul_zero]

private lemma ext_quad_move1 {A : Type*} [CommRing A] [Algebra K A]
    (a m c d : KaehlerDifferential K A) :
    ExteriorAlgebra.ι A a * ExteriorAlgebra.ι A m * ExteriorAlgebra.ι A c * ExteriorAlgebra.ι A d =
      -(ExteriorAlgebra.ι A m * ExteriorAlgebra.ι A a * ExteriorAlgebra.ι A c * ExteriorAlgebra.ι A d) := by
  rw [ext_iota_anticomm a m, neg_mul, neg_mul]

private lemma ext_quad_move2 {A : Type*} [CommRing A] [Algebra K A]
    (a b m d : KaehlerDifferential K A) :
    ExteriorAlgebra.ι A a * ExteriorAlgebra.ι A b * ExteriorAlgebra.ι A m * ExteriorAlgebra.ι A d =
      ExteriorAlgebra.ι A m * ExteriorAlgebra.ι A a * ExteriorAlgebra.ι A b * ExteriorAlgebra.ι A d := by
  rw [mul_assoc (ExteriorAlgebra.ι A a), ext_iota_anticomm b m, mul_neg, neg_mul,
    ← mul_assoc (ExteriorAlgebra.ι A a), ext_iota_anticomm a m, neg_mul, neg_mul, neg_neg]

private lemma ext_quad_move3 {A : Type*} [CommRing A] [Algebra K A]
    (a b c m : KaehlerDifferential K A) :
    ExteriorAlgebra.ι A a * ExteriorAlgebra.ι A b * ExteriorAlgebra.ι A c * ExteriorAlgebra.ι A m =
      -(ExteriorAlgebra.ι A m * ExteriorAlgebra.ι A a * ExteriorAlgebra.ι A b * ExteriorAlgebra.ι A c) := by
  rw [mul_assoc (ExteriorAlgebra.ι A a * ExteriorAlgebra.ι A b), ext_iota_anticomm c m, mul_neg,
    ← mul_assoc (ExteriorAlgebra.ι A a * ExteriorAlgebra.ι A b), ext_quad_move2]

private lemma ext_quad_kill_of_rel {A : Type*} [CommRing A] [Algebra K A]
    (G : Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) {k₀ m x y z : Fin 5}
    (hωk : ω k₀ = 0)
    (hGsum : G m • ExteriorAlgebra.ι A (ω m) =
      -(∑ s ∈ Finset.univ.erase m, G s • ExteriorAlgebra.ι A (ω s)))
    (hcov : ∀ s ∈ Finset.univ.erase m, s = k₀ ∨ s = x ∨ s = y ∨ s = z) :
    G m • (ExteriorAlgebra.ι A (ω m) * ExteriorAlgebra.ι A (ω x) *
      ExteriorAlgebra.ι A (ω y) * ExteriorAlgebra.ι A (ω z)) = 0 := by
  rw [← Algebra.smul_mul_assoc, ← Algebra.smul_mul_assoc, ← Algebra.smul_mul_assoc, hGsum]
  simp only [neg_mul, Finset.sum_mul, neg_eq_zero]
  refine Finset.sum_eq_zero fun s hs => ?_
  rw [Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc]
  rcases hcov s hs with rfl | rfl | rfl | rfl
  · rw [hωk, map_zero, zero_mul, zero_mul, zero_mul, smul_zero]
  · rw [ExteriorAlgebra.ι_sq_zero, zero_mul, zero_mul, smul_zero]
  · rw [ext_quad_dup02, smul_zero]
  · rw [ext_quad_dup03, smul_zero]

private lemma vol4RVal_smul_eq_zero_of_ne {A : Type*} [CommRing A] [Algebra K A]
    (G : Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) {k₀ m : Fin 5}
    (hωk : ω k₀ = 0) (hrel : ∑ s : Fin 5, G s • ω s = 0) (hmk : m ≠ k₀) :
    G m • vol4RVal (K := K) ω k₀ = 0 := by
  have hGsum : G m • ExteriorAlgebra.ι A (ω m) =
      -(∑ s ∈ Finset.univ.erase m, G s • ExteriorAlgebra.ι A (ω s)) := by
    have h0 : ∑ s : Fin 5, G s • ExteriorAlgebra.ι A (ω s) = 0 := by
      have : ∑ s : Fin 5, G s • ExteriorAlgebra.ι A (ω s) =
          ExteriorAlgebra.ι A (∑ s : Fin 5, G s • ω s) := by
        rw [map_sum]; exact Finset.sum_congr rfl fun s _ => (map_smul _ _ _).symm
      rw [this, hrel, map_zero]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m)] at h0
    exact eq_neg_of_add_eq_zero_left h0
  rw [vol4RVal, sumQuadsVal, Finset.smul_sum]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [Finset.smul_sum]; refine Finset.sum_eq_zero fun b _ => ?_
  rw [Finset.smul_sum]; refine Finset.sum_eq_zero fun c _ => ?_
  rw [Finset.smul_sum]; refine Finset.sum_eq_zero fun d _ => ?_
  split_ifs with hord
  · by_cases heps : eps5 ![k₀, a, b, c, d] = 0
    · rw [heps, Int.cast_zero, zero_smul, smul_zero]
    · have hall := fin5_cover_of_eps5_ne_zero hord heps
      have hmem : m = a ∨ m = b ∨ m = c ∨ m = d := (hall m).resolve_left hmk
      rw [smul_comm]
      suffices h0 : G m • (ExteriorAlgebra.ι A (ω a) * ExteriorAlgebra.ι A (ω b) *
          ExteriorAlgebra.ι A (ω c) * ExteriorAlgebra.ι A (ω d)) = 0 by
        rw [h0, smul_zero]
      rcases hmem with rfl | rfl | rfl | rfl
      · exact ext_quad_kill_of_rel G ω hωk hGsum fun s hs => by
          have hsm : s ≠ m := Finset.ne_of_mem_erase hs
          rcases hall s with rfl | rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact absurd rfl hsm
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr rfl))
      · rw [ext_quad_move1, smul_neg, ext_quad_kill_of_rel G ω hωk hGsum fun s hs => by
          have hsm : s ≠ m := Finset.ne_of_mem_erase hs
          rcases hall s with rfl | rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact absurd rfl hsm
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr rfl)), neg_zero]
      · rw [ext_quad_move2]
        exact ext_quad_kill_of_rel G ω hωk hGsum fun s hs => by
          have hsm : s ≠ m := Finset.ne_of_mem_erase hs
          rcases hall s with rfl | rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact absurd rfl hsm
          · exact Or.inr (Or.inr (Or.inr rfl))
      · rw [ext_quad_move3, smul_neg, ext_quad_kill_of_rel G ω hωk hGsum fun s hs => by
          have hsm : s ≠ m := Finset.ne_of_mem_erase hs
          rcases hall s with rfl | rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr rfl))
          · exact absurd rfl hsm, neg_zero]
  · rw [smul_zero]

private lemma vol4RVal_rect_eq_zero_self (k : Fin 4) :
    vol4RVal (K := K) (fun s => KaehlerDifferential.D K _ (z5Rect k s)) k.castSucc = 0 := by
  let A := Sec sU1xTK (rectOpen k)
  let ω : Fin 5 → KaehlerDifferential K A := fun s => KaehlerDifferential.D K A (z5Rect k s)
  have hωk : ω k.castSucc = 0 := by
    change KaehlerDifferential.D K A (z5Rect k k.castSucc) = 0
    rw [z5Rect_self k, Derivation.map_one_eq_zero]
  have hG_ne : ∀ m : Fin 5, m ≠ k.castSucc → GRect k m • vol4RVal (K := K) ω k.castSucc = 0 :=
    fun m hmk => vol4RVal_smul_eq_zero_of_ne (GRect k) ω hωk (sum_GRect_D_z5Rect k) hmk
  have hGk : GRect k k.castSucc • vol4RVal (K := K) ω k.castSucc = 0 := by
    have heul := euler_GRect k
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k.castSucc)] at heul
    have hvk : v5Rect k k.castSucc = 1 := by
      rw [v5Rect, z5Rect_self k, show wt5 k.castSucc = 1 by fin_cases k <;> decide,
        Nat.cast_one, one_mul]
    rw [hvk, one_mul] at heul
    have hGkeq : GRect k k.castSucc = -(∑ m ∈ Finset.univ.erase k.castSucc, v5Rect k m * GRect k m) :=
      eq_neg_of_add_eq_zero_left heul
    rw [hGkeq, neg_smul, Finset.sum_smul, neg_eq_zero]
    refine Finset.sum_eq_zero fun m hm => ?_
    rw [mul_smul, hG_ne m (Finset.ne_of_mem_erase hm), smul_zero]
  have hGall : ∀ m : Fin 5, GRect k m • vol4RVal (K := K) ω k.castSucc = 0 := fun m =>
    if h : m = k.castSucc then h ▸ hGk else hG_ne m h
  calc vol4RVal (K := K) ω k.castSucc
      = (1 : A) • vol4RVal (K := K) ω k.castSucc := (one_smul _ _).symm
    _ = (∑ j : Fin 4, cRect k j * GRect k j.castSucc) • vol4RVal (K := K) ω k.castSucc := by
        rw [sum_cRect_mul_GRect k]
    _ = ∑ j : Fin 4, cRect k j • (GRect k j.castSucc • vol4RVal (K := K) ω k.castSucc) := by
        rw [Finset.sum_smul]; exact Finset.sum_congr rfl fun j _ => mul_smul _ _ _
    _ = 0 := Finset.sum_eq_zero fun j _ => by rw [hGall j.castSucc, smul_zero]

private lemma vol4RVal_rect_eq_zero_ne (k : Fin 4) (r : Fin 5) (hrk : r ≠ k.castSucc) :
    vol4RVal (K := K) (fun s => KaehlerDifferential.D K _ (z5Rect k s)) r = 0 := by
  have hωk : KaehlerDifferential.D K (Sec sU1xTK (rectOpen k)) (z5Rect k k.castSucc) = 0 := by
    rw [z5Rect_self k, Derivation.map_one_eq_zero]
  rw [vol4RVal, sumQuadsVal]
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
    Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ => ?_
  split_ifs with hord
  · by_cases heps : eps5 ![r, a, b, c, d] = 0
    · rw [heps, Int.cast_zero, zero_smul]
    · have hmem : k.castSucc = a ∨ k.castSucc = b ∨ k.castSucc = c ∨ k.castSucc = d :=
        (fin5_cover_of_eps5_ne_zero hord heps k.castSucc).resolve_left hrk.symm
      rcases hmem with rfl | rfl | rfl | rfl
      · rw [hωk, map_zero, zero_mul, zero_mul, zero_mul, smul_zero]
      · rw [hωk, map_zero, mul_zero, zero_mul, zero_mul, smul_zero]
      · rw [hωk, map_zero, mul_zero, zero_mul, smul_zero]
      · rw [hωk, map_zero, mul_zero, smul_zero]
  · rfl

theorem vol4RVal_rect_eq_zero (k : Fin 4) (r : Fin 5) :
    vol4RVal (K := K) (fun s => KaehlerDifferential.D K _ (z5Rect k s)) r = 0 :=
  if hrk : r = k.castSucc then hrk ▸ vol4RVal_rect_eq_zero_self k else vol4RVal_rect_eq_zero_ne k r hrk

theorem totDiff_phiFormVal_rect_eq_zero (k : Fin 4) (r : Fin 5) :
    deRhamTotalDiff K (Sec sU1xTK (rectOpen k))
      (phiFormVal (K := K) (v5Rect k) (fun s => KaehlerDifferential.D K _ (z5Rect k s)) r) = 0 := by
  have h := totDiff_phiFormVal (K := K) wt5 (z5Rect k) r
  change deRhamTotalDiff K (Sec sU1xTK (rectOpen k))
    (phiFormVal (K := K) (fun m => (wt5 m : _) * z5Rect k m)
      (fun s => KaehlerDifferential.D K _ (z5Rect k s)) r) = 0
  rw [h, vol4RVal_rect_eq_zero k r, smul_zero]

/-- On `rectOpen k`, ANY `z`-1-form wedged with ANY `Φ_r` vanishes identically! -/
theorem oneForm_mul_phiFormVal_rect_eq_zero (k : Fin 4) (u : Fin 5 → Sec sU1xTK (rectOpen k)) (r : Fin 5) :
    (∑ s : Fin 5, u s • ExteriorAlgebra.ι _ (KaehlerDifferential.D K _ (z5Rect k s))) *
      phiFormVal (K := K) (v5Rect k) (fun s => KaehlerDifferential.D K _ (z5Rect k s)) r = 0 := by
  rw [oneForm_mul_phiFormVal, vol4EVal_rect_eq_zero k, vol4RVal_rect_eq_zero k r,
    smul_zero, smul_zero, sub_zero]

lemma omegaTK3Rect_val (k : Fin 4) :
    (omegaTK3Rect k).1 =
      ∑ j : Fin 4, cRect k j •
        phiFormVal (K := K) (v5Rect k) (fun s => KaehlerDifferential.D K _ (z5Rect k s)) j.castSucc := by
  simp [omegaTK3Rect]

/-- Fundamental characterization: `G_r • Ω_{T_K} = Φ_r` for ALL `r : Fin 5` (including `r = 4`, `3 u²`)! -/
theorem GRect_smul_omegaTK3Rect (k : Fin 4) (r : Fin 5) :
    GRect k r • (omegaTK3Rect k).1 =
      phiFormVal (K := K) (v5Rect k) (fun s => KaehlerDifferential.D K _ (z5Rect k s)) r := by
  rw [omegaTK3Rect_val, Finset.smul_sum]
  have hterm : ∀ j : Fin 4,
      GRect k r • (cRect k j •
        phiFormVal (K := K) (v5Rect k) (fun s => KaehlerDifferential.D K _ (z5Rect k s)) j.castSucc) =
      (cRect k j * GRect k j.castSucc) •
        phiFormVal (K := K) (v5Rect k) (fun s => KaehlerDifferential.D K _ (z5Rect k s)) r := by
    intro j
    rw [smul_smul, mul_comm (GRect k r) (cRect k j), mul_smul,
      G_smul_phiFormVal_eq (euler_GRect k) (sum_GRect_D_z5Rect k) r j.castSucc, ← mul_smul]
  rw [Finset.sum_congr rfl fun j _ => hterm j, ← Finset.sum_smul, sum_cRect_mul_GRect k, one_smul]

/-- Specialization at `r = 4`: `(3 u²) • Ω_{T_K} = Φ_4` on ALL of `rectOpen k` (ZERO `u⁻¹`!). -/
theorem three_u_sq_smul_omegaTK3Rect (k : Fin 4) :
    (3 * (uRect k) ^ 2) • (omegaTK3Rect k).1 =
      phiFormVal (K := K) (v5Rect k) (fun s => KaehlerDifferential.D K _ (z5Rect k s)) 4 :=
  GRect_smul_omegaTK3Rect k 4

/-- `Ω_{T_K}` is closed on `rectOpen k`: `d(Ω_{T_K}) = 0`! -/
theorem totDiff_omegaTK3Rect_eq_zero (k : Fin 4) :
    deRhamTotalDiff K (Sec sU1xTK (rectOpen k)) (omegaTK3Rect k).1 = 0 := by
  rw [omegaTK3Rect_val, map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [deRhamTotalDiff_smul, totDiff_phiFormVal_rect_eq_zero k j.castSucc, smul_zero, add_zero]
  have hDc : KaehlerDifferential.D K _ (cRect k j) =
      ∑ i : Fin 4, dehom k (MvPolynomial.pderiv i (MvPolynomial.map (algebraMap K R1) (cPoly k j))) •
        KaehlerDifferential.D K _ (coordRect k i) := by
    rw [cRect, D_dehom, derR1Poly_map_K, map_zero, zero_smul, zero_add]
  rw [dA, hDc, map_sum]
  let u : Fin 5 → Sec sU1xTK (rectOpen k) :=
    Fin.lastCases (motive := fun _ => Sec sU1xTK (rectOpen k)) 0 fun i =>
      dehom k (MvPolynomial.pderiv i (MvPolynomial.map (algebraMap K R1) (cPoly k j)))
  have hu : ∑ i : Fin 4, ExteriorAlgebra.ι (Sec sU1xTK (rectOpen k))
      (dehom k (MvPolynomial.pderiv i (MvPolynomial.map (algebraMap K R1) (cPoly k j))) •
        KaehlerDifferential.D K (Sec sU1xTK (rectOpen k)) (coordRect k i)) =
      ∑ s : Fin 5, u s • ExteriorAlgebra.ι (Sec sU1xTK (rectOpen k))
        (KaehlerDifferential.D K (Sec sU1xTK (rectOpen k)) (z5Rect k s)) := by
    symm
    rw [Fin.sum_univ_castSucc]
    simp only [u, Fin.lastCases_castSucc, Fin.lastCases_last, z5Rect_castSucc, zero_smul, add_zero,
      map_smul]
  rw [hu]
  exact oneForm_mul_phiFormVal_rect_eq_zero k u j.castSucc

lemma deRhamAlgMap_smul.{u} {A B : Type u} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    (φ : A →ₐ[K] B) (a : A) (x : DeRhamAlg K A) :
    deRhamAlgMap φ (a • x) = φ a • deRhamAlgMap φ x := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, deRhamAlgMap_algebraMap]

/-- Functorial pushforward of `phiFormVal` along any `K`-algebra hom `φ`. -/
lemma deRhamAlgMap_phiFormVal.{u} {A B : Type u} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    (φ : A →ₐ[K] B) (v : Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) (r : Fin 5) :
    deRhamAlgMap φ (phiFormVal (K := K) v ω r) =
      phiFormVal (K := K) (φ ∘ v) (fun s => kaehlerMap φ (ω s)) r := by
  dsimp only [phiFormVal, sumTriplesVal]
  simp_rw [map_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
    Finset.sum_congr rfl fun s _ => ?_
  split_ifs
  · rw [deRhamAlgMap_smul, map_mul, map_mul, deRhamAlgMap_ι, deRhamAlgMap_ι, deRhamAlgMap_ι]
    congr 1
    simp only [map_sum, map_mul, map_intCast, Function.comp_apply]
  · exact map_zero _

/-- Functorial pushforward of `vol4EVal` along any `K`-algebra hom `φ`. -/
lemma deRhamAlgMap_vol4EVal.{u} {A B : Type u} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    (φ : A →ₐ[K] B) (v : Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) :
    deRhamAlgMap φ (vol4EVal (K := K) v ω) =
      vol4EVal (K := K) (φ ∘ v) (fun s => kaehlerMap φ (ω s)) := by
  dsimp only [vol4EVal, sumQuadsVal]
  simp_rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  split_ifs
  · rw [deRhamAlgMap_smul, map_mul, map_mul, map_mul, deRhamAlgMap_ι, deRhamAlgMap_ι,
      deRhamAlgMap_ι, deRhamAlgMap_ι]
    congr 1
    simp only [map_sum, map_mul, map_intCast, Function.comp_apply]
  · exact map_zero _

/-- Functorial pushforward of `vol4RVal` along any `K`-algebra hom `φ`. -/
lemma deRhamAlgMap_vol4RVal.{u} {A B : Type u} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    (φ : A →ₐ[K] B) (ω : Fin 5 → KaehlerDifferential K A) (r : Fin 5) :
    deRhamAlgMap φ (vol4RVal (K := K) ω r) =
      vol4RVal (K := K) (fun s => kaehlerMap φ (ω s)) r := by
  dsimp only [vol4RVal, sumQuadsVal]
  simp_rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  split_ifs
  · rw [deRhamAlgMap_smul, map_mul, map_mul, map_mul, deRhamAlgMap_ι, deRhamAlgMap_ι,
      deRhamAlgMap_ι, deRhamAlgMap_ι, map_intCast]
  · exact map_zero _

end FptGysinBindChart

end

universe u

theorem solution : FptGysinBindChart.GysinBindChartOmegaBundle.{u} where
  cPoly_isHomogeneous := FptGysinBindChart.cPoly_isHomogeneous
  cPoly_sum_eq := FptGysinBindChart.cPoly_sum_eq
  sum_cRect_mul_GRect := FptGysinBindChart.sum_cRect_mul_GRect
  vol4EVal_rect_eq_zero := FptGysinBindChart.vol4EVal_rect_eq_zero
  vol4RVal_rect_eq_zero := FptGysinBindChart.vol4RVal_rect_eq_zero
  totDiff_phiFormVal_rect_eq_zero := FptGysinBindChart.totDiff_phiFormVal_rect_eq_zero
  oneForm_mul_phiFormVal_rect_eq_zero := FptGysinBindChart.oneForm_mul_phiFormVal_rect_eq_zero
  omegaTK3Rect_val := FptGysinBindChart.omegaTK3Rect_val
  GRect_smul_omegaTK3Rect := FptGysinBindChart.GRect_smul_omegaTK3Rect
  three_u_sq_smul_omegaTK3Rect := FptGysinBindChart.three_u_sq_smul_omegaTK3Rect
  totDiff_omegaTK3Rect_eq_zero := FptGysinBindChart.totDiff_omegaTK3Rect_eq_zero
  deRhamAlgMap_smul := FptGysinBindChart.deRhamAlgMap_smul
  deRhamAlgMap_phiFormVal := FptGysinBindChart.deRhamAlgMap_phiFormVal
  deRhamAlgMap_vol4EVal := FptGysinBindChart.deRhamAlgMap_vol4EVal
  deRhamAlgMap_vol4RVal := FptGysinBindChart.deRhamAlgMap_vol4RVal
