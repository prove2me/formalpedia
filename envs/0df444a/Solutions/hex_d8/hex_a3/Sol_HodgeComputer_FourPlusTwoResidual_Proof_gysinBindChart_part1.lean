-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_part1
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T18:32:44.420368+00:00
-- url     : https://prove2.me/submissions/c3655122-56f9-40f6-badc-10648b75e544

import Definitions.hex_24.hex_da.Def_HodgeComputerFPT_GysinBindChart_Core

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace Limits
open HodgeComputer.CechDeRham FptCech FptNormContactMap FptNormContactSeed FptGysinClass FptGysinBindAlg

namespace FptGysinBindChart

lemma kaehler_D_R1 (a : R1) :
    KaehlerDifferential.D K R1 a = derR1 a • KaehlerDifferential.D K R1 tParamR1 := by
  have h := omega1R1Equiv.symm_apply_apply (KaehlerDifferential.D K R1 a)
  change omega1R1Equiv.symm (derR1.liftKaehlerDifferential (KaehlerDifferential.D K R1 a)) =
    KaehlerDifferential.D K R1 a at h
  rw [Derivation.liftKaehlerDifferential_comp_D] at h
  exact h.symm

lemma derR1Poly_coeff (P : MvPolynomial (Fin 4) R1) (m : Fin 4 →₀ ℕ) :
    (derR1Poly P).coeff m = derR1 (P.coeff m) :=
  by
  change (∑ n ∈ P.support, MvPolynomial.monomial n (derR1 (P.coeff n))).coeff m = derR1 (P.coeff m)
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
  split_ifs with hm
  · rfl
  · rw [MvPolynomial.notMem_support_iff.mp hm, map_zero]

lemma derR1Poly_monomial (m : Fin 4 →₀ ℕ) (c : R1) :
    derR1Poly (MvPolynomial.monomial m c) = MvPolynomial.monomial m (derR1 c) := by
  apply MvPolynomial.ext
  intro n
  rw [derR1Poly_coeff, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
  split_ifs
  · rfl
  · exact map_zero derR1

lemma derR1Poly_C (c : R1) :
    derR1Poly (MvPolynomial.C c) = MvPolynomial.C (derR1 c) :=
  derR1Poly_monomial 0 c

lemma derR1Poly_X (j : Fin 4) :
    derR1Poly (MvPolynomial.X j) = 0 := by
  rw [MvPolynomial.X, derR1Poly_monomial, Derivation.map_one_eq_zero, map_zero]

lemma derR1Poly_mul (P Q : MvPolynomial (Fin 4) R1) :
    derR1Poly (P * Q) = P * derR1Poly Q + Q * derR1Poly P := by
  induction P using MvPolynomial.induction_on' with
  | monomial m a =>
    induction Q using MvPolynomial.induction_on' with
    | monomial n b =>
      rw [MvPolynomial.monomial_mul, derR1Poly_monomial, derR1Poly_monomial,
        derR1Poly_monomial, Derivation.leibniz, map_add, MvPolynomial.monomial_mul,
        MvPolynomial.monomial_mul, smul_eq_mul, smul_eq_mul, add_comm n m]
    | add Q₁ Q₂ h1 h2 =>
      rw [mul_add, map_add, map_add, mul_add, add_mul, h1, h2]; abel
  | add P₁ P₂ h1 h2 =>
    rw [add_mul, map_add, map_add, add_mul, mul_add, h1, h2]; abel

lemma derR1Poly_pow (P : MvPolynomial (Fin 4) R1) : ∀ n : ℕ,
    derR1Poly (P ^ n) = (n : MvPolynomial (Fin 4) R1) * P ^ (n - 1) * derR1Poly P
  | 0 => by
    rw [pow_zero, ← MvPolynomial.C_1, derR1Poly_C, Derivation.map_one_eq_zero, map_zero,
      Nat.cast_zero, zero_mul, zero_mul]
  | n + 1 => by
    rw [pow_succ, derR1Poly_mul, derR1Poly_pow P n]
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      rw [pow_succ P m]; ring

lemma derR1Poly_isHomogeneous {d : ℕ} {P : MvPolynomial (Fin 4) R1} (hP : P.IsHomogeneous d) :
    (derR1Poly P).IsHomogeneous d := by
  intro m hm
  rw [derR1Poly_coeff] at hm
  have hPne : P.coeff m ≠ 0 := fun h0 => hm (by rw [h0, map_zero])
  exact hP hPne

lemma derR1Poly_map_K (P : MvPolynomial (Fin 4) K) :
    derR1Poly (MvPolynomial.map (algebraMap K R1) P) = 0 := by
  rw [P.as_sum, map_sum, map_sum]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [MvPolynomial.map_monomial, derR1Poly_monomial, Derivation.map_algebraMap, map_zero]

lemma derR1Poly_h_R1 :
    derR1Poly h_R1 = polyCurveH (fun j => derR1 (zVarsR1 j)) := by
  simp only [h_R1, polyCurveH, polyA, polyB, map_add, map_sum, derR1Poly_monomial]

lemma derR1Poly_psiPoly_zVarsR1 :
    derR1Poly (psiPoly zVarsR1) = 0 := by
  rw [psiPoly_zVarsR1_eq_genericH, derR1Poly_map_K]

lemma z5Rect_castSucc (k j : Fin 4) : z5Rect k j.castSucc = coordRect k j := by
  fin_cases j <;> rfl

lemma z5Rect_last (k : Fin 4) : z5Rect k 4 = uRect k := rfl

lemma z5Rect_self (k : Fin 4) : z5Rect k k.castSucc = 1 := by
  rw [z5Rect_castSucc, coordRect, tkCoordAlg_self, map_one]

/-- Exact total Kähler differential of `dehom k P` on `rectOpen k`. -/
theorem D_dehom (k : Fin 4) (P : MvPolynomial (Fin 4) R1) :
    KaehlerDifferential.D K (Sec sU1xTK (rectOpen k)) (dehom k P) =
      dehom k (derR1Poly P) • KaehlerDifferential.D K (Sec sU1xTK (rectOpen k)) (tRect k) +
        ∑ j : Fin 4, dehom k (MvPolynomial.pderiv j P) •
          KaehlerDifferential.D K (Sec sU1xTK (rectOpen k)) (coordRect k j) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [dehom_C, derR1Poly_C, dehom_C]
    have hsum : ∑ j : Fin 4, dehom k (MvPolynomial.pderiv j (MvPolynomial.C a)) •
        KaehlerDifferential.D K (Sec sU1xTK (rectOpen k)) (coordRect k j) = 0 :=
      Finset.sum_eq_zero fun j _ => by simp
    rw [hsum, add_zero]
    have hmap : KaehlerDifferential.D K (Sec sU1xTK (rectOpen k)) (fromR1 k a) =
        kaehlerMap (fromR1 k) (KaehlerDifferential.D K R1 a) :=
      (kaehlerMap_D (fromR1 k) a).symm
    rw [hmap, kaehler_D_R1, kaehlerMap_smul, kaehlerMap_D]; rfl
  | add P Q hP hQ =>
    simp only [map_add, add_smul, Finset.sum_add_distrib]
    rw [hP, hQ]; abel
  | mul_X P i hP =>
    rw [map_mul, Derivation.leibniz, dehom_X, derR1Poly_mul, derR1Poly_X, mul_zero, zero_add,
      map_mul, dehom_X, hP]
    have hpd : ∀ j : Fin 4,
        dehom k (MvPolynomial.pderiv j (P * MvPolynomial.X i)) =
          dehom k (MvPolynomial.pderiv j P) * coordRect k i +
            if j = i then dehom k P else 0 := fun j => by
      rw [Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_apply, smul_eq_mul, smul_eq_mul,
        map_add, map_mul, map_mul, dehom_X]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte, map_one, mul_one]; ring
      · have hji : j ≠ i := fun h => hij h.symm
        simp only [hij, hji, ↓reduceIte, map_zero, mul_zero]; ring
    simp only [hpd, add_smul, Finset.sum_add_distrib, ite_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, smul_add, Finset.smul_sum, smul_smul]
    rw [mul_comm (coordRect k i) (dehom k (derR1Poly P))]
    have hcomm : ∑ j : Fin 4, (coordRect k i * dehom k (MvPolynomial.pderiv j P)) •
        KaehlerDifferential.D K (Sec sU1xTK (rectOpen k)) (coordRect k j) =
      ∑ j : Fin 4, (dehom k (MvPolynomial.pderiv j P) * coordRect k i) •
        KaehlerDifferential.D K (Sec sU1xTK (rectOpen k)) (coordRect k j) :=
      Finset.sum_congr rfl fun j _ => by rw [mul_comm]
    rw [hcomm]; abel

/-- Euler identity for homogeneous polynomials dehomogenized on `rectOpen k`. -/
theorem euler_dehom (k : Fin 4) {d : ℕ} (P : MvPolynomial (Fin 4) R1) (hP : P.IsHomogeneous d) :
    ∑ j : Fin 4, coordRect k j * dehom k (MvPolynomial.pderiv j P) = (d : Sec sU1xTK (rectOpen k)) * dehom k P := by
  have hpol : ∑ j : Fin 4, MvPolynomial.X j * MvPolynomial.pderiv j P =
      (d : MvPolynomial (Fin 4) R1) * P := by
    rw [P.as_sum, Finset.mul_sum]
    simp_rw [map_sum]
    have hcomm : ∑ j : Fin 4, MvPolynomial.X j * ∑ m ∈ P.support, MvPolynomial.pderiv j (MvPolynomial.monomial m (P.coeff m)) =
        ∑ m ∈ P.support, ∑ j : Fin 4, MvPolynomial.X j * MvPolynomial.pderiv j (MvPolynomial.monomial m (P.coeff m)) := by
      simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    rw [hcomm]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hdeg : ∑ j : Fin 4, m j = d := by
      have hw := hP (MvPolynomial.mem_support_iff.mp hm)
      rw [Finsupp.weight_apply, Finsupp.sum] at hw
      simp only [Pi.one_apply, smul_eq_mul, mul_one] at hw
      rw [← hw]
      exact (Finset.sum_subset (Finset.subset_univ m.support) (fun i _ hi =>
        Finsupp.notMem_support_iff.mp hi)).symm
    have hterm : ∀ j : Fin 4,
        MvPolynomial.X j * MvPolynomial.pderiv j (MvPolynomial.monomial m (P.coeff m)) =
          (m j : MvPolynomial (Fin 4) R1) * MvPolynomial.monomial m (P.coeff m) := fun j => by
      rw [MvPolynomial.pderiv_monomial]
      by_cases hj : m j = 0
      · simp [hj]
      · have hadd : Finsupp.single j 1 + (m - Finsupp.single j 1) = m := by
          ext i
          simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          split_ifs with h
          · subst h; omega
          · simp
        rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, hadd]
        rw [MvPolynomial.monomial_eq, MvPolynomial.monomial_eq, map_mul, map_natCast]; ring
    simp_rw [hterm, ← Finset.sum_mul, ← Nat.cast_sum, hdeg]
  have hmap := congrArg (dehom k) hpol
  simp only [map_sum, map_mul, dehom_X, map_natCast] at hmap
  exact hmap

lemma GRect_castSucc (k j : Fin 4) :
    GRect k j.castSucc =
      dehom k (MvPolynomial.map (algebraMap K R1) (MvPolynomial.pderiv j FptSymbols.genericH)) := by
  fin_cases j <;> rfl

lemma GRect_last (k : Fin 4) : GRect k 4 = 3 * (uRect k) ^ 2 := rfl

lemma uRect_cube_add_H (k : Fin 4) :
    (uRect k) ^ 3 + dehom k (MvPolynomial.map (algebraMap K R1) FptSymbols.genericH) = 0 := by
  rw [← psiPoly_zVarsR1_eq_genericH]
  exact uRect_cube_add_psiPoly k

/-- Euler vanishing of `G` on the hypersurface `u³ + H = 0`: `∑ v_s G_s = 0`. -/
theorem euler_GRect (k : Fin 4) :
    ∑ s : Fin 5, v5Rect k s * GRect k s = 0 := by
  rw [Fin.sum_univ_five]
  have hH6 : (MvPolynomial.map (algebraMap K R1) FptSymbols.genericH).IsHomogeneous 6 :=
    genericH_isHomogeneous.map (algebraMap K R1)
  have heul := euler_dehom k _ hH6
  rw [Fin.sum_univ_four] at heul
  have hpd : ∀ j : Fin 4,
      MvPolynomial.pderiv j (MvPolynomial.map (algebraMap K R1) FptSymbols.genericH) =
        MvPolynomial.map (algebraMap K R1) (MvPolynomial.pderiv j FptSymbols.genericH) :=
    fun _ => MvPolynomial.pderiv_map
  simp only [hpd] at heul
  have hsum4 : v5Rect k 0 * GRect k 0 + v5Rect k 1 * GRect k 1 +
      v5Rect k 2 * GRect k 2 + v5Rect k 3 * GRect k 3 =
      6 * dehom k (MvPolynomial.map (algebraMap K R1) FptSymbols.genericH) := by
    simpa only [v5Rect, z5Rect, GRect, wt5, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Nat.cast_one, one_mul, Nat.cast_ofNat] using heul
  have hterm4 : v5Rect k 4 * GRect k 4 = 6 * (uRect k) ^ 3 := by
    simp only [v5Rect, z5Rect, GRect, wt5, Matrix.cons_val, Nat.cast_ofNat]
    ring
  rw [hsum4, hterm4]
  have h0 := uRect_cube_add_H k
  linear_combination 6 * h0

/-- Hypersurface differential relation on `rectOpen k`: `∑ G_s • D(z_s) = 0`. -/
theorem sum_GRect_D_z5Rect (k : Fin 4) :
    ∑ s : Fin 5, GRect k s • KaehlerDifferential.D K (Sec sU1xTK (rectOpen k)) (z5Rect k s) = 0 := by
  have h0 := congrArg (KaehlerDifferential.D K (Sec sU1xTK (rectOpen k))) (uRect_cube_add_H k)
  rw [map_zero, map_add, Derivation.leibniz_pow, D_dehom, derR1Poly_map_K, map_zero, zero_smul,
    zero_add] at h0
  have hpd : ∀ j : Fin 4,
      MvPolynomial.pderiv j (MvPolynomial.map (algebraMap K R1) FptSymbols.genericH) =
        MvPolynomial.map (algebraMap K R1) (MvPolynomial.pderiv j FptSymbols.genericH) :=
    fun _ => MvPolynomial.pderiv_map
  rw [Fin.sum_univ_five]
  rw [Fin.sum_univ_four] at h0
  simp only [hpd] at h0
  have hterm4 : GRect k 4 • KaehlerDifferential.D K (Sec sU1xTK (rectOpen k)) (z5Rect k 4) =
      (3 : ℕ) • (uRect k) ^ 2 • KaehlerDifferential.D K (Sec sU1xTK (rectOpen k)) (uRect k) := by
    rw [GRect_last, z5Rect_last, mul_smul, ← Nat.cast_smul_eq_nsmul (Sec sU1xTK (rectOpen k)) 3]; rfl
  rw [hterm4]
  simpa only [GRect, z5Rect, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Nat.add_sub_cancel] using by
    rw [add_comm] at h0; exact h0

lemma ftRect_one_eq (k : Fin 4) :
    ftRect k 1 = dehom k (polyCurveH (fun j => derR1 (zVarsR1 j))) := by
  change dehom k (derR1Poly h_R1) = _
  rw [derR1Poly_h_R1]

/-- Exact total differential of each `fRect k m` on `rectOpen k`. -/
theorem D_fRect (k : Fin 4) (m : Fin 6) :
    KaehlerDifferential.D K (Sec sU1xTK (rectOpen k)) (fRect k m) =
      ftRect k m • KaehlerDifferential.D K (Sec sU1xTK (rectOpen k)) (tRect k) +
        ∑ s : Fin 5, fzRect k m s •
          KaehlerDifferential.D K (Sec sU1xTK (rectOpen k)) (z5Rect k s) := by
  have hpoly : ∀ P : MvPolynomial (Fin 4) R1,
      KaehlerDifferential.D K (Sec sU1xTK (rectOpen k)) (dehom k P) =
        dehom k (derR1Poly P) • KaehlerDifferential.D K (Sec sU1xTK (rectOpen k)) (tRect k) +
          ∑ s : Fin 5,
            (Fin.lastCases (motive := fun _ => Sec sU1xTK (rectOpen k)) 0
              (fun j => dehom k (MvPolynomial.pderiv j P)) s) •
            KaehlerDifferential.D K (Sec sU1xTK (rectOpen k)) (z5Rect k s) := fun P => by
    rw [Fin.sum_univ_castSucc, D_dehom]
    simp only [Fin.lastCases_castSucc, Fin.lastCases_last, z5Rect_castSucc, zero_smul, add_zero]
  fin_cases m
  · exact hpoly Q2_R1
  · exact hpoly h_R1
  · dsimp only [fRect, ftRect, fzRect]
    have hlast4 : Fin.last 4 = (4 : Fin 5) := rfl
    rw [map_add, Fin.sum_univ_castSucc, D_dehom]
    simp only [Fin.lastCases_castSucc, Fin.lastCases_last, z5Rect_castSucc, one_smul]
    rw [hlast4, z5Rect_last]
    abel
  · dsimp only [fRect, ftRect, fzRect]
    have hlast4 : Fin.last 4 = (4 : Fin 5) := rfl
    rw [map_add, map_sub, Derivation.leibniz_pow, Derivation.leibniz_pow, Derivation.leibniz,
      Fin.sum_univ_castSucc]
    simp only [Fin.lastCases_castSucc, Fin.lastCases_last, z5Rect_castSucc,
      show (2 : ℕ) - 1 = 1 by rfl, pow_one]
    rw [hlast4, z5Rect_last]
    rw [← Nat.cast_smul_eq_nsmul (Sec sU1xTK (rectOpen k)) 2,
      ← Nat.cast_smul_eq_nsmul (Sec sU1xTK (rectOpen k)) 2, smul_smul, smul_smul]
    simp only [Nat.cast_ofNat]
    rw [D_dehom k Q1_R1]
    simp only [smul_add, Finset.smul_sum, smul_smul, sub_smul, sub_mul, Finset.sum_sub_distrib]
    abel
  · exact hpoly g2_R1
  · exact hpoly (A_R1 - B_R1)

/-- Exact Euler homogeneity of `fzRect k m` on `rectOpen k`: `∑ v_s * fz m s = gysinWt m * f m`. -/
theorem euler_fzRect (k : Fin 4) (m : Fin 6) :
    ∑ s : Fin 5, v5Rect k s * fzRect k m s = (gysinWt m : Sec sU1xTK (rectOpen k)) * fRect k m := by
  have hpoly : ∀ {d : ℕ} (P : MvPolynomial (Fin 4) R1), P.IsHomogeneous d →
      ∑ s : Fin 5, v5Rect k s *
        Fin.lastCases (motive := fun _ => Sec sU1xTK (rectOpen k)) 0
          (fun j => dehom k (MvPolynomial.pderiv j P)) s =
        (d : Sec sU1xTK (rectOpen k)) * dehom k P := fun {d} P hP => by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.lastCases_castSucc, Fin.lastCases_last, mul_zero, add_zero]
    have heq : ∑ j : Fin 4, v5Rect k j.castSucc * dehom k (MvPolynomial.pderiv j P) =
        ∑ j : Fin 4, coordRect k j * dehom k (MvPolynomial.pderiv j P) :=
      Finset.sum_congr rfl fun j _ => by
        rw [v5Rect, z5Rect_castSucc, show wt5 j.castSucc = 1 by fin_cases j <;> decide,
          Nat.cast_one, one_mul]
    rw [heq]
    exact euler_dehom k P hP
  have hQ1 : Q1_R1.IsHomogeneous 2 := polyQ1_isHomogeneous zVarsR1
  have hQ2 : Q2_R1.IsHomogeneous 2 := polyQ2_isHomogeneous zVarsR1
  have hh : h_R1.IsHomogeneous 3 := polyCurveH_isHomogeneous zVarsR1
  have hg2 : g2_R1.IsHomogeneous 4 := polyG2_isHomogeneous zVarsR1
  have hAB : (A_R1 - B_R1).IsHomogeneous 3 :=
    (polyA_isHomogeneous zVarsR1).sub (polyB_isHomogeneous zVarsR1)
  have hlast4 : Fin.last 4 = (4 : Fin 5) := rfl
  fin_cases m
  · have hw : gysinWt ⟨0, by decide⟩ = 2 := rfl
    rw [hw]; exact hpoly Q2_R1 hQ2
  · have hw : gysinWt ⟨1, by decide⟩ = 3 := rfl
    rw [hw]; exact hpoly h_R1 hh
  · have hw : gysinWt ⟨2, by decide⟩ = 2 := rfl
    rw [hw, Fin.sum_univ_castSucc]
    simp only [fzRect, fRect, Fin.lastCases_castSucc, Fin.lastCases_last, Nat.cast_ofNat, mul_one]
    have h4 : ∑ j : Fin 4, v5Rect k j.castSucc * dehom k (MvPolynomial.pderiv j Q1_R1) =
        2 * dehom k Q1_R1 := by
      have := hpoly Q1_R1 hQ1
      rw [Fin.sum_univ_castSucc] at this
      simpa only [Fin.lastCases_castSucc, Fin.lastCases_last, mul_zero, add_zero, Nat.cast_ofNat] using this
    rw [h4, hlast4, v5Rect, z5Rect_last, show wt5 (4 : Fin 5) = 2 by decide, Nat.cast_ofNat]; ring
  · have hw : gysinWt ⟨3, by decide⟩ = 4 := rfl
    rw [hw, Fin.sum_univ_castSucc]
    simp only [fzRect, fRect, Fin.lastCases_castSucc, Fin.lastCases_last, Nat.cast_ofNat]
    have h4 : ∑ j : Fin 4, v5Rect k j.castSucc *
        ((2 * dehom k Q1_R1 - uRect k) * dehom k (MvPolynomial.pderiv j Q1_R1)) =
        (2 * dehom k Q1_R1 - uRect k) * (2 * dehom k Q1_R1) := by
      have hQ1e := hpoly Q1_R1 hQ1
      rw [Fin.sum_univ_castSucc] at hQ1e
      simp only [Fin.lastCases_castSucc, Fin.lastCases_last, mul_zero, add_zero, Nat.cast_ofNat] at hQ1e
      rw [← hQ1e, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [h4, hlast4, v5Rect, z5Rect_last, show wt5 (4 : Fin 5) = 2 by decide, Nat.cast_ofNat]; ring
  · have hw : gysinWt ⟨4, by decide⟩ = 4 := rfl
    rw [hw]; exact hpoly g2_R1 hg2
  · have hw : gysinWt ⟨5, by decide⟩ = 3 := rfl
    rw [hw]; exact hpoly (A_R1 - B_R1) hAB

/-- Exact `t`-derivative of `f₂ f₃ + f₀ f₄ + f₁ f₅ = 0` on `rectOpen k`. -/
theorem fRect_dt_rel (k : Fin 4) :
    ftRect k 2 * fRect k 3 + fRect k 2 * ftRect k 3 +
    ftRect k 0 * fRect k 4 + fRect k 0 * ftRect k 4 +
    ftRect k 1 * fRect k 5 + fRect k 1 * ftRect k 5 = 0 := by
  have hpol : psiPoly zVarsR1 = Q1_R1 ^ 3 + Q2_R1 * g2_R1 + h_R1 * (A_R1 - B_R1) := by
    dsimp only [psiPoly, Q1_R1, Q2_R1, g2_R1, h_R1, A_R1, B_R1, polyCurveH]; ring
  have hd : derR1Poly (Q1_R1 ^ 3 + Q2_R1 * g2_R1 + h_R1 * (A_R1 - B_R1)) = 0 := by
    rw [← hpol, derR1Poly_psiPoly_zVarsR1]
  rw [map_add, map_add, derR1Poly_pow, derR1Poly_mul, derR1Poly_mul] at hd
  have hmap := congrArg (dehom k) hd
  simp only [map_zero, map_add, map_mul, map_pow, map_ofNat, Nat.cast_ofNat,
    show (3 : ℕ) - 1 = 2 by rfl] at hmap
  change dehom k (derR1Poly Q1_R1) * ((uRect k) ^ 2 - uRect k * dehom k Q1_R1 + (dehom k Q1_R1) ^ 2) +
      (uRect k + dehom k Q1_R1) * ((2 * dehom k Q1_R1 - uRect k) * dehom k (derR1Poly Q1_R1)) +
      dehom k (derR1Poly Q2_R1) * dehom k g2_R1 + dehom k Q2_R1 * dehom k (derR1Poly g2_R1) +
      dehom k (derR1Poly h_R1) * dehom k (A_R1 - B_R1) +
      dehom k h_R1 * dehom k (derR1Poly (A_R1 - B_R1)) = 0
  linear_combination hmap

/-- Exact `z_s`-derivative of `f₂ f₃ + f₀ f₄ + f₁ f₅ = u³ + H` on `rectOpen k`: equals `G_s`! -/
theorem fRect_ds_rel (k : Fin 4) (s : Fin 5) :
    fzRect k 2 s * fRect k 3 + fRect k 2 * fzRect k 3 s +
    fzRect k 0 s * fRect k 4 + fRect k 0 * fzRect k 4 s +
    fzRect k 1 s * fRect k 5 + fRect k 1 * fzRect k 5 s = GRect k s := by
  refine Fin.lastCases ?_ (fun j => ?_) s
  · change _ = 3 * (uRect k) ^ 2
    simp only [fzRect, fRect, Fin.lastCases_last]; ring
  · have hpol : MvPolynomial.map (algebraMap K R1) FptSymbols.genericH =
        Q1_R1 ^ 3 + Q2_R1 * g2_R1 + h_R1 * (A_R1 - B_R1) := by
      rw [← psiPoly_zVarsR1_eq_genericH]
      dsimp only [psiPoly, Q1_R1, Q2_R1, g2_R1, h_R1, A_R1, B_R1, polyCurveH]; ring
    have hd := congrArg (fun P => dehom k (MvPolynomial.pderiv j P)) hpol
    rw [MvPolynomial.pderiv_map] at hd
    simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow, map_mul, map_pow,
      show (3 : ℕ) - 1 = 2 by rfl, nsmul_eq_mul, smul_eq_mul, map_ofNat,
      Nat.cast_ofNat] at hd
    simp only [fzRect, fRect, GRect_castSucc, Fin.lastCases_castSucc]
    linear_combination -hd

end FptGysinBindChart

end

theorem solution : FptGysinBindChart.GysinBindChartPart1Bundle where
  kaehler_D_R1 := FptGysinBindChart.kaehler_D_R1
  derR1Poly_coeff := FptGysinBindChart.derR1Poly_coeff
  derR1Poly_monomial := FptGysinBindChart.derR1Poly_monomial
  derR1Poly_C := FptGysinBindChart.derR1Poly_C
  derR1Poly_X := FptGysinBindChart.derR1Poly_X
  derR1Poly_mul := FptGysinBindChart.derR1Poly_mul
  derR1Poly_pow := FptGysinBindChart.derR1Poly_pow
  derR1Poly_isHomogeneous := FptGysinBindChart.derR1Poly_isHomogeneous
  derR1Poly_map_K := FptGysinBindChart.derR1Poly_map_K
  derR1Poly_h_R1 := FptGysinBindChart.derR1Poly_h_R1
  derR1Poly_psiPoly_zVarsR1 := FptGysinBindChart.derR1Poly_psiPoly_zVarsR1
  z5Rect_castSucc := FptGysinBindChart.z5Rect_castSucc
  z5Rect_last := FptGysinBindChart.z5Rect_last
  z5Rect_self := FptGysinBindChart.z5Rect_self
  D_dehom := FptGysinBindChart.D_dehom
  euler_dehom := FptGysinBindChart.euler_dehom
  GRect_castSucc := FptGysinBindChart.GRect_castSucc
  GRect_last := FptGysinBindChart.GRect_last
  uRect_cube_add_H := FptGysinBindChart.uRect_cube_add_H
  euler_GRect := FptGysinBindChart.euler_GRect
  sum_GRect_D_z5Rect := FptGysinBindChart.sum_GRect_D_z5Rect
  ftRect_one_eq := FptGysinBindChart.ftRect_one_eq
  D_fRect := FptGysinBindChart.D_fRect
  euler_fzRect := FptGysinBindChart.euler_fzRect
  fRect_dt_rel := FptGysinBindChart.fRect_dt_rel
  fRect_ds_rel := FptGysinBindChart.fRect_ds_rel
