-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.specialization_specialize_cleared
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T19:06:01.721159+00:00
-- url     : https://prove2.me/submissions/2b57468a-e01e-4560-a510-19c73bdb5540

import Definitions.hex_38.hex_52.Def_HodgeComputerFPT_Specialization_Part1

set_option autoImplicit false

noncomputable section

namespace FptSpecialization

open MvPolynomial HoldoutConstruction FptSuspension
open scoped BigOperators

/-! ### Part 2: Clearing a rational core solution & unconditional specialization to `H_0` -/

/-- Clear a common denominator in `CorePoly` from a solution `W : Fin 4 → CoreRat` of
`twistedDivCore (algebraMap H0) W = algebraMap A`. -/
theorem clear_coreRat_solution {H0 A : CorePoly} (hH0 : H0 ≠ 0)
    (W : Fin 4 → CoreRat)
    (hW : twistedDivCore (algebraMap CorePoly CoreRat H0) W = algebraMap CorePoly CoreRat A) :
    ∃ (G0 : CorePoly) (M0 : Fin 4 → CorePoly), G0 ≠ 0 ∧
      3 * H0 * (G0 * HodgeTestbed.divergence M0 - HodgeTestbed.directional G0 M0) -
        5 * G0 * HodgeTestbed.directional H0 M0 = 3 * H0 * G0 ^ 2 * A := by
  have hrep (i : Fin 4) : ∃ a b : CorePoly, b ≠ 0 ∧
      W i = algebraMap CorePoly CoreRat a / algebraMap CorePoly CoreRat b := by
    obtain ⟨a, b, hb, heq⟩ := IsFractionRing.div_surjective CorePoly (W i)
    exact ⟨a, b, mem_nonZeroDivisors_iff_ne_zero.mp hb, heq.symm⟩
  choose a b hb hWeq using hrep
  let G0 : CorePoly := b 0 * b 1 * b 2 * b 3
  have hG0_ne : G0 ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (hb 0) (hb 1)) (hb 2)) (hb 3)
  let M0 : Fin 4 → CorePoly := fun i =>
    match i with
    | 0 => a 0 * (b 1 * b 2 * b 3)
    | 1 => a 1 * (b 0 * b 2 * b 3)
    | 2 => a 2 * (b 0 * b 1 * b 3)
    | 3 => a 3 * (b 0 * b 1 * b 2)
  have hW_common (i : Fin 4) : W i =
      algebraMap CorePoly CoreRat (M0 i) / algebraMap CorePoly CoreRat G0 := by
    have hb_map (j : Fin 4) : algebraMap CorePoly CoreRat (b j) ≠ 0 := algebraMap_core_ne_zero (hb j)
    match i with
    | 0 =>
      rw [hWeq 0]
      change _ = algebraMap CorePoly CoreRat (a 0 * (b 1 * b 2 * b 3)) /
        algebraMap CorePoly CoreRat (b 0 * b 1 * b 2 * b 3)
      simp only [map_mul]
      exact frac4_0 (algebraMap CorePoly CoreRat (a 0))
        (algebraMap CorePoly CoreRat (b 0)) (algebraMap CorePoly CoreRat (b 1))
        (algebraMap CorePoly CoreRat (b 2)) (algebraMap CorePoly CoreRat (b 3))
        (hb_map 0) (hb_map 1) (hb_map 2) (hb_map 3)
    | 1 =>
      rw [hWeq 1]
      change _ = algebraMap CorePoly CoreRat (a 1 * (b 0 * b 2 * b 3)) /
        algebraMap CorePoly CoreRat (b 0 * b 1 * b 2 * b 3)
      simp only [map_mul]
      exact frac4_1 (algebraMap CorePoly CoreRat (a 1))
        (algebraMap CorePoly CoreRat (b 0)) (algebraMap CorePoly CoreRat (b 1))
        (algebraMap CorePoly CoreRat (b 2)) (algebraMap CorePoly CoreRat (b 3))
        (hb_map 0) (hb_map 1) (hb_map 2) (hb_map 3)
    | 2 =>
      rw [hWeq 2]
      change _ = algebraMap CorePoly CoreRat (a 2 * (b 0 * b 1 * b 3)) /
        algebraMap CorePoly CoreRat (b 0 * b 1 * b 2 * b 3)
      simp only [map_mul]
      exact frac4_2 (algebraMap CorePoly CoreRat (a 2))
        (algebraMap CorePoly CoreRat (b 0)) (algebraMap CorePoly CoreRat (b 1))
        (algebraMap CorePoly CoreRat (b 2)) (algebraMap CorePoly CoreRat (b 3))
        (hb_map 0) (hb_map 1) (hb_map 2) (hb_map 3)
    | 3 =>
      rw [hWeq 3]
      change _ = algebraMap CorePoly CoreRat (a 3 * (b 0 * b 1 * b 2)) /
        algebraMap CorePoly CoreRat (b 0 * b 1 * b 2 * b 3)
      simp only [map_mul]
      exact frac4_3 (algebraMap CorePoly CoreRat (a 3))
        (algebraMap CorePoly CoreRat (b 0)) (algebraMap CorePoly CoreRat (b 1))
        (algebraMap CorePoly CoreRat (b 2)) (algebraMap CorePoly CoreRat (b 3))
        (hb_map 0) (hb_map 1) (hb_map 2) (hb_map 3)
  refine ⟨G0, M0, hG0_ne, ?_⟩
  apply IsFractionRing.injective CorePoly CoreRat
  have hG0_rat := algebraMap_core_ne_zero hG0_ne
  have hH0_rat := algebraMap_core_ne_zero hH0
  have hdiv_i (i : Fin 4) : coreRatDeriv i (W i) =
      (algebraMap CorePoly CoreRat (pderiv i (M0 i)) * algebraMap CorePoly CoreRat G0 -
        algebraMap CorePoly CoreRat (M0 i) * algebraMap CorePoly CoreRat (pderiv i G0)) /
        algebraMap CorePoly CoreRat G0 ^ 2 := by
    rw [hW_common i, fieldDeriv_div (coreRatDeriv i) _ _ hG0_rat,
      coreRatDeriv_algebraMap, coreRatDeriv_algebraMap]
  unfold twistedDivCore at hW
  simp only [hdiv_i] at hW
  simp only [hW_common, coreRatDeriv_algebraMap] at hW
  have hsum_div :
      (∑ i : Fin 4, (algebraMap CorePoly CoreRat (pderiv i (M0 i)) * algebraMap CorePoly CoreRat G0 -
          algebraMap CorePoly CoreRat (M0 i) * algebraMap CorePoly CoreRat (pderiv i G0)) /
          algebraMap CorePoly CoreRat G0 ^ 2) =
      algebraMap CorePoly CoreRat (G0 * HodgeTestbed.divergence M0 - HodgeTestbed.directional G0 M0) /
        algebraMap CorePoly CoreRat G0 ^ 2 := by
    rw [← Finset.sum_div]
    congr 1
    simp only [HodgeTestbed.divergence, HodgeTestbed.directional, map_sub, map_mul, map_sum,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hsum_dir :
      (∑ i : Fin 4, algebraMap CorePoly CoreRat (M0 i) / algebraMap CorePoly CoreRat G0 *
          algebraMap CorePoly CoreRat (pderiv i H0)) =
      algebraMap CorePoly CoreRat (HodgeTestbed.directional H0 M0) /
        algebraMap CorePoly CoreRat G0 := by
    have hterm (i : Fin 4) : algebraMap CorePoly CoreRat (M0 i) / algebraMap CorePoly CoreRat G0 *
        algebraMap CorePoly CoreRat (pderiv i H0) =
        algebraMap CorePoly CoreRat (pderiv i H0 * M0 i) / algebraMap CorePoly CoreRat G0 := by
      rw [div_mul_eq_mul_div, ← map_mul, mul_comm (M0 i)]
    simp only [hterm, ← Finset.sum_div, HodgeTestbed.directional, map_sum]
  rw [hsum_div, hsum_dir] at hW
  have hgoal := clear_twisted_div_field _ _ _ _ _ hH0_rat hG0_rat three_ne_zero_coreRat hW
  simpa only [map_sub, map_mul, map_pow, map_ofNat] using hgoal

/-- Switch ring map from `MvPolynomial (Fin 4) (Polynomial ℂ)` to `Polynomial (MvPolynomial (Fin 4) ℂ)`. -/
private def polySwitch : MvPolynomial (Fin 4) (Polynomial ℂ) →+* PolyS :=
  MvPolynomial.eval₂Hom (Polynomial.mapRingHom MvPolynomial.C)
    (fun i => Polynomial.C (MvPolynomial.X i))

private theorem polySwitch_C (q : Polynomial ℂ) :
    polySwitch (MvPolynomial.C q) = q.map MvPolynomial.C := by
  simp [polySwitch]

private theorem polySwitch_X (i : Fin 4) :
    polySwitch (MvPolynomial.X i) = Polynomial.C (MvPolynomial.X i) := by
  simp [polySwitch]

private theorem polySwitch_eval (a : ℂ) (p : MvPolynomial (Fin 4) (Polynomial ℂ)) :
    (polySwitch p).eval (MvPolynomial.C a) = MvPolynomial.map (Polynomial.evalRingHom a) p := by
  induction p using MvPolynomial.induction_on with
  | C q =>
    rw [polySwitch_C, MvPolynomial.map_C]
    change (q.map MvPolynomial.C).eval (MvPolynomial.C a) = MvPolynomial.C (q.eval a)
    induction q using Polynomial.induction_on' with
    | add p₁ p₂ h₁ h₂ => simp only [Polynomial.map_add, Polynomial.eval_add, map_add, h₁, h₂]
    | monomial n r =>
      simp only [Polynomial.map_monomial, Polynomial.eval_monomial, map_mul, map_pow]
  | add p q hp hq =>
    simp only [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, polySwitch_X, Polynomial.eval_mul, Polynomial.eval_C, hp,
      MvPolynomial.map_X]

private theorem polySwitch_pderiv (i : Fin 4) (p : MvPolynomial (Fin 4) (Polynomial ℂ)) :
    polySpatialDeriv i (polySwitch p) = polySwitch (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C q =>
    rw [polySwitch_C, pderiv_C, map_zero]
    ext n
    rw [polySpatialDeriv_coeff, Polynomial.coeff_map, pderiv_C, Polynomial.coeff_zero]
  | add p q hp hq =>
    simp only [map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, polySwitch_X, (polySpatialDeriv i).leibniz, hp, pderiv_mul, map_add, map_mul,
      map_mul, polySwitch_X]
    simp only [smul_eq_mul]
    have hX : polySpatialDeriv i (Polynomial.C (MvPolynomial.X j : CorePoly)) =
        polySwitch (pderiv i (MvPolynomial.X j : MvPolynomial (Fin 4) (Polynomial ℂ))) := by
      rw [polySpatialDeriv_C]
      by_cases h : j = i
      · subst h
        simp [polySwitch]
      · simp [pderiv_X_of_ne h]
    rw [hX]
    ring

/-- Unconditional pole-removal specialization of a cleared polynomial core PDE over `ℂ[t_e][z]`
to any target parameter `t0` with `H_param(t0) ≠ 0`. -/
theorem specialize_cleared_pde {E : Type*} [Fintype E]
    (H_param : MvPolynomial (Fin 4) (MvPolynomial E ℂ))
    (t0 : E → ℂ) (H0 A : CorePoly)
    (hH0_eq : MvPolynomial.map (MvPolynomial.eval t0) H_param = H0)
    (hH0_ne : H0 ≠ 0)
    (G : MvPolynomial (Fin 4) (MvPolynomial E ℂ))
    (M : Fin 4 → MvPolynomial (Fin 4) (MvPolynomial E ℂ))
    (hG_ne : G ≠ 0)
    (hPDE : 3 * H_param * (G * HodgeTestbed.divergence M - HodgeTestbed.directional G M) -
            5 * G * HodgeTestbed.directional H_param M =
            3 * H_param * G ^ 2 * MvPolynomial.map MvPolynomial.C A) :
    ∃ (G0 : CorePoly) (M0 : Fin 4 → CorePoly), G0 ≠ 0 ∧
      3 * H0 * (G0 * HodgeTestbed.divergence M0 - HodgeTestbed.directional G0 M0) -
        5 * G0 * HodgeTestbed.directional H0 M0 = 3 * H0 * G0 ^ 2 * A := by
  -- Step 1: Pick a nonzero spatial coefficient of G and a complex point t1 where it is nonzero.
  have hex_α : ∃ α : Fin 4 →₀ ℕ, G.coeff α ≠ 0 := by
    by_contra h
    push Not at h
    exact hG_ne (MvPolynomial.ext G 0 fun α => by simpa using h α)
  obtain ⟨α, hα⟩ := hex_α
  have hex_t1 : ∃ t1 : E → ℂ, MvPolynomial.eval t1 (G.coeff α) ≠ 0 := by
    by_contra h
    push Not at h
    have hz : G.coeff α = 0 := MvPolynomial.funext fun x => by simpa using h x
    exact hα hz
  obtain ⟨t1, ht1⟩ := hex_t1
  -- Step 2: Restrict along the affine line t(s) = t0 + s * (t1 - t0) into PolyS = (ℂ[z])[s].
  let lineHom : MvPolynomial E ℂ →+* Polynomial ℂ :=
    MvPolynomial.eval₂Hom Polynomial.C
      (fun e => Polynomial.C (t0 e) + Polynomial.C (t1 e - t0 e) * Polynomial.X)
  have hline_eval0 (q : MvPolynomial E ℂ) :
      (lineHom q).eval 0 = MvPolynomial.eval t0 q := by
    induction q using MvPolynomial.induction_on with
    | C c => simp [lineHom]
    | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
    | mul_X p e hp =>
      rw [map_mul, map_mul, Polynomial.eval_mul, hp]
      simp [lineHom]
  have hline_eval1 (q : MvPolynomial E ℂ) :
      (lineHom q).eval 1 = MvPolynomial.eval t1 q := by
    induction q using MvPolynomial.induction_on with
    | C c => simp [lineHom]
    | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
    | mul_X p e hp =>
      rw [map_mul, map_mul, Polynomial.eval_mul, hp]
      simp [lineHom]
  let φ : MvPolynomial (Fin 4) (MvPolynomial E ℂ) →+* PolyS :=
    polySwitch.comp (MvPolynomial.map lineHom)
  have hφ_eval0 (p : MvPolynomial (Fin 4) (MvPolynomial E ℂ)) :
      (φ p).coeff 0 = MvPolynomial.map (MvPolynomial.eval t0) p := by
    have h0 : (φ p).coeff 0 = (φ p).eval (MvPolynomial.C 0) := by
      rw [MvPolynomial.C_0, Polynomial.coeff_zero_eq_eval_zero]
    have hcomp0 : (Polynomial.evalRingHom 0).comp lineHom = MvPolynomial.eval t0 := by
      apply RingHom.ext; intro q; exact hline_eval0 q
    rw [h0]
    change (polySwitch (MvPolynomial.map lineHom p)).eval (MvPolynomial.C 0) = _
    rw [polySwitch_eval 0, MvPolynomial.map_map, hcomp0]
  have hφ_eval1 (p : MvPolynomial (Fin 4) (MvPolynomial E ℂ)) :
      (φ p).eval (MvPolynomial.C 1) = MvPolynomial.map (MvPolynomial.eval t1) p := by
    have hcomp1 : (Polynomial.evalRingHom 1).comp lineHom = MvPolynomial.eval t1 := by
      apply RingHom.ext; intro q; exact hline_eval1 q
    change (polySwitch (MvPolynomial.map lineHom p)).eval (MvPolynomial.C 1) = _
    rw [polySwitch_eval 1, MvPolynomial.map_map, hcomp1]
  have hφ_pderiv (i : Fin 4) (p : MvPolynomial (Fin 4) (MvPolynomial E ℂ)) :
      polySpatialDeriv i (φ p) = φ (pderiv i p) := by
    change polySpatialDeriv i (polySwitch (MvPolynomial.map lineHom p)) =
      polySwitch (MvPolynomial.map lineHom (pderiv i p))
    rw [polySwitch_pderiv, MvPolynomial.pderiv_map]
  have hφ_const (P : CorePoly) : φ (MvPolynomial.map MvPolynomial.C P) = Polynomial.C P := by
    induction P using MvPolynomial.induction_on with
    | C c =>
      rw [MvPolynomial.map_C]
      change polySwitch (MvPolynomial.map lineHom (MvPolynomial.C (MvPolynomial.C c))) = _
      rw [MvPolynomial.map_C, polySwitch_C]
      simp [lineHom]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p j hp =>
      rw [map_mul, map_mul, hp, MvPolynomial.map_X]
      have hX : φ (MvPolynomial.X j) = Polynomial.C (MvPolynomial.X j) := by
        change polySwitch (MvPolynomial.map lineHom (MvPolynomial.X j)) = _
        rw [MvPolynomial.map_X, polySwitch_X]
      rw [hX, map_mul]
  -- Step 3: Factor out s^m from G_s = φ G.
  let H_s : PolyS := φ H_param
  let G_s : PolyS := φ G
  let M_s : Fin 4 → PolyS := fun i => φ (M i)
  have hHs0 : H_s.coeff 0 = H0 := by rw [hφ_eval0, hH0_eq]
  have hHs0_ne : H_s.coeff 0 ≠ 0 := hHs0 ▸ hH0_ne
  have hHs_ne : H_s ≠ 0 := fun h => hHs0_ne (by simp [h])
  have hGs_ne : G_s ≠ 0 := by
    intro h0
    have h1 := congrArg (fun q : PolyS => (q.eval (MvPolynomial.C 1)).coeff α) h0
    rw [Polynomial.eval_zero, show (0 : CorePoly).coeff α = 0 from rfl,
      hφ_eval1, MvPolynomial.coeff_map] at h1
    exact ht1 h1
  let m : ℕ := G_s.natTrailingDegree
  have hdvd : Polynomial.X ^ m ∣ G_s :=
    Polynomial.X_pow_dvd_iff.mpr fun d hd => Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hd
  obtain ⟨G_tilde, hGs_eq⟩ := hdvd
  have hGt0_ne : G_tilde.coeff 0 ≠ 0 := by
    have hm : G_s.coeff m ≠ 0 := Polynomial.coeff_natTrailingDegree_ne_zero.mpr hGs_ne
    have hcoeff : (Polynomial.X ^ m * G_tilde).coeff m = G_tilde.coeff 0 := by
      simpa using Polynomial.coeff_X_pow_mul G_tilde m 0
    rwa [hGs_eq, hcoeff] at hm
  have hGt_ne : G_tilde ≠ 0 := fun h => hGt0_ne (by simp [h])
  -- Step 4: Cancel s^m from φ(hPDE) and verify D_{H_s}(M_s / G_tilde) = s^m * A in RatS.
  have hPDE_s : 3 * H_s * (G_s * (∑ i : Fin 4, polySpatialDeriv i (M_s i)) -
        (∑ i : Fin 4, polySpatialDeriv i G_s * M_s i)) -
      5 * G_s * (∑ i : Fin 4, polySpatialDeriv i H_s * M_s i) =
      3 * H_s * G_s ^ 2 * Polynomial.C A := by
    have h := congrArg φ hPDE
    simp only [HodgeTestbed.divergence, HodgeTestbed.directional, map_sub, map_mul, map_pow,
      map_sum, map_ofNat, ← hφ_pderiv, hφ_const] at h
    exact h
  have hdp_Gs (i : Fin 4) :
      polySpatialDeriv i G_s = Polynomial.X ^ m * polySpatialDeriv i G_tilde := by
    rw [hGs_eq, (polySpatialDeriv i).leibniz, polySpatialDeriv_X_pow i m]
    simp only [smul_eq_mul, mul_zero, add_zero]
  have hPDE_cancel :
      3 * H_s * (G_tilde * (∑ i : Fin 4, polySpatialDeriv i (M_s i)) -
        (∑ i : Fin 4, polySpatialDeriv i G_tilde * M_s i)) -
      5 * G_tilde * (∑ i : Fin 4, polySpatialDeriv i H_s * M_s i) =
      3 * H_s * G_tilde ^ 2 * (Polynomial.X ^ m * Polynomial.C A) := by
    apply mul_left_cancel₀ (pow_ne_zero m (Polynomial.X_ne_zero : (Polynomial.X : PolyS) ≠ 0))
    have hsum_dir : (∑ i : Fin 4, polySpatialDeriv i G_s * M_s i) =
        Polynomial.X ^ m * (∑ i : Fin 4, polySpatialDeriv i G_tilde * M_s i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [hdp_Gs i]; ring
    rw [hsum_dir, hGs_eq] at hPDE_s
    linear_combination hPDE_s
  let W_tilde : Fin 4 → RatS := fun i =>
    algebraMap PolyS RatS (M_s i) / algebraMap PolyS RatS G_tilde
  have hW_reg (i : Fin 4) : RegularAtZero (W_tilde i) := regularAtZero_div_poly hGt0_ne
  have hHs_rat := algebraMap_polyS_ne_zero hHs0_ne
  have hGt_rat := algebraMap_polyS_ne_zero hGt0_ne
  have hDH_W : twistedDivS (algebraMap PolyS RatS H_s) W_tilde =
      algebraMap PolyS RatS (Polynomial.X ^ m * Polynomial.C A) := by
    unfold twistedDivS
    have hdiv_i (i : Fin 4) : ratSpatialDeriv i (W_tilde i) =
        (algebraMap PolyS RatS (polySpatialDeriv i (M_s i)) * algebraMap PolyS RatS G_tilde -
          algebraMap PolyS RatS (M_s i) * algebraMap PolyS RatS (polySpatialDeriv i G_tilde)) /
          algebraMap PolyS RatS G_tilde ^ 2 := by
      rw [fieldDeriv_div (ratSpatialDeriv i) _ _ hGt_rat,
        ratSpatialDeriv_algebraMap, ratSpatialDeriv_algebraMap]
    simp only [hdiv_i]
    simp only [ratSpatialDeriv_algebraMap, W_tilde]
    have hsum1 :
        (∑ i : Fin 4,
          (algebraMap PolyS RatS (polySpatialDeriv i (M_s i)) * algebraMap PolyS RatS G_tilde -
            algebraMap PolyS RatS (M_s i) * algebraMap PolyS RatS (polySpatialDeriv i G_tilde)) /
            algebraMap PolyS RatS G_tilde ^ 2) =
        algebraMap PolyS RatS (G_tilde * (∑ i : Fin 4, polySpatialDeriv i (M_s i)) -
            (∑ i : Fin 4, polySpatialDeriv i G_tilde * M_s i)) /
          algebraMap PolyS RatS G_tilde ^ 2 := by
      rw [← Finset.sum_div]
      congr 1
      simp only [map_sub, map_mul, map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro i _; ring
    have hsum2 :
        (∑ i : Fin 4, algebraMap PolyS RatS (M_s i) / algebraMap PolyS RatS G_tilde *
            algebraMap PolyS RatS (polySpatialDeriv i H_s)) =
        algebraMap PolyS RatS (∑ i : Fin 4, polySpatialDeriv i H_s * M_s i) /
          algebraMap PolyS RatS G_tilde := by
      have ht (i : Fin 4) : algebraMap PolyS RatS (M_s i) / algebraMap PolyS RatS G_tilde *
          algebraMap PolyS RatS (polySpatialDeriv i H_s) =
          algebraMap PolyS RatS (polySpatialDeriv i H_s * M_s i) /
            algebraMap PolyS RatS G_tilde := by
        rw [div_mul_eq_mul_div, ← map_mul, mul_comm (M_s i)]
      simp only [ht, ← Finset.sum_div, map_sum]
    rw [hsum1, hsum2]
    have hc : 3 * algebraMap PolyS RatS H_s *
          algebraMap PolyS RatS (G_tilde * (∑ i : Fin 4, polySpatialDeriv i (M_s i)) -
            (∑ i : Fin 4, polySpatialDeriv i G_tilde * M_s i)) -
        5 * algebraMap PolyS RatS G_tilde *
          algebraMap PolyS RatS (∑ i : Fin 4, polySpatialDeriv i H_s * M_s i) =
        3 * algebraMap PolyS RatS H_s * algebraMap PolyS RatS G_tilde ^ 2 *
          algebraMap PolyS RatS (Polynomial.X ^ m * Polynomial.C A) := by
      have h0 := congrArg (algebraMap PolyS RatS) hPDE_cancel
      simpa only [map_sub, map_mul, map_pow, map_ofNat] using h0
    exact twisted_div_of_cleared_field _ _ _ _ _ hHs_rat hGt_rat three_ne_zero_ratS hc
  -- Step 5: Apply ∇_s^m and evaluate at s = 0, dividing by m! ≠ 0.
  let Wm : Fin 4 → RatS := fun i => (twistedNablaS (algebraMap PolyS RatS H_s))^[m] (W_tilde i)
  have hWm_reg (i : Fin 4) : RegularAtZero (Wm i) :=
    regularAtZero_iterate_twistedNablaS hHs0_ne m (hW_reg i)
  obtain ⟨r, hr_reg, hnab_m⟩ := iterate_twistedNablaS_X_pow hHs0_ne A m m (le_refl m)
  have hDH_Wm : twistedDivS (algebraMap PolyS RatS H_s) Wm =
      (m.factorial : RatS) * algebraMap PolyS RatS (Polynomial.C A) +
        algebraMap PolyS RatS Polynomial.X * r := by
    have hcomm := twistedDivS_iterate_twistedNablaS (algebraMap PolyS RatS H_s) hHs_rat m W_tilde
    rw [hDH_W] at hcomm
    rw [hcomm, hnab_m]
    simp [Nat.descFactorial_self]
  obtain ⟨hreg_lhs, hev_lhs⟩ := evalAtZero_twistedDivS hHs0_ne hWm_reg
  have hreg_rhs : RegularAtZero ((m.factorial : RatS) * algebraMap PolyS RatS (Polynomial.C A) +
      algebraMap PolyS RatS Polynomial.X * r) :=
    regularAtZero_add (regularAtZero_mul (regularAtZero_natCast _) (regularAtZero_algebraMap _))
      (regularAtZero_mul (regularAtZero_algebraMap _) hr_reg)
  have hev_rhs : evalAtZero _ hreg_rhs =
      (m.factorial : CoreRat) * algebraMap CorePoly CoreRat A := by
    rw [evalAtZero_add (regularAtZero_mul (regularAtZero_natCast _) (regularAtZero_algebraMap _))
          (regularAtZero_mul (regularAtZero_algebraMap _) hr_reg),
        evalAtZero_mul (regularAtZero_natCast _) (regularAtZero_algebraMap _),
        evalAtZero_mul (regularAtZero_algebraMap _) hr_reg,
        evalAtZero_algebraMap, evalAtZero_algebraMap]
    have hnat : evalAtZero (m.factorial : RatS) (regularAtZero_natCast m.factorial) =
        (m.factorial : CoreRat) := by
      rw [evalAtZero_eq (regularAtZero_natCast m.factorial) (m.factorial : PolyS) 1
        (by rw [Polynomial.coeff_one]; simp) (by simp only [map_natCast, map_one, div_one]),
        Polynomial.coeff_one]
      have hcm : ((m.factorial : PolyS)).coeff 0 = (m.factorial : CorePoly) := by
        rw [show (m.factorial : PolyS) = Polynomial.C (m.factorial : CorePoly) by simp,
          Polynomial.coeff_C_zero]
      rw [hcm]
      simp
    rw [hnat]
    simp
  have heq_ev : twistedDivCore (algebraMap CorePoly CoreRat H0)
      (fun i => evalAtZero (Wm i) (hWm_reg i)) =
      (m.factorial : CoreRat) * algebraMap CorePoly CoreRat A := by
    rw [← hHs0, ← hev_lhs, evalAtZero_congr hDH_Wm hreg_lhs hreg_rhs, hev_rhs]
  have hfac_ne : (m.factorial : CoreRat) ≠ 0 :=
    natCast_ne_zero_coreRat (Nat.factorial_ne_zero m)
  let W_spec : Fin 4 → CoreRat := fun i => (m.factorial : CoreRat)⁻¹ * evalAtZero (Wm i) (hWm_reg i)
  have hW_spec : twistedDivCore (algebraMap CorePoly CoreRat H0) W_spec =
      algebraMap CorePoly CoreRat A := by
    have hscale : twistedDivCore (algebraMap CorePoly CoreRat H0) W_spec =
        (m.factorial : CoreRat)⁻¹ *
          twistedDivCore (algebraMap CorePoly CoreRat H0) (fun i => evalAtZero (Wm i) (hWm_reg i)) := by
      unfold twistedDivCore W_spec
      have hd_inv (i : Fin 4) : coreRatDeriv i ((m.factorial : CoreRat)⁻¹) = 0 := by
        have hnat : coreRatDeriv i (m.factorial : CoreRat) = 0 :=
          deriv_natCast_zero (coreRatDeriv i) m.factorial
        rw [inv_eq_one_div, fieldDeriv_div (coreRatDeriv i) 1 _ hfac_ne,
          (coreRatDeriv i).map_one_eq_zero, hnat]
        ring
      have hterm1 (i : Fin 4) :
          coreRatDeriv i ((m.factorial : CoreRat)⁻¹ * evalAtZero (Wm i) (hWm_reg i)) =
          (m.factorial : CoreRat)⁻¹ * coreRatDeriv i (evalAtZero (Wm i) (hWm_reg i)) := by
        rw [(coreRatDeriv i).leibniz, hd_inv i]; simp
      have hterm2 (i : Fin 4) :
          (m.factorial : CoreRat)⁻¹ * evalAtZero (Wm i) (hWm_reg i) *
            coreRatDeriv i (algebraMap CorePoly CoreRat H0) =
          (m.factorial : CoreRat)⁻¹ * (evalAtZero (Wm i) (hWm_reg i) *
            coreRatDeriv i (algebraMap CorePoly CoreRat H0)) := by ring
      simp only [hterm1, hterm2, ← Finset.mul_sum]
      ring
    rw [hscale, heq_ev, inv_mul_cancel_left₀ hfac_ne]
  exact clear_coreRat_solution hH0_ne W_spec hW_spec

end FptSpecialization

end

universe u

theorem solution {E : Type u} [Fintype E]
    (H_param : MvPolynomial (Fin 4) (MvPolynomial E ℂ))
    (t0 : E → ℂ) (H0 A : FptSuspension.CorePoly)
    (hH0_eq : MvPolynomial.map (MvPolynomial.eval t0) H_param = H0)
    (hH0_ne : H0 ≠ 0)
    (G : MvPolynomial (Fin 4) (MvPolynomial E ℂ))
    (M : Fin 4 → MvPolynomial (Fin 4) (MvPolynomial E ℂ))
    (hG_ne : G ≠ 0)
    (hPDE : 3 * H_param * (G * HodgeTestbed.divergence M - HodgeTestbed.directional G M) -
            5 * G * HodgeTestbed.directional H_param M =
            3 * H_param * G ^ 2 * MvPolynomial.map MvPolynomial.C A) :
    ∃ (G0 : FptSuspension.CorePoly) (M0 : Fin 4 → FptSuspension.CorePoly), G0 ≠ 0 ∧
      3 * H0 * (G0 * HodgeTestbed.divergence M0 - HodgeTestbed.directional G0 M0) -
        5 * G0 * HodgeTestbed.directional H0 M0 = 3 * H0 * G0 ^ 2 * A :=
  FptSpecialization.specialize_cleared_pde H_param t0 H0 A hH0_eq hH0_ne G M hG_ne hPDE
