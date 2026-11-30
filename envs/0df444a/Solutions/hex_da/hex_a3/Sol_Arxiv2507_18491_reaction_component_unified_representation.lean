-- Prove2me | solution 1 for Arxiv2507_18491.reaction_component_unified_representation
-- status  : ACCEPTED   (prove)
-- author  : @jdenwood
-- created : 2026-11-30T03:23:37.801686+00:00
-- url     : https://prove2.me/submissions/89bc0321-ab5c-40fa-b93e-c82341388103

import Mathlib
import Definitions.hex_6c.hex_7d.Def_Arxiv2507_18491_Basic

open MeasureTheory Filter Topology

namespace Sol_FMM_goal
open Arxiv2507_18491

lemma part1 (kr kx ky : ℝ) (e : ℂ) (hk : 0 < kr) (he : e ≠ 0)
    (hx : (kx : ℂ) = kr * (e + e⁻¹) / 2) (hy : (ky : ℂ) = kr * (e - e⁻¹) / (2 * Complex.I)) :
    J1 + ((kr : ℂ) ^ 2)⁻¹ • J5 kx ky = M1 + e ^ 2 • M2 + (e⁻¹) ^ 2 • M3 ∧
      J2 = M6 ∧
      (-Complex.I / (kr : ℂ)) • J3 kx ky = e • M4 + e⁻¹ • M5 ∧
      (-Complex.I / (kr : ℂ)) • J4 kx ky = e • M4.transpose + e⁻¹ • M5.transpose ∧
      (-((kr : ℂ) ^ 2)⁻¹) • J5 kx ky = M1 - e ^ 2 • M2 - (e⁻¹) ^ 2 • M3 := by
  have hk' : (kr : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [J1, J2, J3, J4, J5, M1, M2, M3, M4, M5, M6, Matrix.transpose_apply, hx, hy] <;>
    field_simp <;> ring_nf <;> simp only [Complex.I_sq] <;> ring

set_option maxHeartbeats 4000000 in
lemma part2 (k muL : ℕ → ℝ) (d : ℕ → ℝ) (l l' : ℕ) (a b : Dir) (phiD psiD : ℝ → ℂ)
    (kr kx ky z z' : ℝ) (e : ℂ) (hk : 0 < kr) (he : e ≠ 0)
    (hx : (kx : ℂ) = kr * (e + e⁻¹) / 2) (hy : (ky : ℂ) = kr * (e - e⁻¹) / (2 * Complex.I))
    (hkr : krhoOf kx ky = kr) (hkz : vkz (k l') kr ≠ 0) :
    GhatReac k muL d l l' a b phiD psiD kx ky z z' =
      (Complex.I / 2 * Zfun k d l l' a b kr z z') •
        (sig1 (k l) (k l') (muL l) (muL l') a b phiD psiD kr • M1
          + (sig3c (k l) (k l') (muL l) (muL l') a b phiD psiD kr * e ^ 2) • M2
          + (sig3c (k l) (k l') (muL l) (muL l') a b phiD psiD kr * e⁻¹ ^ 2) • M3
          + (sig2 (k l) (k l') (muL l) (muL l') a psiD kr * e) • M4
          + (sig2 (k l) (k l') (muL l) (muL l') a psiD kr * e⁻¹) • M5
          + (sig4 (k l) (muL l) (muL l') b psiD kr * e) • M4.transpose
          + (sig4 (k l) (muL l) (muL l') b psiD kr * e⁻¹) • M5.transpose
          + sig5 (k l) (k l') (muL l) (muL l') psiD kr • M6) := by
  have hk' : (kr : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hr2 : (((kx ^ 2 + ky ^ 2 : ℝ)) : ℂ) = (kr : ℂ) ^ 2 := by
    push_cast; rw [hx, hy]; field_simp; ring_nf; simp only [Complex.I_sq]; ring
  unfold GhatReac Theta sig1 sig3c sig2 sig4 sig5
  rw [hkr]
  simp only [hr2]
  generalize vkz (k l) kr = kz at *
  generalize vkz (k l') kr = kz' at *
  generalize gam (k l) (muL l) (muL l') = g
  generalize Zfun k d l l' a b kr z z' = Z
  generalize phiD kr = φ
  generalize psiD kr = ψ
  cases a <;> cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [J1, J2, J3, J4, J5, M1, M2, M3, M4, M5, M6, Matrix.transpose_apply, hx, hy] <;>
    field_simp <;> ring_nf <;> simp only [Complex.I_sq] <;> ring

lemma Zfun_eq_calZ (k : ℕ → ℝ) (d : ℕ → ℝ) (l l' : ℕ) (a b : Dir) (kr z z' : ℝ) :
    Zfun k d l l' a b kr z z' =
      calZ (sgnS l l' b) (k l) (k l') kr (effZ d l l' a b z) (polZ d l l' b z') := by
  cases a <;> cases b <;> simp only [Zfun, calZ, sgnS, effZ, polZ, Bool.false_eq_true, ↓reduceIte] <;>
    split_ifs <;> (congr 1; push_cast; ring)

lemma eia_props (kx ky : ℝ) (hk : 0 < krhoOf kx ky) :
    eia kx ky ≠ 0 ∧
    (kx : ℂ) = krhoOf kx ky * (eia kx ky + (eia kx ky)⁻¹) / 2 ∧
    (ky : ℂ) = krhoOf kx ky * (eia kx ky - (eia kx ky)⁻¹) / (2 * Complex.I) := by
  set kr := krhoOf kx ky with hkr
  have hk' : (kr : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hr2 : (kr : ℂ) ^ 2 = (kx : ℂ) ^ 2 + (ky : ℂ) ^ 2 := by
    have : kr ^ 2 = kx ^ 2 + ky ^ 2 := by
      rw [hkr, krhoOf, Real.sq_sqrt (by positivity)]
    exact_mod_cast this
  have hne : (kx : ℂ) + ky * Complex.I ≠ 0 := by
    intro h
    have : (kr : ℂ) ^ 2 = ((kx : ℂ) + ky * Complex.I) * ((kx : ℂ) - ky * Complex.I) := by
      rw [hr2]; ring_nf; simp only [Complex.I_sq]; ring
    rw [h, zero_mul] at this
    exact hk' (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this)
  have hinv : (eia kx ky)⁻¹ = ((kx : ℂ) - ky * Complex.I) / kr := by
    unfold eia; rw [← hkr, inv_div]
    field_simp
    linear_combination hr2 + (ky : ℂ) ^ 2 * Complex.I_sq
  refine ⟨?_, ?_, ?_⟩
  · unfold eia; rw [← hkr]; exact div_ne_zero hne hk'
  · rw [hinv]; unfold eia; rw [← hkr]; field_simp; ring
  · rw [hinv]; unfold eia; rw [← hkr]; field_simp; ring_nf

lemma circle_null (c : ℝ) : volume {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 = c} = 0 := by
  have hm : MeasurableSet {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 = c} :=
    (isClosed_eq (by fun_prop) continuous_const).measurableSet
  rw [Measure.volume_eq_prod, Measure.measure_prod_null hm]
  refine Filter.Eventually.of_forall (fun x => ?_)
  simp only [Pi.zero_apply]
  apply Set.Finite.measure_zero
  apply (Set.toFinite ({Real.sqrt (c - x ^ 2), -Real.sqrt (c - x ^ 2)} : Set ℝ)).subset
  intro y hy
  simp only [Set.mem_preimage, Set.mem_setOf_eq] at hy
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  have hy2 : y ^ 2 = c - x ^ 2 := by linarith
  have h0 : 0 ≤ c - x ^ 2 := by rw [← hy2]; positivity
  have hs : Real.sqrt (c - x ^ 2) ^ 2 = c - x ^ 2 := Real.sq_sqrt h0
  have : (y - Real.sqrt (c - x ^ 2)) * (y + Real.sqrt (c - x ^ 2)) = 0 := by
    linear_combination hy2 - hs
  rcases mul_eq_zero.1 this with h | h
  · left; linarith
  · right; linarith

lemma good_ae (k' : ℝ) :
    ∀ᵐ p : ℝ × ℝ ∂volume, 0 < krhoOf p.1 p.2 ∧ vkz k' (krhoOf p.1 p.2) ≠ 0 := by
  have h1 := measure_eq_zero_iff_ae_notMem.1 (circle_null 0)
  have h2 := measure_eq_zero_iff_ae_notMem.1 (circle_null (k' ^ 2))
  filter_upwards [h1, h2] with p hp1 hp2
  have hsq : krhoOf p.1 p.2 ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
    rw [krhoOf, Real.sq_sqrt (by positivity)]
  refine ⟨?_, ?_⟩
  · rw [krhoOf]; apply Real.sqrt_pos.2
    rcases (show 0 ≤ p.1 ^ 2 + p.2 ^ 2 by positivity).lt_or_eq with h | h
    · exact h
    · exact absurd h.symm hp1
  · unfold vkz
    split_ifs with h
    · intro h0
      have : Real.sqrt (k' ^ 2 - krhoOf p.1 p.2 ^ 2) = 0 := by exact_mod_cast h0
      rw [Real.sqrt_eq_zero'] at this
      exact hp2 (show p.1 ^ 2 + p.2 ^ 2 = k' ^ 2 by linarith)
    · intro h0
      rcases mul_eq_zero.1 h0 with h0 | h0
      · exact Complex.I_ne_zero h0
      · have : Real.sqrt (krhoOf p.1 p.2 ^ 2 - k' ^ 2) = 0 := by exact_mod_cast h0
        rw [Real.sqrt_eq_zero'] at this
        exact h (by linarith)

lemma pointwise (k muL : ℕ → ℝ) (d : ℕ → ℝ) (l l' : ℕ) (a b : Dir) (phiD psiD : ℝ → ℂ)
    (r r' : ℝ × ℝ × ℝ) (i j : Fin 3) (p : ℝ × ℝ) (hk : 0 < krhoOf p.1 p.2)
    (hkz : vkz (k l') (krhoOf p.1 p.2) ≠ 0) :
    GhatReac k muL d l l' a b phiD psiD p.1 p.2 r.2.2 r'.2.2 i j *
      Complex.exp (Complex.I * ((p.1 : ℂ) * (r.1 - r'.1) + (p.2 : ℂ) * (r.2.1 - r'.2.1))) =
    Complex.I / 2 *
      (opLIntegrand k d l l' a b 0 (sig1 (k l) (k l') (muL l) (muL l') a b phiD psiD) r r' p * M1 i j
      + opLIntegrand k d l l' a b 2 (sig3c (k l) (k l') (muL l) (muL l') a b phiD psiD) r r' p * M2 i j
      + opLIntegrand k d l l' a b (-2) (sig3c (k l) (k l') (muL l) (muL l') a b phiD psiD) r r' p * M3 i j
      + opLIntegrand k d l l' a b 1 (sig2 (k l) (k l') (muL l) (muL l') a psiD) r r' p * M4 i j
      + opLIntegrand k d l l' a b (-1) (sig2 (k l) (k l') (muL l) (muL l') a psiD) r r' p * M5 i j
      + opLIntegrand k d l l' a b 1 (sig4 (k l) (muL l) (muL l') b psiD) r r' p * M4.transpose i j
      + opLIntegrand k d l l' a b (-1) (sig4 (k l) (muL l) (muL l') b psiD) r r' p * M5.transpose i j
      + opLIntegrand k d l l' a b 0 (sig5 (k l) (k l') (muL l) (muL l') psiD) r r' p * M6 i j) := by
  obtain ⟨he, hx, hy⟩ := eia_props p.1 p.2 hk
  rw [part2 k muL d l l' a b phiD psiD (krhoOf p.1 p.2) p.1 p.2 r.2.2 r'.2.2 (eia p.1 p.2) hk he
    hx hy rfl hkz, Zfun_eq_calZ]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, opLIntegrand, calE, effLoc, polLoc,
    zpow_zero, zpow_one, zpow_neg, zpow_two, inv_pow]
  ring

lemma part3 (k muL : ℕ → ℝ) (d : ℕ → ℝ) (l l' : ℕ) (a b : Dir) (phiD psiD : ℝ → ℂ)
    (r r' : ℝ × ℝ × ℝ)
    (hgood : ∀ᵐ p : ℝ × ℝ ∂volume, 0 < krhoOf p.1 p.2 ∧ vkz (k l') (krhoOf p.1 p.2) ≠ 0)
    (h1 : Integrable (opLIntegrand k d l l' a b 0
      (sig1 (k l) (k l') (muL l) (muL l') a b phiD psiD) r r'))
    (h2 : Integrable (opLIntegrand k d l l' a b 2
      (sig3c (k l) (k l') (muL l) (muL l') a b phiD psiD) r r'))
    (h3 : Integrable (opLIntegrand k d l l' a b (-2)
      (sig3c (k l) (k l') (muL l) (muL l') a b phiD psiD) r r'))
    (h4 : Integrable (opLIntegrand k d l l' a b 1 (sig2 (k l) (k l') (muL l) (muL l') a psiD) r r'))
    (h5 : Integrable (opLIntegrand k d l l' a b (-1)
      (sig2 (k l) (k l') (muL l) (muL l') a psiD) r r'))
    (h6 : Integrable (opLIntegrand k d l l' a b 1 (sig4 (k l) (muL l) (muL l') b psiD) r r'))
    (h7 : Integrable (opLIntegrand k d l l' a b (-1) (sig4 (k l) (muL l) (muL l') b psiD) r r'))
    (h8 : Integrable (opLIntegrand k d l l' a b 0 (sig5 (k l) (k l') (muL l) (muL l') psiD) r r'))
    (i j : Fin 3) :
    GReac k muL d l l' a b phiD psiD r r' i j =
      opL k d l l' a b 0 (sig1 (k l) (k l') (muL l) (muL l') a b phiD psiD) r r' * M1 i j
      + opL k d l l' a b 2 (sig3c (k l) (k l') (muL l) (muL l') a b phiD psiD) r r' * M2 i j
      + opL k d l l' a b (-2) (sig3c (k l) (k l') (muL l) (muL l') a b phiD psiD) r r' * M3 i j
      + opL k d l l' a b 1 (sig2 (k l) (k l') (muL l) (muL l') a psiD) r r' * M4 i j
      + opL k d l l' a b (-1) (sig2 (k l) (k l') (muL l) (muL l') a psiD) r r' * M5 i j
      + opL k d l l' a b 1 (sig4 (k l) (muL l) (muL l') b psiD) r r' * M4.transpose i j
      + opL k d l l' a b (-1) (sig4 (k l) (muL l) (muL l') b psiD) r r' * M5.transpose i j
      + opL k d l l' a b 0 (sig5 (k l) (k l') (muL l) (muL l') psiD) r r' * M6 i j := by
  have hae := hgood.mono (fun p hp => pointwise k muL d l l' a b phiD psiD r r' i j p hp.1 hp.2)
  unfold GReac opL
  rw [integral_congr_ae hae, integral_const_mul]
  have g1 := h1.mul_const (M1 i j)
  have g2 := h2.mul_const (M2 i j)
  have g3 := h3.mul_const (M3 i j)
  have g4 := h4.mul_const (M4 i j)
  have g5 := h5.mul_const (M5 i j)
  have g6 := h6.mul_const (M4.transpose i j)
  have g7 := h7.mul_const (M5.transpose i j)
  have g8 := h8.mul_const (M6 i j)
  rw [integral_add, integral_add, integral_add, integral_add, integral_add, integral_add,
    integral_add]
  rotate_left
  all_goals first
    | exact g1 | exact g2 | exact g3 | exact g4 | exact g5 | exact g6 | exact g7 | exact g8
    | exact g1.add g2 | exact (g1.add g2).add g3 | exact ((g1.add g2).add g3).add g4
    | exact (((g1.add g2).add g3).add g4).add g5
    | exact ((((g1.add g2).add g3).add g4).add g5).add g6
    | exact (((((g1.add g2).add g3).add g4).add g5).add g6).add g7
    | skip
  simp only [integral_mul_const]
  ring

lemma polar (krho alpha : ℝ) (hk : 0 < krho) :
    Complex.exp (alpha * Complex.I) ≠ 0 ∧
    ((krho * Real.cos alpha : ℝ) : ℂ) = krho * (Complex.exp (alpha * Complex.I)
      + (Complex.exp (alpha * Complex.I))⁻¹) / 2 ∧
    ((krho * Real.sin alpha : ℝ) : ℂ) = krho * (Complex.exp (alpha * Complex.I)
      - (Complex.exp (alpha * Complex.I))⁻¹) / (2 * Complex.I) ∧
    krhoOf (krho * Real.cos alpha) (krho * Real.sin alpha) = krho ∧
    Complex.exp (2 * alpha * Complex.I) = Complex.exp (alpha * Complex.I) ^ 2 ∧
    Complex.exp (-2 * alpha * Complex.I) = (Complex.exp (alpha * Complex.I))⁻¹ ^ 2 ∧
    Complex.exp (-alpha * Complex.I) = (Complex.exp (alpha * Complex.I))⁻¹ := by
  have hinv : (Complex.exp (alpha * Complex.I))⁻¹ = Complex.exp (-alpha * Complex.I) := by
    rw [← Complex.exp_neg]; ring_nf
  refine ⟨Complex.exp_ne_zero _, ?_, ?_, ?_, ?_, ?_, hinv.symm⟩
  · push_cast; rw [hinv, Complex.cos]; ring
  · push_cast; rw [hinv, Complex.sin]; field_simp; ring_nf; simp only [Complex.I_sq]; ring
  · unfold krhoOf
    rw [show (krho * Real.cos alpha) ^ 2 + (krho * Real.sin alpha) ^ 2 = krho ^ 2 by
      linear_combination krho ^ 2 * Real.cos_sq_add_sin_sq alpha]
    exact Real.sqrt_sq hk.le
  · rw [← Complex.exp_nat_mul]; ring_nf
  · rw [hinv, ← Complex.exp_nat_mul]; ring_nf

end Sol_FMM_goal

open Arxiv2507_18491 in
theorem solution (omega : ℝ) (epsL muL : ℕ → ℝ)
    (homega : 0 < omega) (heps : ∀ j, 0 < epsL j) (hmu : ∀ j, 0 < muL j) (L : ℕ)
    (d : ℕ → ℝ) (hd : IsInterfaces L d) (l l' : ℕ) (hl : l ≤ L) (hl' : l' ≤ L) (a b : Dir)
    (hab : CompDefined L l l' a b) (phiD psiD : ℝ → ℂ) :
    (∀ krho alpha : ℝ, 0 < krho →
      J1 + ((krho : ℂ) ^ 2)⁻¹ • J5 (krho * Real.cos alpha) (krho * Real.sin alpha) =
          M1 + Complex.exp (2 * alpha * Complex.I) • M2
            + Complex.exp (-2 * alpha * Complex.I) • M3 ∧
      J2 = M6 ∧
      (-Complex.I / (krho : ℂ)) • J3 (krho * Real.cos alpha) (krho * Real.sin alpha) =
          Complex.exp (alpha * Complex.I) • M4 + Complex.exp (-alpha * Complex.I) • M5 ∧
      (-Complex.I / (krho : ℂ)) • J4 (krho * Real.cos alpha) (krho * Real.sin alpha) =
          Complex.exp (alpha * Complex.I) • M4.transpose
            + Complex.exp (-alpha * Complex.I) • M5.transpose ∧
      (-((krho : ℂ) ^ 2)⁻¹) • J5 (krho * Real.cos alpha) (krho * Real.sin alpha) =
          M1 - Complex.exp (2 * alpha * Complex.I) • M2
            - Complex.exp (-2 * alpha * Complex.I) • M3) ∧
    (∀ krho alpha z z' : ℝ, 0 < krho → vkz (waveNum omega epsL muL l') krho ≠ 0 →
      InLayer L d l z → InLayer L d l' z' →
      GhatReac (waveNum omega epsL muL) muL d l l' a b phiD psiD
          (krho * Real.cos alpha) (krho * Real.sin alpha) z z' =
        (Complex.I / 2 * Zfun (waveNum omega epsL muL) d l l' a b krho z z') •
          (sig1 (waveNum omega epsL muL l) (waveNum omega epsL muL l') (muL l) (muL l')
              a b phiD psiD krho • M1
            + (sig3c (waveNum omega epsL muL l) (waveNum omega epsL muL l') (muL l) (muL l')
                a b phiD psiD krho * Complex.exp (2 * alpha * Complex.I)) • M2
            + (sig3c (waveNum omega epsL muL l) (waveNum omega epsL muL l') (muL l) (muL l')
                a b phiD psiD krho * Complex.exp (-2 * alpha * Complex.I)) • M3
            + (sig2 (waveNum omega epsL muL l) (waveNum omega epsL muL l') (muL l) (muL l')
                a psiD krho * Complex.exp (alpha * Complex.I)) • M4
            + (sig2 (waveNum omega epsL muL l) (waveNum omega epsL muL l') (muL l) (muL l')
                a psiD krho * Complex.exp (-alpha * Complex.I)) • M5
            + (sig4 (waveNum omega epsL muL l) (muL l) (muL l') b psiD krho
                * Complex.exp (alpha * Complex.I)) • M4.transpose
            + (sig4 (waveNum omega epsL muL l) (muL l) (muL l') b psiD krho
                * Complex.exp (-alpha * Complex.I)) • M5.transpose
            + sig5 (waveNum omega epsL muL l) (waveNum omega epsL muL l') (muL l) (muL l')
                psiD krho • M6)) ∧
    (∀ r r' : ℝ × ℝ × ℝ, InLayer L d l r.2.2 → InLayer L d l' r'.2.2 →
      Integrable (opLIntegrand (waveNum omega epsL muL) d l l' a b 0
        (sig1 (waveNum omega epsL muL l) (waveNum omega epsL muL l') (muL l) (muL l')
          a b phiD psiD) r r') →
      Integrable (opLIntegrand (waveNum omega epsL muL) d l l' a b 2
        (sig3c (waveNum omega epsL muL l) (waveNum omega epsL muL l') (muL l) (muL l')
          a b phiD psiD) r r') →
      Integrable (opLIntegrand (waveNum omega epsL muL) d l l' a b (-2)
        (sig3c (waveNum omega epsL muL l) (waveNum omega epsL muL l') (muL l) (muL l')
          a b phiD psiD) r r') →
      Integrable (opLIntegrand (waveNum omega epsL muL) d l l' a b 1
        (sig2 (waveNum omega epsL muL l) (waveNum omega epsL muL l') (muL l) (muL l')
          a psiD) r r') →
      Integrable (opLIntegrand (waveNum omega epsL muL) d l l' a b (-1)
        (sig2 (waveNum omega epsL muL l) (waveNum omega epsL muL l') (muL l) (muL l')
          a psiD) r r') →
      Integrable (opLIntegrand (waveNum omega epsL muL) d l l' a b 1
        (sig4 (waveNum omega epsL muL l) (muL l) (muL l') b psiD) r r') →
      Integrable (opLIntegrand (waveNum omega epsL muL) d l l' a b (-1)
        (sig4 (waveNum omega epsL muL l) (muL l) (muL l') b psiD) r r') →
      Integrable (opLIntegrand (waveNum omega epsL muL) d l l' a b 0
        (sig5 (waveNum omega epsL muL l) (waveNum omega epsL muL l') (muL l) (muL l')
          psiD) r r') →
      ∀ i j : Fin 3,
        GReac (waveNum omega epsL muL) muL d l l' a b phiD psiD r r' i j =
          opL (waveNum omega epsL muL) d l l' a b 0
              (sig1 (waveNum omega epsL muL l) (waveNum omega epsL muL l') (muL l) (muL l')
                a b phiD psiD) r r' * M1 i j
            + opL (waveNum omega epsL muL) d l l' a b 2
              (sig3c (waveNum omega epsL muL l) (waveNum omega epsL muL l') (muL l) (muL l')
                a b phiD psiD) r r' * M2 i j
            + opL (waveNum omega epsL muL) d l l' a b (-2)
              (sig3c (waveNum omega epsL muL l) (waveNum omega epsL muL l') (muL l) (muL l')
                a b phiD psiD) r r' * M3 i j
            + opL (waveNum omega epsL muL) d l l' a b 1
              (sig2 (waveNum omega epsL muL l) (waveNum omega epsL muL l') (muL l) (muL l')
                a psiD) r r' * M4 i j
            + opL (waveNum omega epsL muL) d l l' a b (-1)
              (sig2 (waveNum omega epsL muL l) (waveNum omega epsL muL l') (muL l) (muL l')
                a psiD) r r' * M5 i j
            + opL (waveNum omega epsL muL) d l l' a b 1
              (sig4 (waveNum omega epsL muL l) (muL l) (muL l') b psiD) r r' * M4.transpose i j
            + opL (waveNum omega epsL muL) d l l' a b (-1)
              (sig4 (waveNum omega epsL muL l) (muL l) (muL l') b psiD) r r' * M5.transpose i j
            + opL (waveNum omega epsL muL) d l l' a b 0
              (sig5 (waveNum omega epsL muL l) (waveNum omega epsL muL l') (muL l) (muL l')
                psiD) r r' * M6 i j) := by
  refine ⟨fun krho alpha hk => ?_, fun krho alpha z z' hk hkz _ _ => ?_,
    fun r r' _ _ h1 h2 h3 h4 h5 h6 h7 h8 i j =>
      Sol_FMM_goal.part3 _ _ _ _ _ _ _ _ _ _ _ (Sol_FMM_goal.good_ae _) h1 h2 h3 h4 h5 h6 h7 h8 i j⟩
  · obtain ⟨he, hx, hy, -, h2, hm2, hm1⟩ := Sol_FMM_goal.polar krho alpha hk
    rw [h2, hm2, hm1]
    exact Sol_FMM_goal.part1 krho _ _ _ hk he hx hy
  · obtain ⟨he, hx, hy, hkr, h2, hm2, hm1⟩ := Sol_FMM_goal.polar krho alpha hk
    rw [h2, hm2, hm1]
    exact Sol_FMM_goal.part2 _ _ _ _ _ _ _ _ _ krho _ _ z z' _ hk he hx hy hkr hkz
