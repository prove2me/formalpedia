-- Prove2me | solution 1 for Arxiv1506_04764.eq7_field_in_satellite_frame
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-02T18:23:10.883437+00:00
-- url     : https://prove2.me/submissions/c4f058db-c408-4414-bae0-3b418c64ea31

import Mathlib
import Definitions.hex_87.hex_bc.Def_Arxiv1506_04764_Basic

open MeasureTheory Complex Arxiv1506_04764

private lemma bac_cab (a b c : V3) :
    crossProduct a (crossProduct b c) = dotProduct a c • b - dotProduct a b • c := by
  funext i
  fin_cases i <;> simp [crossProduct, dotProduct, Fin.sum_univ_three] <;> ring

private lemma eq7_pointwise (eps0 mu0 c : ℝ) (beta : V3)
    (rho : V3 → ℝ → ℝ) (j : V3 → ℝ → V3)
    (hc : 0 < c) (heps0 : 0 < eps0) (hmu0 : 0 < mu0) (hvac : eps0 * mu0 * c ^ 2 = 1)
    (hbeta : dotProduct beta beta < 1)
    (r r'' : V3) (t : ℝ) :
    let gamma := lorentzGamma beta
    let cE : ℝ := 1 / (4 * Real.pi * eps0)
    let cB : ℝ := -(mu0 / (4 * Real.pi))
    let fE := farEIntegrand c rho j r t r''
    let fB := farBIntegrand c j r t r''
    (gamma • (cE • fE) - (gamma ^ 2 / (gamma + 1) * dotProduct beta (cE • fE)) • beta) +
      gamma • (c • crossProduct beta (cB • fB)) =
    (-(gamma * mu0 / (4 * Real.pi))) • ((1 / len (r - r'')) • eq7Bracket c beta rho j r t r'') := by
  intro gamma cE cB fE fB
  have hc_ne : c ≠ 0 := hc.ne'
  have hmu_ne : mu0 ≠ 0 := hmu0.ne'
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have heps_eq : eps0 = (mu0 * c ^ 2)⁻¹ := by
    field_simp [hmu_ne, hc_ne]
    linarith
  have hgamma_pos : 0 < gamma := by
    dsimp only [gamma, lorentzGamma]
    exact div_pos zero_lt_one (Real.sqrt_pos.mpr (by linarith))
  have hgamma1 : gamma + 1 ≠ 0 := by linarith
  dsimp only [fE, fB, cE, cB, farEIntegrand, farBIntegrand, eq7Bracket]
  rw [heps_eq]
  change (gamma • ((1 / (4 * Real.pi * (mu0 * c ^ 2)⁻¹)) •
      (((1 / (c * len (r - r''))) * rhoDot rho r'' (retTime c r r'' t)) • unitVec (r - r'') -
        (1 / (c ^ 2 * len (r - r''))) • jDot j r'' (retTime c r r'' t))) -
    (gamma ^ 2 / (gamma + 1) * dotProduct beta ((1 / (4 * Real.pi * (mu0 * c ^ 2)⁻¹)) •
      (((1 / (c * len (r - r''))) * rhoDot rho r'' (retTime c r r'' t)) • unitVec (r - r'') -
        (1 / (c ^ 2 * len (r - r''))) • jDot j r'' (retTime c r r'' t)))) • beta) +
    gamma • (c • crossProduct beta ((-(mu0 / (4 * Real.pi))) •
      ((1 / len (r - r'')) • crossProduct (unitVec (r - r'')) ((1 / c) • jDot j r'' (retTime c r r'' t))))) =
    (-(gamma * mu0 / (4 * Real.pi))) • ((1 / len (r - r'')) •
      ((jDot j r'' (retTime c r r'' t) - (c * rhoDot rho r'' (retTime c r r'' t)) • unitVec (r - r'')) +
        dotProduct beta (jDot j r'' (retTime c r r'' t)) • unitVec (r - r'') -
        dotProduct beta (unitVec (r - r'')) • jDot j r'' (retTime c r r'' t) -
        (gamma / (gamma + 1) * dotProduct beta
          (jDot j r'' (retTime c r r'' t) - (c * rhoDot rho r'' (retTime c r r'' t)) • unitVec (r - r''))) • beta))
  have hcross : crossProduct beta ((-(mu0 / (4 * Real.pi))) •
      ((1 / len (r - r'')) • crossProduct (unitVec (r - r'')) ((1 / c) • jDot j r'' (retTime c r r'' t)))) =
      (-(mu0 / (4 * Real.pi)) * (1 / len (r - r'')) * (1 / c)) •
        (dotProduct beta (jDot j r'' (retTime c r r'' t)) • unitVec (r - r'') -
          dotProduct beta (unitVec (r - r'')) • jDot j r'' (retTime c r r'' t)) := by
    rw [LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul,
      bac_cab, smul_smul, smul_smul]
  rw [hcross]
  by_cases hR : len (r - r'') = 0
  · funext i
    simp [hR, dotProduct, Fin.sum_univ_three]
  · funext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      dotProduct, Fin.sum_univ_three]
    field_simp [hc_ne, hmu_ne, hpi_ne, hR, hgamma1]
    ring

private lemma eq7_main (eps0 mu0 c : ℝ) (beta : V3)
    (rho : V3 → ℝ → ℝ) (j : V3 → ℝ → V3)
    (hc : 0 < c) (heps0 : 0 < eps0) (hmu0 : 0 < mu0) (hvac : eps0 * mu0 * c ^ 2 = 1)
    (hbeta : dotProduct beta beta < 1)
    (r : V3) (t : ℝ)
    (hintE : Integrable (farEIntegrand c rho j r t))
    (hintB : Integrable (farBIntegrand c j r t)) :
    lorentzE c beta (farE eps0 c rho j r t) (farB mu0 c j r t) =
      eq7Field mu0 c beta rho j r t := by
  let gamma := lorentzGamma beta
  let cE : ℝ := 1 / (4 * Real.pi * eps0)
  let cB : ℝ := -(mu0 / (4 * Real.pi))
  let LE : V3 →ₗ[ℝ] V3 :=
    { toFun := fun x =>
        gamma • (cE • x) - (gamma ^ 2 / (gamma + 1) * dotProduct beta (cE • x)) • beta
      map_add' := fun x y => by
        funext i
        simp [dotProduct, Fin.sum_univ_three]
        ring
      map_smul' := fun a x => by
        funext i
        simp [dotProduct, Fin.sum_univ_three]
        ring }
  let LB : V3 →ₗ[ℝ] V3 :=
    { toFun := fun y => gamma • (c • crossProduct beta (cB • y))
      map_add' := fun x y => by
        funext i
        fin_cases i <;> simp [crossProduct] <;> ring
      map_smul' := fun a x => by
        funext i
        fin_cases i <;> simp [crossProduct] <;> ring }
  let CLE : V3 →L[ℝ] V3 := LE.toContinuousLinearMap
  let CLB : V3 →L[ℝ] V3 := LB.toContinuousLinearMap
  have hlhs : lorentzE c beta (farE eps0 c rho j r t) (farB mu0 c j r t) =
      CLE (∫ r'', farEIntegrand c rho j r t r'') + CLB (∫ r'', farBIntegrand c j r t r'') := by
    dsimp only [lorentzE, farE, farB, CLE, CLB, LE, LB, LinearMap.coe_toContinuousLinearMap',
      LinearMap.coe_mk, AddHom.coe_mk, gamma, cE, cB]
    rw [smul_add, sub_add_eq_add_sub]
  rw [hlhs]
  rw [← CLE.integral_comp_comm hintE, ← CLB.integral_comp_comm hintB]
  rw [← integral_add (CLE.integrable_comp hintE) (CLB.integrable_comp hintB)]
  dsimp only [eq7Field]
  rw [← integral_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun r'' => ?_)
  exact eq7_pointwise eps0 mu0 c beta rho j hc heps0 hmu0 hvac hbeta r r'' t

theorem solution (eps0 mu0 c : ℝ) (beta : V3)
    (rho : V3 → ℝ → ℝ) (j : V3 → ℝ → V3)
    (hc : 0 < c) (heps0 : 0 < eps0) (hmu0 : 0 < mu0) (hvac : eps0 * mu0 * c ^ 2 = 1)
    (hbeta : dotProduct beta beta < 1)
    (hrho : ∀ r'', Differentiable ℝ (rho r'')) (hj : ∀ r'', Differentiable ℝ (j r''))
    (hintE : ∀ r t, Integrable (farEIntegrand c rho j r t))
    (hintB : ∀ r t, Integrable (farBIntegrand c j r t)) :
    (∀ (r : V3) (t : ℝ),
      lorentzE c beta (farE eps0 c rho j r t) (farB mu0 c j r t) = eq7Field mu0 c beta rho j r t) ∧
    (∀ (r' : V3) (t' : ℝ),
      lorentzE c beta (farE eps0 c rho j (earthPos c beta r' t') (earthTime c beta r' t'))
          (farB mu0 c j (earthPos c beta r' t') (earthTime c beta r' t')) =
        eq7Field mu0 c beta rho j (earthPos c beta r' t') (earthTime c beta r' t')) := by
  have hmain : ∀ (r : V3) (t : ℝ),
      lorentzE c beta (farE eps0 c rho j r t) (farB mu0 c j r t) = eq7Field mu0 c beta rho j r t :=
    fun r t => eq7_main eps0 mu0 c beta rho j hc heps0 hmu0 hvac hbeta r t (hintE r t) (hintB r t)
  exact ⟨hmain, fun r' t' => hmain _ _⟩
