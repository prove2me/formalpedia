-- Prove2me | solution 1 for RefractedLevy2010.Bridges.compensatedIntegralVariance
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T15:19:20.113319+00:00
-- url     : https://prove2.me/submissions/7e26dca6-f46f-45b6-af78-518f7b20f167

import Mathlib
import Definitions.hex_5b.hex_2a.Def_LeanLevy_RandomMeasure_PoissonCompensated

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal RealInnerProductSpace
noncomputable section

theorem solution {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E] [Nonempty E]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : Measure E} [SigmaFinite m]
    {K : ℕ → Ω → ℕ} {J : ℕ → ℕ → Ω → E}
    (hd : IsPoissonPointFamily K J m P)
    (f g : E → ℝ) (hf : MemLp f 2 m) (hg : MemLp g 2 m)
    (X Y : Ω → ℝ)
    (hX : X =ᵐ[P] (compensatedPoissonIntegral hd (hf.toLp f) : Ω → ℝ))
    (hY : Y =ᵐ[P] (compensatedPoissonIntegral hd (hg.toLp g) : Ω → ℝ)) :
    Integrable (fun ω => (X ω-Y ω)^2) P ∧
      (∫ ω,(X ω-Y ω)^2 ∂P) = ((eLpNorm (fun z => f z-g z) 2 m)^2).toReal := by
  let M := compensatedPoissonIntegral hd (hf.toLp f-hg.toLp g)
  have hM : (fun ω => X ω-Y ω) =ᵐ[P] (M : Ω → ℝ) := by
    have h := (Lp.coeFn_sub (compensatedPoissonIntegral hd (hf.toLp f))
      (compensatedPoissonIntegral hd (hg.toLp g))).symm
    rw [← compensatedPoissonIntegral_sub] at h
    filter_upwards [h,hX,hY] with ω h hx hy
    simpa [Pi.sub_apply,hx,hy,M] using h
  have hsq : (fun ω => (X ω-Y ω)^2) =ᵐ[P] fun ω => M ω ^ 2 :=
    hM.mono fun ω h => congrArg (fun x : ℝ => x^2) h
  refine ⟨(Lp.memLp M).integrable_sq.congr hsq.symm,?_⟩
  rw [integral_congr_ae hsq]
  have hNorm : (∫ ω,M ω^2 ∂P) = ‖M‖^2 := by
    have h := real_inner_self_eq_norm_sq M
    rw [MeasureTheory.L2.inner_def] at h
    simpa [real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs] using h
  rw [hNorm,show ‖M‖=‖hf.toLp f-hg.toLp g‖ from norm_compensatedPoissonIntegral hd _,
    Lp.norm_def,← ENNReal.toReal_pow]
  congr 2
  apply eLpNorm_congr_ae
  filter_upwards [Lp.coeFn_sub (hf.toLp f) (hg.toLp g),hf.coeFn_toLp,hg.coeFn_toLp] with z h hz hz'
  simpa only [Pi.sub_apply,hz,hz'] using h
