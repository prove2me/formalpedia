-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.zeroBarrierProfileGenerator
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:42:28.841734+00:00
-- url     : https://prove2.me/submissions/f30d26f5-def1-4f07-bc6c-b23eef90d876

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_72.hex_4c.Thm_Noba2018_Periodic_Bridges_periodic_profile_below_barrier_and_zero_barrier
import Theorems.hex_40.hex_89.Thm_Noba2018_Periodic_Bridges_discountedGeneratorLinearCombination
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (q r : ℝ)
    (W V : ℝ → ℝ) (hVneg : ∀ t < 0, V t = 0)
    (hConv : ∀ t, V t-W t = r*convolution W V 0 t)
    (x : ℝ) (hx : 0 < x)
    (hI : L.GeneratorIntegrable V x ∧ L.GeneratorIntegrable (Wbar V) x ∧
      L.GeneratorIntegrable (Wdouble V) x)
    (hC : ContDiffAt ℝ 2 V x ∧ ContDiffAt ℝ 2 (Wbar V) x ∧ ContDiffAt ℝ 2 (Wdouble V) x)
    (hG : discountedGenerator L q V x = r*V x ∧
      discountedGenerator L q (Wbar V) x = 1+r*Wbar V x ∧
      discountedGenerator L q (Wdouble V) x = x+r*Wdouble V x) :
    discountedGenerator L q (profile L q r W V 0) x =
      -r*(x + profile L q r W V 0 0-profile L q r W V 0 x) := by
  let c := r/(phi L (q+r)*(phi L (q+r)-r*W 0))
  let A (t : ℝ) := (1:ℝ)*V t+(-(r*W 0))*Wbar V t
  let F (t : ℝ) := c*A t+(-r)*Wdouble V t
  have he : profile L q r W V 0 = F := by
    funext t
    rw [(Noba2018.Periodic.Bridges.periodic_profile_below_barrier_and_zero_barrier
      L q r W V hVneg hConv 0 t).2 rfl]
    dsimp [F,A,c]
    ring
  have h0 : profile L q r W V 0 0 = c*W 0 := by
    rw [(Noba2018.Periodic.Bridges.periodic_profile_below_barrier_and_zero_barrier
      L q r W V hVneg hConv 0 0).1 le_rfl]
    have hZ : Ztilt L q r W 0 = 1 := by
      simp [Ztilt,AvramDividend.Penalty2015.exponentialScale]
    simp only [c,g,hZ,mul_one,div_eq_mul_inv]
    ring
  obtain ⟨iV,iB,iD⟩ := hI
  obtain ⟨cV,cB,cD⟩ := hC
  have dV := cV.differentiableAt (by norm_num)
  have dB := cB.differentiableAt (by norm_num)
  have dD := cD.differentiableAt (by norm_num)
  have hCA : ContDiffAt ℝ 2 A x :=
    (contDiffAt_const.mul cV).add (contDiffAt_const.mul cB)
  have hA := Noba2018.Periodic.Bridges.discountedGeneratorLinearCombination L q x 1 (-(r*W 0))
    V (Wbar V) iV iB dV dB (Or.inr ⟨cV,cB⟩)
  have hF := Noba2018.Periodic.Bridges.discountedGeneratorLinearCombination L q x c (-r)
    A (Wdouble V) hA.1 iD (hCA.differentiableAt (by norm_num)) dD (Or.inr ⟨hCA,cD⟩)
  have hAe := hA.2
  change discountedGenerator L q A x =
    1*discountedGenerator L q V x+(-(r*W 0))*discountedGenerator L q (Wbar V) x at hAe
  have hFe := hF.2
  change discountedGenerator L q F x =
    c*discountedGenerator L q A x+(-r)*discountedGenerator L q (Wdouble V) x at hFe
  rw [h0,he,hFe,hAe,hG.1,hG.2.1,hG.2.2]
  dsimp [F,A]
  ring
