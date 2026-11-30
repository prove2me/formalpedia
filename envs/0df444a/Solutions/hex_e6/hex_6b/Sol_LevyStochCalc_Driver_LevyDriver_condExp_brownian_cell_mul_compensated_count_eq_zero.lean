-- Prove2me | solution 1 for LevyStochCalc.Driver.LevyDriver.condExp_brownian_cell_mul_compensated_count_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T13:37:13.71824+00:00
-- url     : https://prove2.me/submissions/9b923c28-80b9-4c6b-86dc-23007f846fee

import Definitions.hex_db.hex_26.Def_LevyStochCalc_Driver_CellConditionalIsometry_F001
import Theorems.hex_91.hex_97.Thm_LevyStochCalc_Brownian_Ito_mul_stochasticIntegralBrownian_indIoc
import Theorems.hex_74.hex_ce.Thm_LevyStochCalc_Brownian_Ito_progressivelyMeasurable_mul_indIoc
import Theorems.hex_92.hex_ae.Thm_LevyStochCalc_Brownian_Ito_stochasticIntegralBrownian_indicator_Ioc
import Theorems.hex_19.hex_6d.Thm_LevyStochCalc_Driver_LevyDriver_integral_stochasticIntegral_mul_compensated_eq_zero
import Theorems.hex_fd.hex_ed.Thm_LevyStochCalc_Driver_LevyDriver_lintegral_sq_cellMarkIndicator_lt_top
import Theorems.hex_87.hex_48.Thm_LevyStochCalc_Driver_LevyDriver_stochasticIntegral_cellMarkIndicator_ae_eq
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal
namespace LevyStochCalc.Driver
universe u v w
variable {Ω : Type u} [MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν] {d : ℕ}
namespace LevyDriver
open LevyStochCalc.Brownian.Ito (indIoc)
variable {D : LevyDriver.{u, v, w} P d ν} {ℱ : Filtration ℝ ‹MeasurableSpace Ω›}
section CompensatedCell
variable {φ : Ω → ℝ → E → ℝ} {A : Set E}
theorem _root_.solution (𝒲 : CrossWitness D ℱ) {i : Fin d}
    (hcoord : ∀ k : Fin d, Brownian.IsBrownianFiltration (D.W.W k) ℱ)
    (hℱN : Poisson.IsPoissonFiltration D.N ℱ)
    {H : Ω → ℝ → ℝ} (hHm : Measurable (Function.uncurry H))
    (hHp : Probability.ProgressivelyMeasurable ℱ H)
    (hHs : ∀ T : ℝ, 0 < T →
      ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T, (‖H ω s‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P < ⊤)
    (hA : MeasurableSet A) (hAν : ν A ≠ ⊤) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    P[fun ω =>
        (Brownian.Ito.stochasticIntegralBrownian (D.W.W i) ℱ (hcoord i) H hHm hHp hHs b ω
          - Brownian.Ito.stochasticIntegralBrownian (D.W.W i) ℱ (hcoord i) H hHm hHp hHs a ω)
        * D.N.compensated (Set.Ioc a b ×ˢ A) ω | ℱ a] =ᵐ[P] 0 := by
  have hb : (0 : ℝ) < b := ha.trans_lt hab
  have hψm := measurable_cellMarkIndicator (Ω := Ω) hA a b
  have hψp := markedProgressivelyMeasurable_cellMarkIndicator (ℱ := ℱ) (b := b) ha hA hAν
  have hψq := lintegral_sq_cellMarkIndicator_lt_top (P := P) (ν := ν) hA hAν a b
  have hcount := stochasticIntegral_cellMarkIndicator_ae_eq (D := D) hℱN hA hAν ha hab
    hψm hψp hψq
  have hIm : Measurable (Function.uncurry (indIoc Ω a b)) :=
    Brownian.Ito.measurable_uncurry_indIoc a b
  have hHm' : Measurable (Function.uncurry fun ω s => indIoc Ω a b ω s * H ω s) :=
    Brownian.Ito.measurable_uncurry_indicator_Ioc_mul H hHm a b
  have hHp' : Probability.ProgressivelyMeasurable ℱ fun ω s => indIoc Ω a b ω s * H ω s :=
    Brownian.Ito.progressivelyMeasurable_indicator_Ioc_mul ℱ H hHp a b
  have hHq' : ∀ T : ℝ, 0 < T → ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T,
      (‖indIoc Ω a b ω s * H ω s‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P < ⊤ :=
    Brownian.Ito.lintegral_sq_indicator_Ioc_mul_lt_top (P := P) H hHs a b
  have hlocH : Brownian.Ito.stochasticIntegralBrownian (D.W.W i) ℱ (hcoord i)
        (fun ω s => indIoc Ω a b ω s * H ω s) hHm' hHp' hHq' b
      =ᵐ[P] fun ω =>
        Brownian.Ito.stochasticIntegralBrownian (D.W.W i) ℱ (hcoord i) H hHm hHp hHs b ω
          - Brownian.Ito.stochasticIntegralBrownian (D.W.W i) ℱ (hcoord i) H hHm hHp hHs a ω := by
    have h := Brownian.Ito.stochasticIntegralBrownian_indicator_Ioc (D.W.W i) ℱ (hcoord i)
      H hHm hHp hHs ha hab hHm' hHp' hHq' hb
    rw [min_self, min_eq_left hab.le] at h
    exact h
  have hmemH : MemLp (fun ω =>
      Brownian.Ito.stochasticIntegralBrownian (D.W.W i) ℱ (hcoord i) H hHm hHp hHs b ω
        - Brownian.Ito.stochasticIntegralBrownian (D.W.W i) ℱ (hcoord i) H hHm hHp hHs a ω)
      2 P :=
    (Brownian.Ito.stochasticIntegralBrownian_memLp (D.W.W i) ℱ (hcoord i) H hHm hHp hHs b).sub
      (Brownian.Ito.stochasticIntegralBrownian_memLp (D.W.W i) ℱ (hcoord i) H hHm hHp hHs a)
  have hmemN : MemLp (fun ω => D.N.compensated (Set.Ioc a b ×ˢ A) ω) 2 P :=
    (Poisson.Compensated.stochasticIntegral_memLp D.N ℱ hℱN (cellMarkIndicator Ω a b A)
      hψm hψp hψq b).ae_eq hcount
  have hgint : Integrable (fun ω =>
      (Brownian.Ito.stochasticIntegralBrownian (D.W.W i) ℱ (hcoord i) H hHm hHp hHs b ω
        - Brownian.Ito.stochasticIntegralBrownian (D.W.W i) ℱ (hcoord i) H hHm hHp hHs a ω)
      * D.N.compensated (Set.Ioc a b ×ˢ A) ω) P := hmemH.integrable_mul hmemN
  refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le a) hgint
    (fun S _ _ => (integrable_zero Ω ℝ P).integrableOn) (fun S hS _ => ?_)
    (aestronglyMeasurable_const (b := (0 : ℝ)))).symm
  simp only [Pi.zero_apply, MeasureTheory.integral_zero]
  set V : Ω → ℝ := S.indicator fun _ => (1 : ℝ) with hVdef
  have hV1 : ∀ ω, |V ω| ≤ 1 := by
    intro ω
    by_cases hω : ω ∈ S <;>
      simp [hVdef, Set.indicator_of_mem, Set.indicator_of_notMem, hω]
  have hVb : ∃ M : ℝ, ∀ ω, |V ω| ≤ M := ⟨1, hV1⟩
  have hVm : Measurable V :=
    (measurable_const : Measurable fun _ : Ω => (1 : ℝ)).indicator (ℱ.le a S hS)
  have hVa : StronglyMeasurable[ℱ a] V := stronglyMeasurable_const.indicator hS
  have hvm : Measurable (Function.uncurry fun ω s => V ω * indIoc Ω a b ω s * H ω s) :=
    ((hVm.comp measurable_fst).mul hIm).mul hHm
  have hvp : Probability.ProgressivelyMeasurable ℱ
      fun ω s => V ω * indIoc Ω a b ω s * H ω s :=
    (Brownian.Ito.progressivelyMeasurable_mul_indIoc ℱ ha hab hVb hVm hVa).mul hHp
  have hvq : ∀ T : ℝ, 0 < T → ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T,
      (‖V ω * indIoc Ω a b ω s * H ω s‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P < ⊤ := by
    intro T hT
    refine lt_of_le_of_lt (lintegral_mono fun ω => lintegral_mono fun s => ?_) (hHs T hT)
    exact Brownian.Ito.nnnorm_sq_mul_indIoc_mul_le (H := H) (V := fun ω _ => V ω)
      (fun ω _ => hV1 ω) a b ω s
  have hpull := Brownian.Ito.mul_stochasticIntegralBrownian_indIoc (D.W.W i) ℱ (hcoord i)
    ha hab hVb hVm hVa H hHm hHp hHs hHm' hHp' hHq' hvm hvp hvq hb
  have hzero : ∫ ω, Brownian.Ito.stochasticIntegralBrownian (D.W.W i) ℱ (hcoord i)
        (fun ω s => V ω * indIoc Ω a b ω s * H ω s) hvm hvp hvq b ω
      * Poisson.Compensated.stochasticIntegral D.N ℱ hℱN (cellMarkIndicator Ω a b A)
        hψm hψp hψq b ω ∂P = 0 :=
    integral_stochasticIntegral_mul_compensated_eq_zero 𝒲 hcoord hℱN hvm hvp hvq
      hψm hψp hψq hb.le
  refine (Eq.trans ?_ hzero).symm
  rw [← MeasureTheory.integral_indicator (ℱ.le a S hS)]
  refine integral_congr_ae ?_
  filter_upwards [hlocH, hcount, hpull] with ω e1 e2 e3
  rw [← e3, e1, e2]
  by_cases hω : ω ∈ S <;>
    simp [hVdef, Set.indicator_of_mem, Set.indicator_of_notMem, hω]
end CompensatedCell
end LevyDriver
end LevyStochCalc.Driver
