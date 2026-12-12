-- Prove2me | solution 1 for SqueezeSense.lemma_4
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-11T23:42:26.134141+00:00
-- url     : https://prove2.me/submissions/f821e8d3-14d6-4159-a4f1-3a2088cc7f44

import Mathlib
import Definitions.hex_f5.hex_b8.Def_SqueezeSense_Basic
import Definitions.hex_13.hex_d4.Def_SqueezeSense_Signal
import Definitions.hex_b0.hex_c0.Def_SqueezeSense_GaussProtocol

open MeasureTheory ProbabilityTheory Filter Topology

namespace SqueezeSense

theorem density_conv_lintegral {n : ℕ} (p q g : (Fin n → ℝ) → ENNReal)
    (hp : Measurable p) (hq : Measurable q) (hg : Measurable g) :
    (∫⁻ x, ∫⁻ y, p x * q y * g (x + y)) =
      ∫⁻ a, (∫⁻ r', p (a - r') * q r') * g a := by
  have hswap1 : AEMeasurable (Function.uncurry fun x y : (Fin n → ℝ) =>
      p x * q y * g (x + y)) (volume.prod (volume : Measure (Fin n → ℝ))) := by
    measurability
  have hswap2 : AEMeasurable (Function.uncurry fun y a : (Fin n → ℝ) =>
      p (a - y) * q y * g a) (volume.prod (volume : Measure (Fin n → ℝ))) := by
    measurability
  calc (∫⁻ x, ∫⁻ y, p x * q y * g (x + y))
      = ∫⁻ y, ∫⁻ x, p x * q y * g (x + y) := lintegral_lintegral_swap hswap1
    _ = ∫⁻ y, ∫⁻ a, p (a - y) * q y * g a := by
        refine lintegral_congr fun y => ?_
        have h := lintegral_add_right_eq_self (μ := (volume : Measure (Fin n → ℝ)))
          (fun a => p (a - y) * q y * g a) y
        simpa using h
    _ = ∫⁻ a, ∫⁻ y, p (a - y) * q y * g a := lintegral_lintegral_swap hswap2
    _ = ∫⁻ a, (∫⁻ r', p (a - r') * q r') * g a := by
        refine lintegral_congr fun a => ?_
        rw [lintegral_mul_const]
        exact (hp.comp (by fun_prop)).mul (by fun_prop)

theorem lemma_4 {n : ℕ} {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : Ω → (Fin n → ℝ)) (hX : Measurable X) (hY : Measurable Y) (hXY : IndepFun X Y P)
    (p q : (Fin n → ℝ) → ENNReal) (hp : Measurable p) (hq : Measurable q)
    (hXp : P.map X = volume.withDensity p) (hYq : P.map Y = volume.withDensity q) :
    P.map (fun ω => X ω + Y ω) = volume.withDensity (fun r => ∫⁻ r', p (r - r') * q r') := by
  have hjoint : P.map (fun ω => (X ω, Y ω)) = (P.map X).prod (P.map Y) :=
    hXY.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable
  have hstep : P.map (fun ω => X ω + Y ω)
      = (P.map (fun ω => (X ω, Y ω))).map (fun z : (Fin n → ℝ) × (Fin n → ℝ) => z.1 + z.2) := by
    rw [Measure.map_map (f := fun ω => (X ω, Y ω))
      (g := fun z : (Fin n → ℝ) × (Fin n → ℝ) => z.1 + z.2) (by fun_prop) (hX.prodMk hY)]
    rfl
  rw [hstep, hjoint, hXp, hYq]
  have hf_meas : Measurable (fun a : Fin n → ℝ => ∫⁻ r', p (a - r') * q r') := by
    have hm : Measurable (fun z : (Fin n → ℝ) × (Fin n → ℝ) => p (z.1 - z.2) * q z.2) :=
      (hp.comp (by fun_prop)).mul (hq.comp measurable_snd)
    exact hm.lintegral_prod_right
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  have hm1 : ∀ μ : Measure ((Fin n → ℝ) × (Fin n → ℝ)),
      ∫⁻ a, g a ∂(Measure.map (fun z : (Fin n → ℝ) × (Fin n → ℝ) => z.1 + z.2) μ)
        = ∫⁻ z, g (z.1 + z.2) ∂μ := fun μ =>
    lintegral_map (hg.comp (by fun_prop)) (by fun_prop)
  have hm2 : ∀ {α : Type} [MeasurableSpace α] (μ : Measure α) (d h : α → ENNReal),
      Measurable d → Measurable h → ∫⁻ a, h a ∂(μ.withDensity d) = ∫⁻ a, d a * h a ∂μ := by
    intro α _ μ d h hd hh
    rw [lintegral_withDensity_eq_lintegral_mul μ hd hh]
    rfl
  rw [hm2 volume (fun r => ∫⁻ r', p (r - r') * q r') g hf_meas hg]
  rw [hm1 ((volume.withDensity p).prod (volume.withDensity q))]
  rw [prod_withDensity hp hq]
  rw [hm2 (volume.prod volume) (fun z : (Fin n → ℝ) × (Fin n → ℝ) => p z.1 * q z.2)
    (fun z : (Fin n → ℝ) × (Fin n → ℝ) => g (z.1 + z.2))
    ((hp.comp measurable_fst).mul (hq.comp measurable_snd)) (hg.comp (by fun_prop))]
  rw [lintegral_prod _ (by measurability)]
  rw [density_conv_lintegral p q g hp hq hg]

end SqueezeSense

open SqueezeSense in
/-- Lemma 4: if `X ∼ p` and `Y ∼ q` are independent random vectors in `ℝⁿ` with densities `p`, `q`,
then `X + Y` has density `r ↦ ∫⁻ r', p (r - r') * q r'`. -/
theorem solution {n : ℕ} {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : Ω → (Fin n → ℝ)) (hX : Measurable X) (hY : Measurable Y) (hXY : IndepFun X Y P)
    (p q : (Fin n → ℝ) → ENNReal) (hp : Measurable p) (hq : Measurable q)
    (hXp : P.map X = volume.withDensity p) (hYq : P.map Y = volume.withDensity q) :
    P.map (fun ω => X ω + Y ω) = volume.withDensity (fun r => ∫⁻ r', p (r - r') * q r') :=
  SqueezeSense.lemma_4 P X Y hX hY hXY p q hp hq hXp hYq
