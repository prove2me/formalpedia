-- Prove2me | solution 1 for Kyprianou.Ch05.positivePoissonPathIncrementStripV1WeightedV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:38:19.093591+00:00
-- url     : https://prove2.me/submissions/d86d0c20-0f04-410e-bf73-c30ded8318a8

import Mathlib
import Theorems.hex_a3.hex_12.Thm_Kyprianou_Ch05_positivePoissonAllTimeMassFiniteV1WeightedV1
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_81.hex_35.Def_LeanLevy_RandomMeasure_PoissonFiltration
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Definitions.hex_20.hex_6e.Def_Kyprianou_Ch04_PoissonCompensationSetting
import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
open MeasureTheory ProbabilityTheory Filter Set Complex Topology Kyprianou.Ch05
open scoped NNReal ENNReal Topology Classical
set_option autoImplicit false
theorem solution
    {E : Type} [MeasurableSpace E] [Nonempty E]
    (q : E → ℝ) (hq : Measurable q)
    {Lambda : Type} [MeasurableSpace Lambda]
    (Q : Measure Lambda) [IsProbabilityMeasure Q]
    (Pi : Measure E) [SigmaFinite Pi]
    (K : ℕ → Lambda → ℕ) (Z : ℕ → ℕ → Lambda → ℝ × E)
    (hd : IsPoissonPointFamily K Z ((volume : Measure ℝ).prod Pi) Q)
    (hint : Integrable (fun z : E => min (1 : ℝ) |q z|) Pi)
    (d : ℝ) :
    let X := fun (t : NNReal) (w : Lambda) =>
      d * (t : ℝ) + (∫⁻ z in Ioc (0 : ℝ) (t : ℝ) ×ˢ ({y : E | 0 < q y}),
        ENNReal.ofReal (q z.2) ∂(poissonRandomMeasure K Z w)).toReal
    ∀ᵐ w ∂Q, ∀ s t : NNReal, s ≤ t →
      X t w - X s w = d * ((t : ℝ)-(s : ℝ)) +
        (∫⁻ z in Ioc (s : ℝ) (t : ℝ) ×ˢ ({y : E | 0 < q y}),
          ENNReal.ofReal (q z.2) ∂(poissonRandomMeasure K Z w)).toReal := by
  dsimp only
  filter_upwards [positivePoissonAllTimeMassFiniteV1WeightedV1 q hq Q Pi K Z hd hint] with w hw
  intro s t hst
  have hsr : (s : ℝ) ≤ (t : ℝ) := by exact_mod_cast hst
  let R (a b : ℝ) := Ioc a b ×ˢ ({y : E | 0 < q y})
  let M (a b : ℝ) := ∫⁻ z in R a b, ENNReal.ofReal (q z.2) ∂(poissonRandomMeasure K Z w)
  change d*(t : ℝ)+(M 0 t).toReal - (d*(s : ℝ)+(M 0 s).toReal) =
    d*((t : ℝ)-(s : ℝ))+(M s t).toReal
  have hdis : Disjoint (R 0 s) (R s t) := by
    apply Set.disjoint_left.2
    intro z ha hb
    exact (not_lt_of_ge ha.1.2) hb.1.1
  have hun : R 0 s ∪ R s t = R 0 t := by
    simp only [R,← union_prod,Ioc_union_Ioc_eq_Ioc s.coe_nonneg hsr]
  have hM : M 0 t = M 0 s + M s t := by
    dsimp [M]
    rw [← hun,lintegral_union (measurableSet_Ioc.prod (measurableSet_lt (measurable_const : Measurable (fun _ : E => (0 : ℝ))) hq)) hdis]
  have hfin : M s t < ⊤ := (lintegral_mono_set
    (show R s t ⊆ R 0 t from fun z hz => ⟨⟨s.coe_nonneg.trans_lt hz.1.1,hz.1.2⟩,hz.2⟩)).trans_lt (hw t)
  rw [hM,ENNReal.toReal_add (hw s).ne hfin.ne]
  ring
