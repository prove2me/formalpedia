-- Prove2me | solution 1 for Kyprianou.Ch05.canonicalBivariatePoissonProjectionLinearV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T09:33:46.18087+00:00
-- url     : https://prove2.me/submissions/8d467737-bdf5-4919-97f9-0b17bdb49f77

import Theorems.hex_6c.hex_e2.Thm_Kyprianou_Ch05_poissonNullMarkRegionV1
import Theorems.hex_02.hex_a6.Thm_Kyprianou_Ch05_weightedPoissonProjectionLinearV1
import Definitions.hex_81.hex_35.Def_LeanLevy_RandomMeasure_PoissonFiltration
import Theorems.hex_46.hex_a6.Thm_Kyprianou_Ch05_bivariateTruncatedProjectionIntegrableV1
import Theorems.hex_a3.hex_12.Thm_Kyprianou_Ch05_positivePoissonAllTimeMassFiniteV1WeightedV1
import Mathlib.Data.ENNReal.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Defs
open MeasureTheory ProbabilityTheory Filter Set Complex Topology Kyprianou.Ch05
open scoped NNReal ENNReal Classical
set_option autoImplicit false

theorem solution
    {Λ : Type} [MeasurableSpace Λ]
    (Q : Measure Λ) [IsProbabilityMeasure Q]
    (Pi : Measure (ℝ × ℝ)) [SigmaFinite Pi]
    (K : ℕ → Λ → ℕ) (Z : ℕ → ℕ → Λ → ℝ × (ℝ × ℝ))
    (hd : IsPoissonPointFamily K Z ((volume : Measure ℝ).prod Pi) Q)
    (hs : Pi ((Ici (0 : ℝ)) ×ˢ (Ici (0 : ℝ)))ᶜ = 0)
    (hi : (∫⁻ z, ENNReal.ofReal (min (1 : ℝ) (z.1+z.2)) ∂Pi) < ⊤)
    (d e a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    let C := fun (q : ℝ × ℝ → ℝ) (c : ℝ) (t : NNReal) (w : Λ) =>
      c*(t : ℝ) + (∫⁻ z in Ioc (0 : ℝ) (t : ℝ) ×ˢ {y | 0 < q y},
        ENNReal.ofReal (q z.2) ∂(poissonRandomMeasure K Z w)).toReal
    ∀ᵐ w ∂Q, ∀ t : NNReal,
      C (fun y => a*y.1+b*y.2) (a*d+b*e) t w =
        a*C Prod.fst d t w + b*C Prod.snd e t w := by
  dsimp only
  have hi1 : Integrable (fun z : ℝ × ℝ => min (1 : ℝ) |z.1|) Pi := by
    simpa using bivariateTruncatedProjectionIntegrableV1 Pi hs hi 1 0 zero_le_one le_rfl
  have hi2 : Integrable (fun z : ℝ × ℝ => min (1 : ℝ) |z.2|) Pi := by
    simpa using bivariateTruncatedProjectionIntegrableV1 Pi hs hi 0 1 le_rfl zero_le_one
  have hS : MeasurableSet (((Ici (0 : ℝ)) ×ˢ (Ici (0 : ℝ)))ᶜ) :=
    (measurableSet_Ici.prod measurableSet_Ici).compl
  filter_upwards [poissonNullMarkRegionV1 Q Pi K Z hd _ hS hs,
    positivePoissonAllTimeMassFiniteV1WeightedV1 Prod.fst measurable_fst Q Pi K Z hd hi1,
    positivePoissonAllTimeMassFiniteV1WeightedV1 Prod.snd measurable_snd Q Pi K Z hd hi2] with w hz hf hg
  intro t
  let μ := poissonRandomMeasure K Z w
  have hp : ∀ᵐ z ∂μ, z.2 ∈ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ) := by
    rw [ae_iff]
    have he : {z : ℝ × (ℝ × ℝ) | z.2 ∉ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)} =
        (univ : Set ℝ) ×ˢ ((Ici (0 : ℝ)) ×ˢ (Ici (0 : ℝ)))ᶜ := by
      ext z
      simp
    rw [he]
    exact hz
  have hqpos : ∀ᵐ z ∂μ.restrict (Ioc (0 : ℝ) (t : ℝ) ×ˢ univ), 0 ≤ z.2.1 :=
    ae_restrict_of_ae (hp.mono fun z hz => hz.1)
  have hrpos : ∀ᵐ z ∂μ.restrict (Ioc (0 : ℝ) (t : ℝ) ×ˢ univ), 0 ≤ z.2.2 :=
    ae_restrict_of_ae (hp.mono fun z hz => hz.2)
  have he := weightedPoissonProjectionLinearV1 μ (Ioc (0 : ℝ) (t : ℝ)) measurableSet_Ioc
    Prod.fst Prod.snd measurable_fst measurable_snd hqpos hrpos (hf t) (hg t) a b ha hb
  change (a*d+b*e)*(t : ℝ) + _ = _
  rw [he]
  ring
