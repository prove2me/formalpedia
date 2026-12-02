-- Prove2me | solution 1 for UnitaryProducts.Prose.regulated_real_coefficient
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T20:41:52.783157+00:00
-- url     : https://prove2.me/submissions/e585d451-23d4-4a27-b480-73bac85f4633

module
public import Mathlib.Algebra.Order.Round
public import Definitions.hex_5b.hex_25.Def_UnitaryProducts_Evolution_RegulatedComparison
public import Definitions.hex_b5.hex_51.Def_UnitaryProducts_Evolution_RoundedClockEvolution
public import Definitions.hex_43.hex_71.Def_UnitaryProducts_Spectral_SinTheta
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.LinearAlgebra.Eigenspace.Matrix
public import Mathlib.Analysis.Real.Pi.Bounds
public import Definitions.hex_39.hex_4c.Def_UnitaryProducts_Prose_Preliminaries

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped Matrix.Norms.L2Operator Topology InnerProductSpace
open Complex Set Filter MeasureTheory Matrix
open UnitaryProducts UnitaryProducts.Prose
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Prose
theorem _root_.solution {G : ℝ → 𝕄} {a b : ℝ} (hG : Regulated G a b) :
    let A := fun t ↦ ContinuousLinearMap.mul ℝ 𝕄 (-I • G t)
    (∀ t ∈ Ico a b, ∃ L : 𝕄 →L[ℝ] 𝕄, Tendsto A (𝓝[>] t) (𝓝 L)) ∧
    (∀ t ∈ Ioc a b, ∃ L : 𝕄 →L[ℝ] 𝕄, Tendsto A (𝓝[<] t) (𝓝 L)) := by
  have hc : Continuous (fun X : 𝕄 ↦ ContinuousLinearMap.mul ℝ 𝕄 (-I • X)) :=
    (ContinuousLinearMap.mul ℝ 𝕄).continuous.comp (continuous_id.const_smul (-I))
  constructor
  · intro t ht
    obtain ⟨L, hL⟩ := hG.1 t ht
    exact ⟨_, hc.continuousAt.tendsto.comp hL⟩
  · intro t ht
    obtain ⟨L, hL⟩ := hG.2 t ht
    exact ⟨_, hc.continuousAt.tendsto.comp hL⟩
end UnitaryProducts.Prose
