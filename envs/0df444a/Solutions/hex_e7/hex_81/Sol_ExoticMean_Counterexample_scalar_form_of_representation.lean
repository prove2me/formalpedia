-- Prove2me | solution 1 for ExoticMean.Counterexample.scalar_form_of_representation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:20:34.299604+00:00
-- url     : https://prove2.me/submissions/e30c80fd-7012-421f-8981-5608831f804c

module
public import Definitions.hex_65.hex_6f.Def_ALCS_Definitions
public import Definitions.hex_1f.hex_c7.Def_ALCS_Examples_Periodization
public import Definitions.hex_41.hex_15.Def_ALCS_Examples_NoRepresentation

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology BigOperators
open ExoticMean ExoticMean.Counterexample
attribute [local instance] ExoticMean.Counterexample._p2m_local_instance_df173129e1_47
open Periodization
namespace ExoticMean.Counterexample
theorem _root_.solution (S : ScalarSystem)
    (hT : ∀ t, S.T t = ContinuousLinearMap.id ℝ ℝ)
    (h : HasIntegralRepresentation S) :
    ∃ b : ℝ, ∀ t : ℝ, 0 ≤ t → ∀ u : Input,
      S.Φ t u = b * ∫ s in Ioc (0 : ℝ) t, u s := by
  obtain ⟨B, hB⟩ := h
  refine ⟨B 1, ?_⟩
  have hBx (x : ℝ) : B x = B 1 * x := by
    calc
      B x = B (x • (1 : ℝ)) := by simp
      _ = x • B 1 := B.map_smul x 1
      _ = B 1 * x := by simp [mul_comm]
  intro t ht u
  rw [hB t ht u]
  have heq : (fun s => S.T (t - s) (B (u s))) = (fun s => B 1 * u s) := by
    funext s
    rw [hT, ContinuousLinearMap.id_apply, hBx]
  rw [heq]
  exact integral_const_mul _ _
end ExoticMean.Counterexample
