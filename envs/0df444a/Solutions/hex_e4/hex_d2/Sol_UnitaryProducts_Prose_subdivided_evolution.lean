-- Prove2me | solution 1 for UnitaryProducts.Prose.subdivided_evolution
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:46:12.380167+00:00
-- url     : https://prove2.me/submissions/a0ce4ee1-3f30-493c-9abd-048cd4393db6

module
public import Definitions.hex_77.hex_5e.Def_UnitaryProducts_Prose_FineSteps
public import Definitions.hex_73.hex_7e.Def_UnitaryProducts_Prose_UnitStepsCorrector
public import Definitions.hex_38.hex_a0.Def_UnitaryProducts_Prose_Discussion
public import Theorems.hex_92.hex_b4.Thm_UnitaryProducts_Paper_rescaled_evolution
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts UnitaryProducts.Prose
open UnitaryProducts.Paper
namespace UnitaryProducts.Prose
theorem _root_.solution {d : ℕ}
    {H U : ℝ → Matrix (Fin d) (Fin d) ℂ} {T : ℝ}
    (hU : IsEvolution (fun t ↦ H (t / T)) U 0 T)
    {n : ℕ} (hn : 0 < n) :
    IsEvolution (fun t ↦ (n : ℝ)⁻¹ • H (t / ((n : ℝ) * T)))
      (fun t ↦ U (t / n)) 0 ((n : ℝ) * T) ∧
      U (((n : ℝ) * T) / n) = U T := by
  have hnpos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hscale := rescaled_evolution hU (inv_pos.mpr hnpos)
  have htime : T / (n : ℝ)⁻¹ = (n : ℝ) * T := by
    rw [div_inv_eq_mul, mul_comm]
  constructor
  · simpa only [htime, div_eq_mul_inv, mul_comm] using hscale
  · congr 1
    exact mul_div_cancel_left₀ T hnpos.ne'
end UnitaryProducts.Prose
