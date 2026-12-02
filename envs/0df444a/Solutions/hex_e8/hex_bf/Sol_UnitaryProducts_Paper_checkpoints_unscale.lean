-- Prove2me | solution 1 for UnitaryProducts.Paper.checkpoints_unscale
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:53:26.270915+00:00
-- url     : https://prove2.me/submissions/d545eaa3-0437-49bb-8d45-e08e27f3b162

module
public import Definitions.hex_aa.hex_24.Def_UnitaryProducts_Paper_EvolutionAndFineSteps
public import Definitions.hex_a7.hex_60.Def_UnitaryProducts_Paper_OneVariable
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology ENNReal Pointwise
open Complex Set MeasureTheory Filter
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
omit [NeZero d]
namespace UnitaryProducts.Paper
theorem _root_.solution {G : ℝ → 𝕄} {T : ℝ} (hT : 0 < T) {n : ℕ} {t : ℕ → ℝ}
    (ht : (variationCheckpoints G T n).2.1 t) (H : ℝ → 𝕄) :
    (variationCheckpoints H 1 n).2.1 (fun j ↦ t j / T) :=
  ⟨fun _ _ hab ↦ div_le_div_of_nonneg_right (ht.1 hab) hT.le,
    by simp only [ht.2.1, zero_div], by simp only [ht.2.2, div_self hT.ne']⟩
end UnitaryProducts.Paper
