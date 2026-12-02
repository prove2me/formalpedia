-- Prove2me | solution 1 for UnitaryProducts.Prose.width_resonance_distance
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:44:50.323251+00:00
-- url     : https://prove2.me/submissions/56108b7f-a9d7-44e4-9a2c-f67ab4ea321a

module
public import Definitions.hex_e3.hex_20.Def_UnitaryProducts_Prose_Introduction
public import Definitions.hex_1b.hex_ba.Def_UnitaryProducts_Prose_ExactCorrection
public import Definitions.hex_a9.hex_8c.Def_UnitaryProducts_PaperProof_CorProducts
public import Definitions.hex_bc.hex_3c.Def_UnitaryProducts_PaperProof_UniformConsequences
public import Definitions.hex_4f.hex_63.Def_UnitaryProducts_Walks_BandMultiplicity
public import Definitions.hex_01.hex_cb.Def_UnitaryProducts_Prose_Fidelity

set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology
open Complex Real Set Filter MeasureTheory Matrix
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Corrector UnitaryProducts.Dressed
noncomputable section
open UnitaryProducts UnitaryProducts.Prose
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Prose
theorem _root_.solution {x w : ℝ} (hw : w < 2 * π) (hx : |x| ≤ w)
    {m : ℤ} (hm : m ≠ 0) :
    0 < 2 * π - w ∧ 2 * π - w ≤ |x - 2 * π * m| := by
  have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by
    exact_mod_cast Int.one_le_abs hm
  have hperiod : 2 * π ≤ |2 * π * (m : ℝ)| := by
    rw [abs_mul, abs_of_pos (mul_pos (by norm_num) pi_pos)]
    exact le_mul_of_one_le_right (by positivity) hm1
  have htriangle := abs_sub_le (2 * π * (m : ℝ)) x 0
  rw [sub_zero, sub_zero, abs_sub_comm] at htriangle
  exact ⟨sub_pos.mpr hw, by linarith⟩
end UnitaryProducts.Prose
