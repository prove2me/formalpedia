-- Prove2me | solution 1 for UnitaryProducts.PaperProof.gap_power_inverse_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:19:07.736473+00:00
-- url     : https://prove2.me/submissions/afad7b44-b238-4533-82a0-a73727c9a64f

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Definitions.hex_40.hex_43.Def_UnitaryProducts_Spectral_Weyl
public import Definitions.hex_bc.hex_3c.Def_UnitaryProducts_PaperProof_UniformConsequences
public import Definitions.hex_9c.hex_25.Def_UnitaryProducts_PaperProof_GapAdapted

set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology
open Real Set Matrix MeasureTheory Filter
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Corrector
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ
local notation "𝒯" => Matrix.toEuclideanCLM (n := Fin (d + 1)) (𝕜 := ℂ)
namespace UnitaryProducts.PaperProof
theorem _root_.solution {p g : ℝ} (hp : p ≤ 3 / 2)
    (hg : 0 < g) (hg2 : g ≤ 2) :
    g ^ (2 - 2 * p) ≤ 2 ^ (3 - 2 * p) / g := by
  have hexponent : 0 ≤ 3 - 2 * p := by linarith
  calc
    g ^ (2 - 2 * p) = g ^ (3 - 2 * p) / g := by
      rw [← Real.rpow_sub_one hg.ne']
      congr 1
      ring
    _ ≤ 2 ^ (3 - 2 * p) / g :=
      div_le_div_of_nonneg_right (Real.rpow_le_rpow hg.le hg2 hexponent) hg.le
end UnitaryProducts.PaperProof
