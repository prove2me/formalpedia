-- Prove2me | Theorems.hex_23.hex_39.Thm_UnitaryProducts_PaperProof_rounded_cell_integral
-- name    : UnitaryProducts.PaperProof.rounded_cell_integral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:50:13.364271+00:00
-- url     : https://prove2.me/theorems/2339e968-ae59-55da-8e7c-29298d07854b
-- title:
--   Paper Proof: rounded cell integral
-- statement:
--   The held Hamiltonian on an integer time cell integrates to the
--   trapezoidal average of its endpoint samples.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/BurgarthScaling.lean#L24-L65
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/BurgarthScaling.lean#L24-L65

module
public import Definitions.hex_52.hex_c1.Def_UnitaryProducts_Prose_UnifiedQuadrature
public import Definitions.hex_f5.hex_7d.Def_UnitaryProducts_Prose_RoundedClockQuarter
public import Definitions.hex_33.hex_37.Def_UnitaryProducts_PaperProof_BurgarthScaling
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Real Set Matrix Filter MeasureTheory
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Prose
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.rounded_cell_integral (H : ℝ → 𝕄) {T j : ℕ} (hj : j < T) :
    (∫ t in (j : ℝ)..(j + 1 : ℝ), H ((⌊t + 1 / 2⌋ : ℝ) / T)) =
      (1 / 2 : ℝ) • (H ((j : ℝ) / T) + H ((j + 1 : ℝ) / T)) := by sorry
