-- Prove2me | Theorems.hex_12.hex_8f.Thm_UnitaryProducts_Prose_midpoint_bit_truncation_piecewise
-- name    : UnitaryProducts.Prose.midpoint_bit_truncation_piecewise
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:33:06.122138+00:00
-- url     : https://prove2.me/theorems/128f11b7-3c62-595e-a2e4-0a421ab470e3
-- title:
--   Prose: midpoint bit truncation piecewise
-- statement:
--   Section 1: holding the stored truncated midpoint sample on each open
--   partition interval is a piecewise-constant family. Values at nodes are unrestricted.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/Fidelity.lean#L32-L42
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/Fidelity.lean#L32-L42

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

theorem UnitaryProducts.Prose.midpoint_bit_truncation_piecewise (H : ℝ → 𝕄) (k n : ℕ)
    (s : ℕ → ℝ) (index : ℝ → Fin n) (hn : 0 < n)
    (hs : StrictMonoOn s (Iic n))
    (hindex : ∀ j (hj : j < n), ∀ t ∈ Ioo (s j) (s (j + 1)), index t = ⟨j, hj⟩) :
    (piecewiseData (fun t ↦ truncHerm k
      (H ((s (index t) + s ((index t : ℕ) + 1)) / 2))) (s 0) (s n)).1 := by sorry
