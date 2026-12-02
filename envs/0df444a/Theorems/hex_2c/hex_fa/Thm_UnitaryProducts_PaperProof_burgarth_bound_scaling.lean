-- Prove2me | Theorems.hex_2c.hex_fa.Thm_UnitaryProducts_PaperProof_burgarth_bound_scaling
-- name    : UnitaryProducts.PaperProof.burgarth_bound_scaling
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:50:16.425859+00:00
-- url     : https://prove2.me/theorems/2cfa966a-6d6b-54ce-b12b-56a903100bac
-- title:
--   Paper Proof: burgarth bound scaling
-- statement:
--   Multiplying the primitive bound by one plus the two generator-norm
--   integrals gives a runtime-independent bound, exactly the scaling described
--   in the introduction's discussion of Burgarth et al.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/BurgarthScaling.lean#L286-L312
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/BurgarthScaling.lean#L286-L312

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

theorem UnitaryProducts.PaperProof.burgarth_bound_scaling {H Hd : ℝ → 𝕄} {L : ℝ}
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt H (Hd s) (Icc 0 1) s)
    (hlip : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖Hd t - Hd s‖ ≤ L * |t - s|) {T : ℕ} (hT : 0 < T) :
    let C := 3 * L / 4 + unitSupNorm Hd / 2
    C / T * (1 + (∫ t in (0 : ℝ)..T, ‖H (t / T)‖) +
      (∫ t in (0 : ℝ)..T, ‖H ((⌊t + 1 / 2⌋ : ℝ) / T)‖)) ≤
      C * (1 + 2 * unitSupNorm H) := by sorry
