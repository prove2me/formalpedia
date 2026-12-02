-- Prove2me | Theorems.hex_2c.hex_2c.Thm_UnitaryProducts_PaperProof_burgarth_primitive_bound
-- name    : UnitaryProducts.PaperProof.burgarth_primitive_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:50:18.617225+00:00
-- url     : https://prove2.me/theorems/2c2c509e-861b-580c-b75c-a5c51dabba4d
-- title:
--   Paper Proof: burgarth primitive bound
-- statement:
--   The primitive of the rounded generator error is uniformly `O(1/T)` on
--   all physical times, including incomplete cells. Complete cells use cancellation;
--   the last partial cell is bounded directly by the first derivative.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/BurgarthScaling.lean#L104-L169
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/BurgarthScaling.lean#L104-L169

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

theorem UnitaryProducts.PaperProof.burgarth_primitive_bound {H Hd : ℝ → 𝕄} {T : ℕ} (hT : 0 < T)
    {D L : ℝ}
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt H (Hd s) (Icc 0 1) s)
    (hD : ∀ s ∈ Icc (0 : ℝ) 1, ‖Hd s‖ ≤ D)
    (hlip : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖Hd t - Hd s‖ ≤ L * |t - s|)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    ‖∫ u in (0 : ℝ)..t, H (u / T) - H ((⌊u + 1 / 2⌋ : ℝ) / T)‖ ≤
      (3 * L / 4 + D / 2) / T := by sorry
