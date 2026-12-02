-- Prove2me | Theorems.hex_0b.hex_23.Thm_UnitaryProducts_PaperProof_burgarth_bound_bigO
-- name    : UnitaryProducts.PaperProof.burgarth_bound_bigO
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:31:43.035214+00:00
-- url     : https://prove2.me/theorems/0b23c159-58e4-5acd-9010-ad92c5d8f71f
-- title:
--   Paper Proof: burgarth bound big O
-- statement:
--   The numerical right side obtained from the cited primitive comparison is
--   `O(1)`, even though the primitive itself is uniformly `O(1/T)`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/BurgarthScaling.lean#L316-L339
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/BurgarthScaling.lean#L316-L339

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

theorem UnitaryProducts.PaperProof.burgarth_bound_bigO {H Hd : ℝ → 𝕄} {L : ℝ}
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt H (Hd s) (Icc 0 1) s)
    (hlip : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖Hd t - Hd s‖ ≤ L * |t - s|) :
    (fun T : ℕ ↦ (3 * L / 4 + unitSupNorm Hd / 2) / T *
      (1 + (∫ t in (0 : ℝ)..T, ‖H (t / T)‖) +
        (∫ t in (0 : ℝ)..T, ‖H ((⌊t + 1 / 2⌋ : ℝ) / T)‖))) =O[atTop]
          (fun _T : ℕ ↦ (1 : ℝ)) := by sorry
