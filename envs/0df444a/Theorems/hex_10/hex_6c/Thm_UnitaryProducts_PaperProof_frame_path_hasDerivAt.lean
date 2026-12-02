-- Prove2me | Theorems.hex_10.hex_6c.Thm_UnitaryProducts_PaperProof_frame_path_hasDerivAt
-- name    : UnitaryProducts.PaperProof.frame_path_hasDerivAt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:43:08.25446+00:00
-- url     : https://prove2.me/theorems/106cd1f7-277f-5cda-b318-f109e0ccf915
-- title:
--   Paper Proof: frame path has Deriv At
-- statement:
--   the rotating-frame estimate: the rotating path satisfies `Q' = i Q S'`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/RotatingFrame.lean#L83-L99
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/RotatingFrame.lean#L83-L99

module
public import Definitions.hex_80.hex_b4.Def_UnitaryProducts_PaperProof_ThmComparison
public import Definitions.hex_a6.hex_09.Def_UnitaryProducts_PaperProof_RotatingFrame
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.frame_path_hasDerivAt {K G U V : ℝ → 𝕄} {t : ℝ}
    (hK : (K t).IsHermitian)
    (hU : HasDerivAt U (-I • (K t * U t)) t)
    (hV : HasDerivAt V (-I • (G t * V t)) t)
    (hVV : V t * star (V t) = 1) :
    HasDerivAt (fun u ↦ star (U u) * V u)
      (I • (star (U t) * V t * frameIntegrand K G V t)) t := by sorry
