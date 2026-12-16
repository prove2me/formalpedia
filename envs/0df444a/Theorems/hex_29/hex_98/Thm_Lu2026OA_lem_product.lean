-- Prove2me | Theorems.hex_29.hex_98.Thm_Lu2026OA_lem_product
-- name    : Lu2026OA.lem_product
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T00:15:36.301955+00:00
-- url     : https://prove2.me/theorems/299886a3-6598-5697-9bc2-08ccddf1efcc
-- title:
--   Lemma 2.3: direct products
-- statement:
--   If G1 and G2 admit four-row difference matrices with adders, so does G1 x G2.
-- source:
--   X.-N. Lu, Orthogonal arrays OA(3,6,v) exist for all odd v >= 5, arXiv:2612.20554 (2026), Lemma 2.3

import Definitions.hex_75.hex_d3.Def_Lu2026OA_Defs
import Mathlib

namespace Lu2026OA

theorem lem_product (G₁ G₂ : Type) [AddCommGroup G₁] [AddCommGroup G₂]
    (h₁ : HasDMAdder G₁) (h₂ : HasDMAdder G₂) : HasDMAdder (G₁ × G₂) := by
  sorry

end Lu2026OA
