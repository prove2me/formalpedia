-- Prove2me | Theorems.hex_3b.hex_00.Thm_Lu2026OA_lem_field
-- name    : Lu2026OA.lem_field
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T00:15:23.330587+00:00
-- url     : https://prove2.me/theorems/3b009b83-04ef-54fd-9b94-210eb39b7843
-- title:
--   Lemma 2.2: finite fields with at least four elements
-- statement:
--   Every finite field with at least four elements admits a four-row difference matrix with an adder.
-- source:
--   X.-N. Lu, Orthogonal arrays OA(3,6,v) exist for all odd v >= 5, arXiv:2612.20554 (2026), Lemma 2.2 (Ji and Yin)

import Definitions.hex_75.hex_d3.Def_Lu2026OA_Defs
import Mathlib

namespace Lu2026OA

theorem lem_field (F : Type) [Field F] [Fintype F] (hF : 4 ≤ Fintype.card F) :
    HasDMAdder F := by
  sorry

end Lu2026OA
