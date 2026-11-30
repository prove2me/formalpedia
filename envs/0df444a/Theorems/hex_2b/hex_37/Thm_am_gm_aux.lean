-- Prove2me | Theorems.hex_2b.hex_37.Thm_am_gm_aux
-- name    : am_gm_aux
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:31:06.48493+00:00
-- url     : https://prove2.me/theorems/2b37f148-1f78-5665-86ff-cf075dd694e0
-- title:
--   am gm aux: am gm aux
-- statement:
--   The am gm aux construction uses the am gm aux property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L2238-L2242
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L2238-L2242

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology

theorem am_gm_aux {x y t : ℝ} (ht : 0 < t) : x * y ≤ (t * x ^ 2 + y ^ 2 / t) / 2 := by sorry
