-- Prove2me | Theorems.hex_44.hex_42.Thm_LateralTheory_E_t_E1Cut_conn_sq
-- name    : LateralTheory.E.t_E1Cut.conn_sq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:48:51.045921+00:00
-- url     : https://prove2.me/theorems/4442f711-7ad6-4d5e-8c56-35a300378f6b
-- title:
--   t E1 Cut: conn sq
-- statement:
--   The t E1 Cut construction uses the conn sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/EtaleDegreeZeroCohomologyEquivLocallyConstantFun.lean#L104-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/EtaleDegreeZeroCohomologyEquivLocallyConstantFun.lean#L104-L106

import Definitions.hex_c4.hex_c9.Def_Development_EtaleCohomology_EtaleSheaves_EtaleChapterEOne
import Definitions.hex_8f.hex_d4.Def_Development_EtaleCohomology_EtaleSheaves_EtaleDegreeZeroCohomologyEquivLocallyConstantFun
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.t_E1Cut

theorem LateralTheory.E.t_E1Cut.conn_sq (R : Type) [CommRing R] {E E' G G' : Spc} {f : E ⟶ E'} {g : G ⟶ G'} {a : E ⟶ G} {b : E' ⟶ G'} (w : f ≫ b = a ≫ g)
    {F : Shv R} (ha : Eqv R a F) (hb : Eqv R b F) (n : ℤ) : Conn R f F n ↔ Conn R g F n := by sorry
