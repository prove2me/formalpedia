-- Prove2me | Theorems.hex_17.hex_46.Thm_LateralTheory_E_SHLocPf_unit_of_etClosed
-- name    : LateralTheory.E.SHLocPf.unit_of_etClosed
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T15:47:24.512037+00:00
-- url     : https://prove2.me/theorems/1746a504-e02e-5255-abc6-d3d12a8c905e
-- title:
--   SHLoc Pf: unit of et Closed
-- statement:
--   The SHLoc Pf construction uses the unit of et Closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SHLocPf.lean#L23-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SHLocPf.lean#L23-L32

import Definitions.hex_24.hex_13.Def_Development_EtaleCohomology_EtaleSheaves_SHExistsPf
import Definitions.hex_24.hex_95.Def_Development_EtaleCohomology_EtaleSheaves_SHLocPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E3Cut Polynomial
open LateralTheory LateralTheory.E LateralTheory.E.SHLocPf

theorem LateralTheory.E.SHLocPf.unit_of_etClosed {O Ω : Type} [CommRing O] [Field Ω] (ψ : O →+* Ω) (h : EtClosed ψ)
    (x : O) (hx : ψ x ≠ 0) : IsUnit x := by sorry
