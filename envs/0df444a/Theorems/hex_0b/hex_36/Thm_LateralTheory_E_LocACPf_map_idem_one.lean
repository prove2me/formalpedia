-- Prove2me | Theorems.hex_0b.hex_36.Thm_LateralTheory_E_LocACPf_map_idem_one
-- name    : LateralTheory.E.LocACPf.map_idem_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:01:24.608273+00:00
-- url     : https://prove2.me/theorems/0b3686bb-5cdc-5044-bc0a-2da5c8926468
-- title:
--   Loc ACPf: map idem one
-- statement:
--   The Loc ACPf construction uses the map idem one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LocACPf.lean#L29-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LocACPf.lean#L29-L37

import Definitions.hex_ec.hex_4d.Def_Development_EtaleCohomology_EtaleSheaves_CompCut
import Definitions.hex_1c.hex_94.Def_Development_EtaleCohomology_EtaleSheaves_LocACPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.CoverCut LateralTheory.E.BuildCut LateralTheory.E.CompCut
open LateralTheory LateralTheory.E LateralTheory.E.LocACPf
variable {W : Type} [CommRing W]

theorem LateralTheory.E.LocACPf.map_idem_one (hW : ProdACF W) (p : Ideal W) [p.IsPrime] {e : W} (he : IsIdempotentElem e) (hne : e ∉ p) :
    algebraMap W (Localization.AtPrime p) e = 1 := by sorry
