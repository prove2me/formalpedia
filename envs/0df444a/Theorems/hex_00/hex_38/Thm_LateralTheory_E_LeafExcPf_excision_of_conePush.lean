-- Prove2me | Theorems.hex_00.hex_38.Thm_LateralTheory_E_LeafExcPf_excision_of_conePush
-- name    : LateralTheory.E.LeafExcPf.excision_of_conePush
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:31:36.479823+00:00
-- url     : https://prove2.me/theorems/00381d1b-f9bb-5fac-b055-a85370d06ad0
-- title:
--   Leaf Exc Pf: excision of cone Push
-- statement:
--   The Leaf Exc Pf construction uses the excision of cone Push property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ConeExcision/ExcisionOfConePush.lean#L40-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ConeExcision/ExcisionOfConePush.lean#L40-L42

import Definitions.hex_0a.hex_a6.Def_Development_EtaleCohomology_EtaleSheaves_ConeExcision
import Definitions.hex_ee.hex_de.Def_Development_EtaleCohomology_EtaleSheaves_ConeExcision_ExcisionOfConePush
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafExcPf
variable (R : Type) [CommRing R]

theorem LateralTheory.E.LeafExcPf.excision_of_conePush (hRel : LateralTheory.E.t_E6Cut.LeafRel) (hSq : LeafSq) (hCone : LeafConePush) :
    LateralTheory.E.t_E6Cut.LeafExc := by sorry
