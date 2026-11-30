-- Prove2me | Theorems.hex_0f.hex_63.Thm_LateralTheory_E_LeafExcPf_LeafExc_of
-- name    : LateralTheory.E.LeafExcPf.LeafExc_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:29:00.341317+00:00
-- url     : https://prove2.me/theorems/0f6391e1-bd89-5686-bf05-ebbe510b6021
-- title:
--   Leaf Exc Pf: Leaf Exc of
-- statement:
--   The Leaf Exc Pf construction uses the Leaf Exc of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ConeExcision.lean#L24-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ConeExcision.lean#L24-L34

import Definitions.hex_91.hex_4f.Def_Development_EtaleCohomology_EtaleSheaves_LeafChartRing
import Definitions.hex_0a.hex_a6.Def_Development_EtaleCohomology_EtaleSheaves_ConeExcision
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC LateralTheory.E.t_E6Cut
open LateralTheory LateralTheory.E LateralTheory.E.LeafExcPf

theorem LateralTheory.E.LeafExcPf.LeafExc_of (hRel : LeafRel) (hMono : LeafMono) (hSq : LeafSq) (hCone : LeafConePush) : LeafExc := by sorry
