-- Prove2me | Theorems.hex_2c.hex_08.Thm_LateralTheory_E_t_E2Cut_qcqs_of
-- name    : LateralTheory.E.t_E2Cut.qcqs_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:43:01.000405+00:00
-- url     : https://prove2.me/theorems/2c08ddcd-0b65-593b-b9a4-73c41b6d15a9
-- title:
--   t E2 Cut: qcqs of
-- statement:
--   The t E2 Cut construction uses the qcqs of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LineHigh.lean#L175-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LineHigh.lean#L175-L177

import Definitions.hex_f7.hex_ab.Def_Development_EtaleCohomology_EtaleSheaves_EtaleChapterETwo
import Definitions.hex_92.hex_77.Def_Development_EtaleCohomology_EtaleSheaves_LineHigh
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.t_E2Cut

theorem LateralTheory.E.t_E2Cut.qcqs_of {A : Type} [CommRing A] {X : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of A)) [QuasiCompact p] [QuasiSeparated p] :
    CompactSpace X ∧ QuasiSeparatedSpace X := by sorry
