-- Prove2me | Theorems.hex_05.hex_12.Thm_LateralTheory_CohomologicalPurity_DictPf_pinv_eq_zero
-- name    : LateralTheory.CohomologicalPurity.DictPf.pinv_eq_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:43:52.977859+00:00
-- url     : https://prove2.me/theorems/05122873-a81f-5e92-b2a1-e4bf6b1607cf
-- title:
--   Dict Pf: pinv eq zero
-- statement:
--   The Dict Pf construction uses the pinv eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafDictPf.lean#L170-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafDictPf.lean#L170-L176

import Definitions.hex_a6.hex_fe.Def_Development_EtaleCohomology_CohomologicalPurity_LeafClCut
import Definitions.hex_ac.hex_10.Def_Development_EtaleCohomology_KummerTheory_FlasquePf
import Definitions.hex_30.hex_de.Def_Development_EtaleCohomology_CohomologicalPurity_LeafDictPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.DictPf
variable (hD : Cl.LeafDisc) (hE : LeafEv) (hP : LeafPair) (hB : LeafDbl) (q : ℕ) (n i : ℤ)

theorem LateralTheory.CohomologicalPurity.DictPf.pinv_eq_zero {X : Scheme.{0}} (U : X.Opens) (c : H (ZMod q) (disc.obj (Qp U)) (tw q i) n) :
    pull _ (eD hB U).inv (tw q i) n c = 0 ↔ c = 0 := by sorry
