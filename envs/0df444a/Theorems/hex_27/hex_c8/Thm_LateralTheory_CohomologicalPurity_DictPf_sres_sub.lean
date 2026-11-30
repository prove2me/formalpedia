-- Prove2me | Theorems.hex_27.hex_c8.Thm_LateralTheory_CohomologicalPurity_DictPf_sres_sub
-- name    : LateralTheory.CohomologicalPurity.DictPf.sres_sub
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:44:19.387385+00:00
-- url     : https://prove2.me/theorems/27c8b891-1357-4086-b735-68210e71604b
-- title:
--   Dict Pf: sres sub
-- statement:
--   The Dict Pf construction uses the sres sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafDictPf.lean#L70-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafDictPf.lean#L70-L71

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

theorem LateralTheory.CohomologicalPurity.DictPf.sres_sub {R : Type} [CommRing R] {G : Shv R} {X Y : Scheme.{0}} (f : Y ⟶ X) (a b : Sec G X) :
    Sec.res f (a - b) = Sec.res f a - Sec.res f b := by sorry
