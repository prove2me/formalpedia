-- Prove2me | Theorems.hex_01.hex_31.Thm_LateralTheory_CohomologicalPurity_Cl_Flq_StepPf_res_sub
-- name    : LateralTheory.CohomologicalPurity.Cl.Flq.StepPf.res_sub
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:39:09.123774+00:00
-- url     : https://prove2.me/theorems/01319bd6-67dc-56a7-9acf-a14a8fe8604b
-- title:
--   Step Pf: res sub
-- statement:
--   The Step Pf construction uses the res sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafStepPf.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafStepPf.lean#L17-L18

import Definitions.hex_76.hex_c9.Def_Development_EtaleCohomology_CohomologicalPurity_LeafFlqPf
import Definitions.hex_60.hex_6a.Def_Development_EtaleCohomology_KummerTheory_GluePf
import Definitions.hex_ac.hex_10.Def_Development_EtaleCohomology_KummerTheory_FlasquePf
import Definitions.hex_90.hex_82.Def_Development_EtaleCohomology_CohomologicalPurity_LeafStepPf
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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Cl LateralTheory.CohomologicalPurity.Cl.Flq LateralTheory.CohomologicalPurity.Cl.Flq.StepPf
variable {R : Type} [CommRing R]

theorem LateralTheory.CohomologicalPurity.Cl.Flq.StepPf.res_sub {G : Shv R} {A B : Scheme.{0}} (f : A ⟶ B) (x y : Sec G B) :
    Sec.res f (x - y) = Sec.res f x - Sec.res f y := by sorry
