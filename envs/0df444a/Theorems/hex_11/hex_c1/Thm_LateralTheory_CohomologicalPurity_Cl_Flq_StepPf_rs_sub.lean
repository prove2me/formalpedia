-- Prove2me | Theorems.hex_11.hex_c1.Thm_LateralTheory_CohomologicalPurity_Cl_Flq_StepPf_rs_sub
-- name    : LateralTheory.CohomologicalPurity.Cl.Flq.StepPf.rs_sub
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:38:44.078419+00:00
-- url     : https://prove2.me/theorems/11c10924-fbbf-529c-8537-3375cc41240f
-- title:
--   Step Pf: rs sub
-- statement:
--   The Step Pf construction uses the rs sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafStepPf.lean#L66-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafStepPf.lean#L66-L67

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

theorem LateralTheory.CohomologicalPurity.Cl.Flq.StepPf.rs_sub {G : Shv R} {X : Scheme.{0}} {V W : X.Opens} (h : V ≤ W) (x y : Sec G W.toScheme) :
    rs h (x - y) = rs h x - rs h y := by sorry
