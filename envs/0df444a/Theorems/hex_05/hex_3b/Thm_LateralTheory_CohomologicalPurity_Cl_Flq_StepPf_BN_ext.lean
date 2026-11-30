-- Prove2me | Theorems.hex_05.hex_3b.Thm_LateralTheory_CohomologicalPurity_Cl_Flq_StepPf_BN_ext
-- name    : LateralTheory.CohomologicalPurity.Cl.Flq.StepPf.BN_ext
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:38:56.520391+00:00
-- url     : https://prove2.me/theorems/053b6138-7b36-5ad3-8a81-1f07156e40c9
-- title:
--   Step Pf: BN ext
-- statement:
--   The Step Pf construction uses the BN ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafStepPf.lean#L98-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafStepPf.lean#L98-L110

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

theorem LateralTheory.CohomologicalPurity.Cl.Flq.StepPf.BN_ext (hE : LeafSNext) {K : Cx R} (hinj : ∀ s, Injective (K.X s)) {X : Scheme.{0}} {U V W : X.Opens} {n : ℤ}
    (h : V ≤ W) : ∀ a ∈ BN K U n V, ∃ b ∈ BN K U n W, rs h b = a := by sorry
