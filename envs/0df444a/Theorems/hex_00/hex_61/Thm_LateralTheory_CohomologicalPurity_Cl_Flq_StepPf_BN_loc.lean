-- Prove2me | Theorems.hex_00.hex_61.Thm_LateralTheory_CohomologicalPurity_Cl_Flq_StepPf_BN_loc
-- name    : LateralTheory.CohomologicalPurity.Cl.Flq.StepPf.BN_loc
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:38:45.489962+00:00
-- url     : https://prove2.me/theorems/0061491d-1296-5187-bfca-497a8383c041
-- title:
--   Step Pf: BN loc
-- statement:
--   The Step Pf construction uses the BN loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafStepPf.lean#L119-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafStepPf.lean#L119-L148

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

theorem LateralTheory.CohomologicalPurity.Cl.Flq.StepPf.BN_loc (hZ : LateralTheory.CohomologicalPurity.Cl.LeafZorn) (hSep : LeafSep) (hL : LeafSNloc) {K : Cx R} {X : Scheme.{0}}
    {U : X.Opens} {n : ℤ} (hOK : OK (ZN K U (n - 1))) (W : X.Opens) (a : Sec (K.X n) W.toScheme)
    (H : ∀ x ∈ W, ∃ (V : X.Opens) (h : V ≤ W), x ∈ V ∧ rs h a ∈ BN K U n V) : a ∈ BN K U n W := by sorry
