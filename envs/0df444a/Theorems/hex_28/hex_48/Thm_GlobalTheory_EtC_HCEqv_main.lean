-- Prove2me | Theorems.hex_28.hex_48.Thm_GlobalTheory_EtC_HCEqv_main
-- name    : GlobalTheory.EtC.HCEqv.main
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T10:36:58.008357+00:00
-- url     : https://prove2.me/theorems/284855be-a475-5da3-85ec-99daa2c8ad69
-- title:
--   HCEqv: main
-- statement:
--   The HCEqv construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsEtaleCohomologyEquivalenceIffElementwise.lean#L8-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsEtaleCohomologyEquivalenceIffElementwise.lean#L8-L42

import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_7b.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CohomologyComplexOfSheafCocycleClassProperties
import Definitions.hex_1a.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsEtaleCohomologyEquivalenceIffElementwise
import Theorems.hex_ab.hex_0c.Thm_GlobalTheory_EtC_HCElements_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.HCEqv

theorem GlobalTheory.EtC.HCEqv.main : ∀ (R : Type) [CommRing R] (F : Shv R) (E E' : Spc) (f : E ⟶ E'),
    Eqv R f F ↔ SurjH ((HC R F).map f.op) ∧ InjH ((HC R F).map f.op) := by sorry
