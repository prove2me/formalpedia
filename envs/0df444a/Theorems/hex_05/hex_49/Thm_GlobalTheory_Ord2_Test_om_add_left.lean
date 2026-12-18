-- Prove2me | Theorems.hex_05.hex_49.Thm_GlobalTheory_Ord2_Test_om_add_left
-- name    : GlobalTheory.Ord2.Test.om_add_left
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T10:40:40.673066+00:00
-- url     : https://prove2.me/theorems/05492099-9ee1-5e8f-b5e9-e58ef05a1e71
-- title:
--   Test: om add left
-- statement:
--   The Test construction uses the om add left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/CohomologyInputsOfUnitary.lean#L40-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/CohomologyInputsOfUnitary.lean#L40-L40

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_88.hex_56.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_KatoStmt
import Definitions.hex_89.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormUnitPowSubOne
import Definitions.hex_ce.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharInertiaSurjective
import Definitions.hex_e1.hex_88.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CohomologyInputsOfUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV
open scoped Matrix
open GlobalTheory GlobalTheory.Ord2 GlobalTheory.Ord2.Test
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.Ord2.Test.om_add_left (x y z : Fin 2 → Qbar l) : om (x + y) z = om x z + om y z := by sorry
