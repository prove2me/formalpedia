-- Prove2me | Theorems.hex_2c.hex_d4.Thm_GlobalTheory_Poinc_DomTuple_absorbed_zero
-- name    : GlobalTheory.Poinc.DomTuple.absorbed_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T17:34:17.449548+00:00
-- url     : https://prove2.me/theorems/2cd48e47-2bee-54d9-9e2f-1190604bc33d
-- title:
--   Dom Tuple: absorbed zero
-- statement:
--   The Dom Tuple construction uses the absorbed zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDominantTuplePrescribedMemberLinearForm.lean#L64-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDominantTuplePrescribedMemberLinearForm.lean#L64-L65

import Mathlib
import Definitions.hex_25.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrdGeOfForall
import Definitions.hex_5b.hex_d7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__SiegelToroidalIntegral_e42d91fa8fb07a06
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_be.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsometryEqReflOfCongrModGeThree
import Definitions.hex_9f.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSupportingFormGapOffSmoothConeStatement
import Definitions.hex_d9.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDominantTuplePrescribedMemberLinearForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef GlobalTheory.Poinc
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.DomTuple
variable {X : Type} [AddCommGroup X]
variable {m : ℕ} (a : Fin m → X)
variable {a}

theorem GlobalTheory.Poinc.DomTuple.absorbed_zero : Absorbed a fun _ => 0 := by sorry
