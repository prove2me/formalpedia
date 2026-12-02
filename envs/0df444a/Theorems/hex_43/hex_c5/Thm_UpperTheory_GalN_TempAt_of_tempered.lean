-- Prove2me | Theorems.hex_43.hex_c5.Thm_UpperTheory_GalN_TempAt_of_tempered
-- name    : UpperTheory.GalN.TempAt.of_tempered
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T09:41:36.232352+00:00
-- url     : https://prove2.me/theorems/43c5f415-e6e7-5a79-a175-07046218e36a
-- title:
--   Temp At: of tempered
-- statement:
--   The Temp At construction uses the of tempered property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/StringRepresentations/AllCuspidalOpenBound.lean#L29-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/StringRepresentations/AllCuspidalOpenBound.lean#L29-L31

import Definitions.hex_45.hex_07.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_AdmissibleTemperedUnramified
import Definitions.hex_42.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeSplitOne
import Definitions.hex_9d.hex_ae.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_AllCuspidalOpenBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.GalN
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Formalism.MainNotions.N Formalism.MainNotions.SumRepresentations Formalism.MainNotions.SumRepresentations.At
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (A : NAut N)
variable {N A}

theorem UpperTheory.GalN.TempAt.of_tempered {a : ℕ} {π : A.CG a} {w : PlE H} (h : A.tempered (A.locG π w)) : TempAt N A π w := by sorry
