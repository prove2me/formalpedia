-- Prove2me | Theorems.hex_10.hex_43.Thm_P2M_UpperTheory_GalS_weakA__f17fd2294cde
-- name    : P2M_UpperTheory_GalS_weakA__f17fd2294cde
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T21:47:08.80815+00:00
-- url     : https://prove2.me/theorems/1043f743-3586-5784-a5d9-424f8a478e9c
-- title:
--   P2 M Upper Theory Gal S weak A  f17fd2294cde: P2 M Upper Theory Gal S weak A  f17fd2294cde
-- statement:
--   The P2 M Upper Theory Gal S weak A  f17fd2294cde construction uses the P2 M Upper Theory Gal S weak A  f17fd2294cde property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TypeConditions/AutomorphicGaloisAdmissible.lean#L166-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TypeConditions/AutomorphicGaloisAdmissible.lean#L166-L166

import Definitions.hex_45.hex_07.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_AdmissibleTemperedUnramified
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_f3.hex_1e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_Transported
import Definitions.hex_73.hex_71.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_AutomorphicGaloisAdmissible
import Theorems.hex_e3.hex_3d.Thm_P2M_UpperTheory_GalN_weakA__160c2fed26ab
import Theorems.hex_8f.hex_5c.Thm_UpperTheory_GalN_exists_inv_unr
import Theorems.hex_32.hex_17.Thm_UpperTheory_Lit_Car_eq_pow_of_mul
import Theorems.hex_15.hex_e0.Thm_UpperTheory_Lit_Car_inePol_char_unr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.GalS
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Formalism.MainNotions.N Formalism.MainNotions.SumRepresentations Formalism.MainNotions.SumRepresentations.At
open UpperTheory.Lit.Car (eq_pow_of_mul inePol_char_unr)
open UpperTheory.GalN (RelA CuspA exists_inv_unr)
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (A : NAut N)
variable {N A}
variable (N A)
variable {N A}

theorem P2M_UpperTheory_GalS_weakA__f17fd2294cde (h : AutomorphicGaloisAdmissible N A) : AutomorphicGaloisAdmissible N A := by sorry

alias «UpperTheory».«GalS».«weakA'» := P2M_UpperTheory_GalS_weakA__f17fd2294cde
