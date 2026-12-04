-- Prove2me | Theorems.hex_28.hex_e7.Thm_UpperTheory_GalS_Tm_of_unr
-- name    : UpperTheory.GalS.Tm.of_unr
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T16:33:37.411305+00:00
-- url     : https://prove2.me/theorems/28e7fcd5-80ce-526f-9e33-ecfeec137f73
-- title:
--   Tm: of unr
-- statement:
--   The Tm construction uses the of unr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TypeConditions/AutomorphicGaloisAdmissible.lean#L31-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TypeConditions/AutomorphicGaloisAdmissible.lean#L31-L31

import Definitions.hex_45.hex_07.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_AdmissibleTemperedUnramified
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_f3.hex_1e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_Transported
import Definitions.hex_73.hex_71.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_AutomorphicGaloisAdmissible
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

theorem UpperTheory.GalS.Tm.of_unr {w : PlE H} {y : A.LP w} (h : A.unr y) : Tm N A y := by sorry
