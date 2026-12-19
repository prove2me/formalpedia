-- Prove2me | Theorems.hex_15.hex_4d.Thm_UpperTheory_GalN_V_newformAut0
-- name    : UpperTheory.GalN.V.newformAut0
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T18:32:05.193514+00:00
-- url     : https://prove2.me/theorems/154d2553-9091-5af7-bbc9-87f949594301
-- title:
--   V: newform Aut0
-- statement:
--   The V construction uses the newform Aut0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AdmissibleResidues/NewformAut0.lean#L13-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AdmissibleResidues/NewformAut0.lean#L13-L17

import Definitions.hex_f3.hex_dc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_NewformAut
import Definitions.hex_2a.hex_5d.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AdmissibleResidues_PolarizedAutomorphicOfAutP
import Definitions.hex_72.hex_b6.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AdmissibleResidues_NewformAut0
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.GalN.V
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Polynomial GlobalTheory.GalOfCusp
open UpperTheory.V.Af
open scoped Matrix

theorem UpperTheory.GalN.V.newformAut0 :
    UpperTheory.V.Af.Hypotheses₂ → NewformAut0 := by sorry
