-- Prove2me | Theorems.hex_33.hex_6a.Thm_P2M_UpperTheory_GalN_RelA_where__0d3156d87b36
-- name    : P2M_UpperTheory_GalN_RelA_where__0d3156d87b36
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T09:38:50.246739+00:00
-- url     : https://prove2.me/theorems/336a8033-88ae-5b8f-b6b3-6c087c274080
-- title:
--   P2 M Upper Theory Gal N Rel A where  0d3156d87b36: P2 M Upper Theory Gal N Rel A where  0d3156d87b36
-- statement:
--   The P2 M Upper Theory Gal N Rel A where  0d3156d87b36 construction uses the P2 M Upper Theory Gal N Rel A where  0d3156d87b36 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/StringRepresentations/AdmissibleTemperedUnramified.lean#L37-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/StringRepresentations/AdmissibleTemperedUnramified.lean#L37-L38

import Definitions.hex_32.hex_ff.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CuspidalSupport_GaloisStatementWeakOfFull
import Definitions.hex_45.hex_07.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_AdmissibleTemperedUnramified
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
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Formalism.MainNotions.N Formalism.MainNotions.SumRepresentations Formalism.MainNotions.SumRepresentations.At UpperTheory.Lit.Car
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (A : NAut N)
variable {N A}

theorem P2M_UpperTheory_GalN_RelA_where__0d3156d87b36 {w : PlE H} {x y : A.LP w} (h : _root_.UpperTheory.GalN.RelA N A x y) (m : A.mono0 y) : UpperTheory.Lit.Car.RelA N A x y := by sorry

alias «UpperTheory».«GalN».«RelA».«where₂» := P2M_UpperTheory_GalN_RelA_where__0d3156d87b36
