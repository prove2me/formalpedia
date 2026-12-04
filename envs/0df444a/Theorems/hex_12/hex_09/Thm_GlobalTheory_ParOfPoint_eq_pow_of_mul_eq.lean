-- Prove2me | Theorems.hex_12.hex_09.Thm_GlobalTheory_ParOfPoint_eq_pow_of_mul_eq
-- name    : GlobalTheory.ParOfPoint.eq_pow_of_mul_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T06:28:40.000736+00:00
-- url     : https://prove2.me/theorems/12093bb8-edce-5b05-91d4-c92834f30d1f
-- title:
--   Par Of Point: eq pow of mul eq
-- statement:
--   The Par Of Point construction uses the eq pow of mul eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PointParameterIsTypeParameterOfTame.lean#L48-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PointParameterIsTypeParameterOfTame.lean#L48-L53

import Mathlib
import Definitions.hex_48.hex_de.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CoeffRingsHaveRootsOfUnity
import Definitions.hex_b3.hex_b7.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_GlobalDatumRegularityOfTypesCompatibility
import Definitions.hex_0e.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RowParamOfThetaLiftBaseChange
import Definitions.hex_25.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PointParameterIsTypeParameterOfTame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.L2 NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Polynomial GlobalTheory.Pass GlobalTheory.PendOf
noncomputable section
open GlobalTheory GlobalTheory.ParOfPoint

theorem GlobalTheory.ParOfPoint.eq_pow_of_mul_eq (A B : ℂ[X]) (n : ℕ) (hA : A.Monic) (hB : B.Monic) (h : A * B = (X - 1) ^ n) :
    A = (X - 1) ^ A.natDegree := by sorry
