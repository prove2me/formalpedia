-- Prove2me | Theorems.hex_40.hex_91.Thm_GlobalTheory_AdmClasses_finite_quot_pow
-- name    : GlobalTheory.AdmClasses.finite_quot_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:12:27.420757+00:00
-- url     : https://prove2.me/theorems/409103b1-7108-51ec-8a62-34e27f2704f6
-- title:
--   Adm Classes: finite quot pow
-- statement:
--   The Adm Classes construction uses the finite quot pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdmissibleClassesPropsOfFlatCoefficient.lean#L150-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdmissibleClassesPropsOfFlatCoefficient.lean#L150-L159

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_c9.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteQuotientPow
import Definitions.hex_4b.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleClassesPropsOfFlatCoefficient
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdmClasses
open GlobalTheory.AdmLoc TensorProduct
open Formalism.MainNotions.N (twistRep coefRep)
open Formalism.GaloisCohomology (scalRep)
open ReciprocityTheory.Def (Z1 H1)
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

theorem GlobalTheory.AdmClasses.finite_quot_pow {lam p : O} (hl : Irreducible lam) (hp : ¬ IsUnit p) (a : ℕ)
    [Finite (O ⧸ Ideal.span {p ^ a})] : Finite (O ⧸ Ideal.span {lam ^ a}) := by sorry
