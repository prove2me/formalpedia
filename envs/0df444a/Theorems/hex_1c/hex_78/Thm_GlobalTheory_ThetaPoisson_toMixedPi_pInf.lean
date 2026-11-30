-- Prove2me | Theorems.hex_1c.hex_78.Thm_GlobalTheory_ThetaPoisson_toMixedPi_pInf
-- name    : GlobalTheory.ThetaPoisson.toMixedPi_pInf
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T14:32:16.126037+00:00
-- url     : https://prove2.me/theorems/1c784ef3-d107-5eba-8618-92f9dee26535
-- title:
--   Theta Poisson: to Mixed Pi p Inf
-- statement:
--   The Theta Poisson construction uses the to Mixed Pi p Inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MeasurePreservingToMixedPiSymm.lean#L211-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MeasurePreservingToMixedPiSymm.lean#L211-L212

import Mathlib
import Definitions.hex_5e.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DifferentiableAtChart
import Definitions.hex_f8.hex_71.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixAdelic
import Definitions.hex_96.hex_71.Def_CompanionTheory_AutomorphicTheory_UnitriangularMeasure_AdeleCoordinateMeasure_GJGlobalModulus
import Definitions.hex_4b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MeasurePreservingToMixedPiSymm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThetaPoisson
open NumberField MeasureTheory Matrix GroundTheory.Global GroundTheory.Automorphic.GJMatrix GlobalTheory.CuspRep
open GroundTheory.Automorphic.GJGlobal.Modulus
open scoped NumberField.AdeleRing nonZeroDivisors SchwartzMap FourierTransform ContDiff Classical ENNReal
variable (E : Type) [Field E] [NumberField E] [IsTotallyComplex E]
variable (n : ℕ)
variable {E n}

theorem GlobalTheory.ThetaPoisson.toMixedPi_pInf (y : Fin n → Ad E) : toMixedPi E n (fun i => pInf E (y i)) = infPartPi y := by sorry
