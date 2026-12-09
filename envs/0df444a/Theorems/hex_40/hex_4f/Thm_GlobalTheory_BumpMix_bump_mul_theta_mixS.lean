-- Prove2me | Theorems.hex_40.hex_4f.Thm_GlobalTheory_BumpMix_bump_mul_theta_mixS
-- name    : GlobalTheory.BumpMix.bump_mul_theta_mixS
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T17:32:46.710564+00:00
-- url     : https://prove2.me/theorems/404f0538-2cb0-5bf6-8e94-815d072156a5
-- title:
--   Bump Mix: bump mul theta mix S
-- statement:
--   The Bump Mix construction uses the bump mul theta mix S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsThetaFunctionMixedCoordinateBumpMulCore.lean#L28-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsThetaFunctionMixedCoordinateBumpMulCore.lean#L28-L69

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_1f.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaRestrictionDownWittTowerSurjective
import Definitions.hex_19.hex_59.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WittExtensionSumMulMiddleCoordinate
import Definitions.hex_ef.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PoincareSumOverRationalHomThetaLawZeroCoreStatement
import Definitions.hex_f4.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousPoincareSumOverRationalHomBumpStatement
import Definitions.hex_fa.hex_18.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PoincareSumHalfWittHeisenbergLevelOfZeroCoreStatement
import Definitions.hex_c9.hex_05.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContDiffPoincareSumOverRationalHomRealDirectionsStatement
import Definitions.hex_ab.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MixedCoordinatePoincareSumHalfWittEqBumpStatement
import Definitions.hex_87.hex_52.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsThetaFunctionMixedCoordinateBumpMulCore
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin
open GlobalTheory GlobalTheory.BumpMix

theorem GlobalTheory.BumpMix.bump_mul_theta_mixS : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ), IsStdChar D ψ (-1) → ∀ (S S₀ T : HSp D) (ρ : ℕ) (d : HypDec S S₀ ρ) (v : VolM D T.rank ρ) (β : Mx D T.rank ρ → ℂ) (g : WO S₀ T → ℂ), IsBump β → IsThetaFunO ψ S₀ T g → ∃ Φ, IsThetaFunO ψ S T Φ ∧ ∀ x, d.mixS T ψ v.μ v.𝓕 Φ x = β x • g := by sorry
