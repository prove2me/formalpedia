-- Prove2me | Theorems.hex_0e.hex_cc.Thm_GlobalTheory_CompanionTheory_Ar_Num_BaseChange_isMultiHomogIdeal_pointIdeal
-- name    : GlobalTheory.CompanionTheory.Ar.Num.BaseChange.isMultiHomogIdeal_pointIdeal
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T09:21:58.009139+00:00
-- url     : https://prove2.me/theorems/0ecc2e62-7a81-5529-a1ea-7366ec565c2f
-- title:
--   Base Change: is Multi Homog Ideal point Ideal
-- statement:
--   The Base Change construction uses the is Multi Homog Ideal point Ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ModelOverDvrExtension.lean#L297-L313
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ModelOverDvrExtension.lean#L297-L313

import Mathlib
import Definitions.hex_2e.hex_4d.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsPreFamilyOfLatticeFamilyTwo
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_9a.hex_34.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PDvrConeDimTrdeg
import Definitions.hex_51.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_NatDegreeMinpolyEqOfClosed
import Definitions.hex_6d.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ModelOverDvrExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.BaseChange
noncomputable section
open MvPolynomial
open GroundTheory.Heights₂.Heights.NumbersDVR
variable {O Ω O' Ω' : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Ω]
  [CharZero Ω] [Algebra O Ω] [CommRing O'] [IsDomain O'] [Algebra O O'] [Algebra.IsAlgebraic O O']
  [Field Ω'] [Algebra Ω Ω'] [Algebra O' Ω'] [Algebra O Ω'] [IsScalarTower O O' Ω']
  [IsScalarTower O Ω Ω'] {K : Type} {J : K → Type} (y : (Σ k, J k) → Ω)
variable [DecidableEq K]

theorem GlobalTheory.CompanionTheory.Ar.Num.BaseChange.isMultiHomogIdeal_pointIdeal (hcl : IsIntegrallyClosedIn O Ω)
    (hinj : Function.Injective (algebraMap O' Ω')) (hOO' : Function.Injective (algebraMap O O'))
    (hP : IsMultiHomogIdeal (pointIdeal O y)) :
    IsMultiHomogIdeal (pointIdeal O' (fun v => algebraMap Ω Ω' (y v))) := by sorry
