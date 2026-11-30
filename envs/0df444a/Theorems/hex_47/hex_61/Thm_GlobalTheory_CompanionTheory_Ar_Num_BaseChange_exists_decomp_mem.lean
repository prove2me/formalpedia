-- Prove2me | Theorems.hex_47.hex_61.Thm_GlobalTheory_CompanionTheory_Ar_Num_BaseChange_exists_decomp_mem
-- name    : GlobalTheory.CompanionTheory.Ar.Num.BaseChange.exists_decomp_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T09:20:08.023933+00:00
-- url     : https://prove2.me/theorems/476179de-0e7f-5e50-ae3d-d3df5d894240
-- title:
--   Base Change: exists decomp mem
-- statement:
--   The Base Change construction uses the exists decomp mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ModelOverDvrExtension.lean#L260-L285
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ModelOverDvrExtension.lean#L260-L285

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

theorem GlobalTheory.CompanionTheory.Ar.Num.BaseChange.exists_decomp_mem (hcl : IsIntegrallyClosedIn O Ω)
    (hinj : Function.Injective (algebraMap O' Ω')) (hOO' : Function.Injective (algebraMap O O'))
    {f : MvPolynomial (Σ k, J k) O'} (hf : f ∈ pointIdeal O' (fun v => algebraMap Ω Ω' (y v))) :
    ∃ (r : ℕ) (e : Fin r → O') (g : Fin r → MvPolynomial (Σ k, J k) O),
      (∀ i, g i ∈ pointIdeal O y) ∧
        f = ∑ i, C (e i) * MvPolynomial.map (algebraMap O O') (g i) := by sorry
