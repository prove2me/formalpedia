-- Prove2me | Theorems.hex_30.hex_a4.Thm_GlobalTheory_CompanionTheory_Ar_Num_BaseChange_exists_decomp
-- name    : GlobalTheory.CompanionTheory.Ar.Num.BaseChange.exists_decomp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T09:22:34.121496+00:00
-- url     : https://prove2.me/theorems/30a41ff5-ff1c-5956-92a9-4f30bf1687d9
-- title:
--   Base Change: exists decomp
-- statement:
--   The Base Change construction uses the exists decomp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ModelOverDvrExtension.lean#L97-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ModelOverDvrExtension.lean#L97-L133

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

theorem GlobalTheory.CompanionTheory.Ar.Num.BaseChange.exists_decomp {O O' σ : Type} [CommRing O] [IsDomain O] [IsPrincipalIdealRing O] [CommRing O']
    [IsDomain O'] [Algebra O O'] (hinj : Function.Injective (algebraMap O O'))
    (f : MvPolynomial σ O') :
    ∃ (r : ℕ) (e : Fin r → O') (g : Fin r → MvPolynomial σ O), LinearIndependent O e ∧
      f = ∑ i, C (e i) * MvPolynomial.map (algebraMap O O') (g i) := by sorry
