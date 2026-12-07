-- Prove2me | Theorems.hex_00.hex_a5.Thm_GlobalTheory_CompanionTheory_FexTheta_FieldNormOne_piE_norm_one
-- name    : GlobalTheory.CompanionTheory.FexTheta.FieldNormOne.piE_norm_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:08:12.578464+00:00
-- url     : https://prove2.me/theorems/00a5f7a5-1059-5f83-b1d7-25112bea84de
-- title:
--   Field Norm One: pi E norm one
-- statement:
--   The Field Norm One construction uses the pi E norm one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FieldCoefficientNormOneTwist.lean#L21-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FieldCoefficientNormOneTwist.lean#L21-L32

import Mathlib
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsReps
import Definitions.hex_74.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalNormAtInertPlaceStatement
import Definitions.hex_2d.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilInducedRepresentationHypothesis
import Definitions.hex_f7.hex_15.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalThetaCentralCharacter
import Definitions.hex_f2.hex_24.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FieldCoefficientNormOneTwist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt pri dia2)
open scoped NumberField.AdeleRing ValuativeRel
open GroundTheory.Global.AdicLiesOver
open GlobalTheory.CompanionTheory.FexTheta
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FexTheta GlobalTheory.CompanionTheory.FexTheta.FieldNormOne
open Ad3.K.GL2LocalData

theorem GlobalTheory.CompanionTheory.FexTheta.FieldNormOne.piE_norm_one : ForEF fun F _ _ _ _ _ _ _ E _ _ _ _ _ _ _ χ σ η =>
    ∀ (c : Eˣ →* ℂˣ), ∀ Φ ∈ SBc F E c, ∀ (g : GL (Fin 2) F) (u : Eˣ), Algebra.norm F (u : E) = 1 →
      ∀ y : E, piE E χ σ η c g Φ (y * (u : E)) * ((c u : ℂˣ) : ℂ) = piE E χ σ η c g Φ y := by sorry
