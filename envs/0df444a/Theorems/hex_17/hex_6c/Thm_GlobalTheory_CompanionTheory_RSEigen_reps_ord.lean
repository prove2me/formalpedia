-- Prove2me | Theorems.hex_17.hex_6c.Thm_GlobalTheory_CompanionTheory_RSEigen_reps_ord
-- name    : GlobalTheory.CompanionTheory.RSEigen.reps_ord
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:12:30.078279+00:00
-- url     : https://prove2.me/theorems/176c6823-24e3-5c97-8d3a-a957d83f5497
-- title:
--   RSEigen: reps ord
-- statement:
--   The RSEigen construction uses the reps ord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftFourierCoefficients.lean#L158-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftFourierCoefficients.lean#L158-L176

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_f0.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftFourierCoefficients
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt restrictedTensor2 godementSection archSection partialLFunction modPow)
open GroundTheory.Automorphic.GL2Classical (realEmb realPart Gamma0Level archLift)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSEigen
open Ad3 Ad3.R

theorem GlobalTheory.CompanionTheory.RSEigen.reps_ord {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {ϖ : Fˣ} {B : Finset F} (hR : Reps ϖ B) {b b' : F} (hb : b ∈ B) (hb' : b' ∈ B) (hne : b ≠ b') :
    ord (((ϖ⁻¹ : Fˣ) : F) * (b - b')) = -1 := by sorry
