-- Prove2me | Theorems.hex_05.hex_c5.Thm_GlobalTheory_CompanionTheory_RealArchimedeanCharacter_infChar_neg
-- name    : GlobalTheory.CompanionTheory.RealArchimedeanCharacter.infChar_neg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:12:24.226483+00:00
-- url     : https://prove2.me/theorems/05c5e732-c9c4-5f05-8409-059c060d1702
-- title:
--   Real Archimedean Character: inf Char neg
-- statement:
--   The Real Archimedean Character construction uses the inf Char neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ArchimedeanLocalIntegral.lean#L83-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ArchimedeanLocalIntegral.lean#L83-L97

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_19.hex_f1.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsInfinite
import Definitions.hex_0d.hex_68.Def_GroundTheory_AutomorphicForms_GL2Classical_KFinite
import Definitions.hex_5d.hex_19.Def_GroundTheory_GlobalFields_TateThesis_FiniteOrderParams
import Definitions.hex_0a.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanLocalIntegral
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealArchimedeanCharacter
open Ad3 Ad3.R
open RationalIdeles (realEquiv realUnitsEquiv)

theorem GlobalTheory.CompanionTheory.RealArchimedeanCharacter.infChar_neg (c : HeckeCharacter ℚ) (δ : Bool) (hc : IsOfFinOrder c)
    (hδ : ∀ w : InfinitePlace ℚ, (c.infiniteComponent w (-1) : ℂ) = if δ then -1 else 1)
    (a : (InfiniteAdeleRing ℚ)ˣ) (ha : ((realUnitsEquiv a : ℝˣ) : ℝ) < 0) :
    (GodementSection.infChar c a : ℂ) = if δ then -1 else 1 := by sorry
