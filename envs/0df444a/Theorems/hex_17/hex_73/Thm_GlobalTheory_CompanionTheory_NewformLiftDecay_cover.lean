-- Prove2me | Theorems.hex_17.hex_73.Thm_GlobalTheory_CompanionTheory_NewformLiftDecay_cover
-- name    : GlobalTheory.CompanionTheory.NewformLiftDecay.cover
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:12:34.830479+00:00
-- url     : https://prove2.me/theorems/1773290f-9384-5ce2-9451-c739bca0a75f
-- title:
--   Newform Lift Decay: cover
-- statement:
--   The Newform Lift Decay construction uses the cover property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftRapidDecay.lean#L350-L371
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftRapidDecay.lean#L350-L371

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_55.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftRapidDecay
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
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt)
open GroundTheory.Automorphic.GL2Classical
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open GroundTheory.Automorphic.AdelicGLn (integralFiniteGL FiniteAdelicGL prodEquiv)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate MatrixGroups ModularForm
open Ad3 Ad3.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NewformLiftDecay

theorem GlobalTheory.CompanionTheory.NewformLiftDecay.cover (N : ℕ) [NeZero N] (hf : FiniteAdelicGL ℚ 2) :
    ∃ S : Finset (GL (Fin 2) ℚ), (∀ γ ∈ S, 0 < (γ.det.val : ℚ)) ∧ ∀ y ∈ integralFiniteGL ℚ 2,
      ∃ γ ∈ S, ∃ u ∈ Gamma0Level N, y * hf = GroundTheory.Automorphic.AdelicGLn.finiteDiagonal ℚ 2 γ * u := by sorry
