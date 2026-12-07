-- Prove2me | Theorems.hex_1d.hex_b4.Thm_GlobalTheory_CompanionTheory_RankinUnfold_pt_formula
-- name    : GlobalTheory.CompanionTheory.RankinUnfold.pt_formula
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:16:08.539633+00:00
-- url     : https://prove2.me/theorems/1db46196-0e79-556b-a2a2-b52c21ae20f1
-- title:
--   Rankin Unfold: pt formula
-- statement:
--   The Rankin Unfold construction uses the pt formula property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GlobalZetaIntegralUnfolded.lean#L186-L217
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GlobalZetaIntegralUnfolded.lean#L186-L217

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_8d.hex_9e.Def_GroundTheory_AutomorphicForms_GL2_IdeleModuleDetOfMemMaxCompact
import Definitions.hex_62.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GlobalZetaIntegralUnfolded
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
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinUnfold
open Ad3 Ad3.R

theorem GlobalTheory.CompanionTheory.RankinUnfold.pt_formula {H : G2 → ℂ} (hc : CInv H) (c : HeckeCharacter ℚ) (Φ : (Fin 2 → 𝔸[ℚ]) → ℂ) (s : ℂ)
    (x : 𝔸[ℚ]) (a z : Jd) (κ : G2) :
    (H (pt x a z κ) * cdet c (pt x a z κ) * ((Dt (pt x a z κ) : ℝ) : ℂ) ^ s) * Φ (lrow z κ) *
        (((md a)⁻¹ : ℝ) : ℂ) =
      H (uni2 x * dg2 a 1 * κ) * ((c.toIdele a : ℂ) * modPow a (s - 1)) *
        (Φ (lrow z κ) * ((c * c⁻¹⁻¹).toIdele z : ℂ) * ((IdeleGroup.ideleModule ℚ z : ℝ) : ℂ) ^ (2 * s)) *
        ((c.toIdele (GeneralLinearGroup.det κ) : ℂ) * modPow (GeneralLinearGroup.det κ) s) := by sorry
