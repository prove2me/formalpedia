-- Prove2me | Theorems.hex_1c.hex_07.Thm_GlobalTheory_CompanionTheory_CuspGA_setIntegral_block
-- name    : GlobalTheory.CompanionTheory.CuspGA.setIntegral_block
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:02:34.58248+00:00
-- url     : https://prove2.me/theorems/1c07aad7-4cbf-5561-910b-4d619cb6f692
-- title:
--   Cusp GA: set Integral block
-- statement:
--   The Cusp GA construction uses the set Integral block property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConverseTheoremCuspidality.lean#L33-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConverseTheoremCuspidality.lean#L33-L51

import Mathlib
import Definitions.hex_29.hex_53.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_AdelicGaussians_UpperRightUnipotentInvariance
import Definitions.hex_7b.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConverseTheoremCuspidality
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.GA
open GroundTheory.Automorphic.FourierWhittaker (vecDomain vecMeasure)
open scoped NumberField.AdeleRing
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CuspGA

theorem GlobalTheory.CompanionTheory.CuspGA.setIntegral_block {r : ℕ} (e : Fin 2 ≃ UPos 3 r) (F : (UPos 3 r → 𝔸[ℚ]) → ℂ) :
    ∫ X in unipFundamentalDomain ℚ 3 r, F X ∂unipMeasure ℚ 3 r =
      ∫ y in vecDomain ℚ (Fin 2), F (fun p => y (e.symm p)) ∂vecMeasure ℚ (Fin 2) := by sorry
