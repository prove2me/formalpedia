-- Prove2me | Theorems.hex_1d.hex_14.Thm_GlobalTheory_CompanionTheory_RealCount_TorusSpan_inner_rho_left
-- name    : GlobalTheory.CompanionTheory.RealCount.TorusSpan.inner_rho_left
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T18:23:15.989163+00:00
-- url     : https://prove2.me/theorems/1d14165b-7a57-5a1d-8e35-0b757d91ca21
-- title:
--   Torus Span: inner rho left
-- statement:
--   The Torus Span construction uses the inner rho left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DualWeightSpacesSpan.lean#L43-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DualWeightSpacesSpan.lean#L43-L46

import Mathlib
import Definitions.hex_62.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCliff
import Definitions.hex_84.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CPoly
import Definitions.hex_6d.hex_3f.Def_GroundTheory_GlobalFields_TateThesis_ArchCharsUnitary
import Definitions.hex_5f.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DualWeightSpacesSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealCount GlobalTheory.CompanionTheory.RealCount.TorusSpan
open PositivityTheory.RgBcC Module.End
variable {n : ℕ}
variable (E : KMod n)

theorem GlobalTheory.CompanionTheory.RealCount.TorusSpan.inner_rho_left (k : Matrix.unitaryGroup (Fin n) ℂ) (x y : E.V) :
    ⟪E.ρ k x, y⟫_ℂ = ⟪x, E.ρ k⁻¹ y⟫_ℂ := by sorry
