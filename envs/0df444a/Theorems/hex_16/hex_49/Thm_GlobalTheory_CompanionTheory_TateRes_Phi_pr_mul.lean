-- Prove2me | Theorems.hex_16.hex_49.Thm_GlobalTheory_CompanionTheory_TateRes_Phi_pr_mul
-- name    : GlobalTheory.CompanionTheory.TateRes.Phi_pr_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:09:24.318482+00:00
-- url     : https://prove2.me/theorems/1649e246-1bda-5aad-880f-8a098ed8334e
-- title:
--   Tate Res: Phi pr mul
-- statement:
--   The Tate Res construction uses the Phi pr mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TateIntegralFormula.lean#L320-L321
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TateIntegralFormula.lean#L320-L321

import Mathlib
import Definitions.hex_0b.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BaseOneSide_PsiSide
import Definitions.hex_17.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TateIntegralFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Topology Filter GroundTheory.Global GroundTheory.Global.IdeleGroup PositivityTheory.Rg.Base1
open scoped ENNReal NNReal NumberField.AdeleRing
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TateRes
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.CompanionTheory.TateRes.Phi_pr_mul (f : IdeleGroup F → ℝ≥0∞) (ξ : Fˣ) (a : IdeleGroup F) : Phi f (pr ξ * a) = Phi f a := by sorry
