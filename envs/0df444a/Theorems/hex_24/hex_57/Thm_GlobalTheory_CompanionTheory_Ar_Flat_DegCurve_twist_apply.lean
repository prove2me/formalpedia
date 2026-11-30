-- Prove2me | Theorems.hex_24.hex_57.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DegCurve_twist_apply
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.DegCurve.twist_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:44:53.380447+00:00
-- url     : https://prove2.me/theorems/245740c7-b2a4-50cc-87c6-b4fc1ffccb85
-- title:
--   Deg Curve: twist apply
-- statement:
--   The Deg Curve construction uses the twist apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/TwistApply.lean#L34-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/TwistApply.lean#L34-L35

import Mathlib
import Definitions.hex_47.hex_28.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsSplitGaussChars
import Definitions.hex_e6.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_EigenProjectorsSplitAction
import Definitions.hex_55.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TwistApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.DegCurve
open GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Crv.SplitProj

theorem GlobalTheory.CompanionTheory.Ar.Flat.DegCurve.twist_apply {K O : Type} [Field K] [CommRing O] {d : ℕ} (p : ℕ) [Fact p.Prime] [CharP K p]
    (ρ : O →+* Matrix (Fin d) (Fin d) K) (a : O) : twist p ρ a = (ρ a).map (· ^ p) := by sorry
