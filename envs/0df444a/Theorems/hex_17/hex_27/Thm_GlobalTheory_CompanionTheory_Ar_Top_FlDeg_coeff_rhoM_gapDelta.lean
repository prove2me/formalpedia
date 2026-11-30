-- Prove2me | Theorems.hex_17.hex_27.Thm_GlobalTheory_CompanionTheory_Ar_Top_FlDeg_coeff_rhoM_gapDelta
-- name    : GlobalTheory.CompanionTheory.Ar.Top.FlDeg.coeff_rhoM_gapDelta
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T09:06:11.385153+00:00
-- url     : https://prove2.me/theorems/17277406-3c6c-531d-ae87-83785a4a4402
-- title:
--   Fl Deg: coeff rho M gap Delta
-- statement:
--   The Fl Deg construction uses the coeff rho M gap Delta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/RhoCoeffGapDeltaOne.lean#L81-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/RhoCoeffGapDeltaOne.lean#L81-L102

import Mathlib
import Definitions.hex_74.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_IsChainFirst
import Definitions.hex_38.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RhoCoeffGapDeltaOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Top.FlDeg
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Top.FlDeg

theorem GlobalTheory.CompanionTheory.Ar.Top.FlDeg.coeff_rhoM_gapDelta (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N : ℕ) :
    coeff (rhoM Ψ N) (gapDelta Ψ N) = 1 := by sorry
