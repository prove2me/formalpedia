-- Prove2me | Theorems.hex_24.hex_df.Thm_GlobalTheory_QLog_SubstDiff_smul_mem_of_mem_span
-- name    : GlobalTheory.QLog.SubstDiff.smul_mem_of_mem_span
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T07:04:10.350956+00:00
-- url     : https://prove2.me/theorems/24df49e4-d7d5-548e-b9c8-d99c7ff6cf0e
-- title:
--   Subst Diff: smul mem of mem span
-- statement:
--   The Subst Diff construction uses the smul mem of mem span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiffCoeffsInIdealSubstOfConstantCoeffZero.lean#L67-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiffCoeffsInIdealSubstOfConstantCoeffZero.lean#L67-L89

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_b0.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffCoeffsInIdealSubstOfConstantCoeffZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.QLog GlobalTheory.QLog.SubstDiff
variable {τ B : Type} [CommRing B]
variable {Q : Type} [CommRing Q] [Algebra B Q]

theorem GlobalTheory.QLog.SubstDiff.smul_mem_of_mem_span {σ : Type} (N : Submodule B Q) (α : σ → ℕ) (c : Q)
    (hc : ∀ i, (α i : Q) * c ∈ N) (h : MvPowerSeries τ B)
    (hh : h ∈ Ideal.span (Set.range fun i => ((α i : ℕ) : MvPowerSeries τ B))) :
    ∀ e, coeff e h • c ∈ N := by sorry
