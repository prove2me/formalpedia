-- Prove2me | Theorems.hex_30.hex_c9.Thm_GlobalTheory_CompanionTheory_FuncCalc_tendsto_yOf
-- name    : GlobalTheory.CompanionTheory.FuncCalc.tendsto_yOf
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:58:51.213076+00:00
-- url     : https://prove2.me/theorems/30c9412b-59f4-503b-8bed-1131fd7b2113
-- title:
--   Func Calc: tendsto y Of
-- statement:
--   The Func Calc construction uses the tendsto y Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AbsoluteFourierCoefficients.lean#L266-L280
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AbsoluteFourierCoefficients.lean#L266-L280

import Mathlib
import Definitions.hex_e5.hex_53.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_FriedrichsKernels_Friedrichs
import Definitions.hex_8b.hex_09.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AbsoluteFourierCoefficients
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ZeroAtInfty InnerProductSpace ComplexConjugate
open Complex Filter Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FuncCalc
variable {A : Type*} [CStarAlgebra A]

theorem GlobalTheory.CompanionTheory.FuncCalc.tendsto_yOf (K : Set ℂ) (hK : ∀ z ∈ K, z - conj z = (-2 * I) * (conj z * z)) :
    Tendsto yOf (𝓝[K \ {0}] 0) (cocompact ℝ) := by sorry
