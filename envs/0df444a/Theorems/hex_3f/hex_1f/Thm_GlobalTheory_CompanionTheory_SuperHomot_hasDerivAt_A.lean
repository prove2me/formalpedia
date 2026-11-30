-- Prove2me | Theorems.hex_3f.hex_1f.Thm_GlobalTheory_CompanionTheory_SuperHomot_hasDerivAt_A
-- name    : GlobalTheory.CompanionTheory.SuperHomot.hasDerivAt_A
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:24:30.644051+00:00
-- url     : https://prove2.me/theorems/3f1fca4e-2a75-5623-b261-7ea1857d2be7
-- title:
--   Super Homot: has Deriv At A
-- statement:
--   The Super Homot construction uses the has Deriv At A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PositiveConeHomotopy.lean#L130-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PositiveConeHomotopy.lean#L130-L148

import Mathlib
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_fc.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PositiveConeHomotopy
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SuperHomot
variable {I : Type} [Fintype I] [DecidableEq I]
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

theorem GlobalTheory.CompanionTheory.SuperHomot.hasDerivAt_A (K : (I → ℝ) × (I → ℝ) → (V →L[ℂ] V)) (S : ℝ → (V →L[ℂ] V)) (Γ : V →L[ℂ] V)
    (o v : I → ℝ) (s : ℝ) (hS : DifferentiableAt ℝ S s) (hK : DifferentiableAt ℝ K (path o s v)) :
    HasDerivAt (fun s => trL (Γ * S s * K (path o s v)))
      (trL (Γ * deriv S s * K (path o s v)) + trL (Γ * S s * fderiv ℝ K (path o s v) (v - o, 0))) s := by sorry
