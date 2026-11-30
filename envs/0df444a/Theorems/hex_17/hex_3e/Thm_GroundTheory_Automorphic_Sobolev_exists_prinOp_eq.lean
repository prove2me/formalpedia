-- Prove2me | Theorems.hex_17.hex_3e.Thm_GroundTheory_Automorphic_Sobolev_exists_prinOp_eq
-- name    : GroundTheory.Automorphic.Sobolev.exists_prinOp_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T08:39:47.692821+00:00
-- url     : https://prove2.me/theorems/173e9778-2da0-468f-852e-a7681f0f056c
-- title:
--   Sobolev: exists prin Op eq
-- statement:
--   The Sobolev construction uses the exists prin Op eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/EllipticDiffOp.lean#L162-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/EllipticDiffOp.lean#L162-L185

import Mathlib
import Definitions.hex_bf.hex_dd.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticSmooth
import Definitions.hex_82.hex_e9.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticDiffOp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open TemperedDistribution MeasureTheory FourierTransform LineDeriv
open scoped SchwartzMap ENNReal ContDiff
noncomputable section
set_option linter.unusedSectionVars false
variable {n : ℕ}

theorem GroundTheory.Automorphic.Sobolev.exists_prinOp_eq {m : ℕ} (S : Finset (Fin n → ℕ)) (hS : ∀ α ∈ S, mabs α = m)
    (c : (Fin n → ℕ) → 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    ∃ (k : ℕ) (a' : Fin k → 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
      (w' : Fin k → Fin m → EuclideanSpace ℝ (Fin n)),
      prinOp a' w' = ∑ α ∈ S, smulLeftCLM ℂ (c α : EuclideanSpace ℝ (Fin n) → ℂ) ∘L
        iteratedLineDerivOpCLM ℂ 𝓢'(EuclideanSpace ℝ (Fin n), ℂ) (mdir α ∘ Fin.rev) ∧
      ∀ (y ξ : EuclideanSpace ℝ (Fin n)), prinSymb (fun i ↦ a' i y) w' ξ =
        ∑ α ∈ S, c α y * (mpow α ξ : ℂ) := by sorry
