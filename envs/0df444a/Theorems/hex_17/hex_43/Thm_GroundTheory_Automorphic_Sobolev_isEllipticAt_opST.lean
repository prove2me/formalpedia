-- Prove2me | Theorems.hex_17.hex_43.Thm_GroundTheory_Automorphic_Sobolev_isEllipticAt_opST
-- name    : GroundTheory.Automorphic.Sobolev.isEllipticAt_opST
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T08:39:57.973603+00:00
-- url     : https://prove2.me/theorems/174355c4-1535-4b65-8e78-f6b4ba6b3172
-- title:
--   Sobolev: is Elliptic At op ST
-- statement:
--   The Sobolev construction uses the is Elliptic At op ST property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/EllipticDiffOp.lean#L219-L257
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/EllipticDiffOp.lean#L219-L257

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

theorem GroundTheory.Automorphic.Sobolev.isEllipticAt_opST {m : ℕ} (A : Finset (Fin n → ℕ))
    (b : (Fin n → ℕ) → 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (hA : ∀ α ∈ A, mabs α ≤ m)
    (y : EuclideanSpace ℝ (Fin n))
    (hsymb : ∀ ξ : EuclideanSpace ℝ (Fin n), ξ ≠ 0 →
      ∑ α ∈ A with mabs α = m, b α y * (mpow α ξ : ℂ) ≠ 0) :
    IsEllipticAt (opST A b) m y := by sorry
