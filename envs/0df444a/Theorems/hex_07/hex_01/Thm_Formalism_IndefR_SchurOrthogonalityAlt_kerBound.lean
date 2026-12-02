-- Prove2me | Theorems.hex_07.hex_01.Thm_Formalism_IndefR_SchurOrthogonalityAlt_kerBound
-- name    : Formalism.IndefR.SchurOrthogonalityAlt.kerBound
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T12:18:43.13871+00:00
-- url     : https://prove2.me/theorems/0701f931-0bac-5ec1-b47f-8a860dbc1bfa
-- title:
--   Schur Orthogonality Alt: ker Bound
-- statement:
--   The Schur Orthogonality Alt construction uses the ker Bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DKerHasCompactSupport.lean#L155-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DKerHasCompactSupport.lean#L155-L193

import Definitions.hex_0f.hex_3b.Def_Formalism_LocalToGlobal_IndefiniteReal_SchurOrthogonality
import Definitions.hex_38.hex_6a.Def_Formalism_LocalToGlobal_IndefiniteReal_DKerHasCompactSupport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory Matrix
open Formalism.L2.Theta Formalism.IndefR.Mult
open Filter Topology Set Metric
open scoped ContDiff TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.SchurOrthogonalityAlt
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open PI.UpqRep PI.KFinSmoothW
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

theorem Formalism.IndefR.SchurOrthogonalityAlt.kerBound {Φ : Matrix (Fin n) (Fin n) ℂ → ℂ} (hΦ : ContDiff ℝ ∞ Φ) (hΦc : HasCompactSupport Φ)
    (Z : Matrix (Fin n) (Fin n) ℂ) :
    ∃ bnd : UJ ε → ℝ, Continuous bnd ∧ HasCompactSupport bnd ∧ ∀ (h : UJ ε), ∀ t ∈ Icc (-1 : ℝ) 1,
      ‖fderiv ℝ Φ (NormedSpace.exp (t • -Z) * umat h) (NormedSpace.exp (t • -Z) * -Z * umat h)‖ ≤ bnd h := by sorry
