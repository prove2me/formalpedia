-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_KeyFormula_RigSymForm_thetaSec_add_latVec_aa1c88ea29f1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:07:29.355527+00:00
-- url     : https://prove2.me/submissions/c5dff8f4-5a76-4a50-8f8d-e58b47b67182

import Mathlib
import Definitions.hex_98.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_TorsionAverage
import Definitions.hex_86.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_TorsionAverageBasics

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.KeyFormula
open Complex Matrix
noncomputable section
open GroundTheory.Heights₂.Heights.KeyFormula.RigSymForm
variable {K : Type} [Field K] [Algebra K ℂ] (P : RigSymForm K)
namespace GroundTheory.Heights₂.Heights.KeyFormula.RigSymForm
theorem _root_.solution {N : ℕ} {f : P.Fn} (hf : f ∈ thetaSec P.pt P.ch N)
    (u v : Fin P.g → ℤ) (w : Fin P.g → ℂ) : f (w + P.latVec u v) = P.autL N u v w * f w := by
  obtain ⟨-, h1, h2⟩ := hf
  have : w + P.latVec u v = (w + P.pt.τ *ᵥ intVec u) + intVec v := by
    simp only [latVec]; abel
  rw [this, h1, h2, autL]; ring
end GroundTheory.Heights₂.Heights.KeyFormula.RigSymForm
