-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.LevelPointCoordinates.WordIndPf.dz_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T00:59:36.048343+00:00
-- url     : https://prove2.me/submissions/d3d73ff3-c4d0-44c2-b052-d474179c9fc0

import Definitions.hex_7f.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelZeroKernel
import Definitions.hex_89.hex_09.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WordInduction_WordActionLetterSiteApply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ContDiff ComplexConjugate
set_option linter.unusedSimpArgs false
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.LevelPointCoordinates Formalism.FourierDecayAlt.P.LevelPointCoordinates.WordIndPf
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace Formalism.FourierDecayAlt.P.LevelPointCoordinates.WordIndPf
theorem _root_.solution {f g : ℂ → E} {U : Set ℂ} (hU : IsOpen U) (h : ∀ τ ∈ U, f τ = g τ) {τ : ℂ} (hτ : τ ∈ U) :
    PBP.dz f τ = PBP.dz g τ := by
  have e : f =ᶠ[nhds τ] g := Filter.eventually_of_mem (hU.mem_nhds hτ) h
  unfold PBP.dz
  rw [e.fderiv_eq]
end Formalism.FourierDecayAlt.P.LevelPointCoordinates.WordIndPf
