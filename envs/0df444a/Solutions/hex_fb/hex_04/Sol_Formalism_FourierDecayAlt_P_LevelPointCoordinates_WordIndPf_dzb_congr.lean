-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.LevelPointCoordinates.WordIndPf.dzb_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T00:46:38.453487+00:00
-- url     : https://prove2.me/submissions/757b4117-dea9-463f-810f-415cc0e51e1e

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
    PBP.dzb f τ = PBP.dzb g τ := by
  have e : f =ᶠ[nhds τ] g := Filter.eventually_of_mem (hU.mem_nhds hτ) h
  unfold PBP.dzb
  rw [e.fderiv_eq]
end Formalism.FourierDecayAlt.P.LevelPointCoordinates.WordIndPf
