-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.PBI.secM_contDiffOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:15:01.135392+00:00
-- url     : https://prove2.me/submissions/a6fa4746-441b-4049-bd34-f5cb780ef652

import Definitions.hex_9b.hex_43.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HcoSmulRight
import Definitions.hex_26.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContDiffAtSecondCoordinate
import Theorems.hex_ab.hex_1b.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_ms_secM

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBI
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants Formalism.FourierDecayAlt.P.PBI.Sm
namespace Formalism.FourierDecayAlt.P.PBI
theorem _root_.solution {k r : ℕ} (z' ν' : Fin (2 * r + k + 1) → ℂ) (m₀ : B.Mat k r) (T T' : ℝ)
    (hT : 0 < T) (hT' : 0 < T') :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun Z : G.Mat (r + 1) => (Matrix.of.symm (secM z' ν' m₀ T T' (Matrix.of Z)) : Mt k r))
      {Z | 0 < gPoly (T * T') (Matrix.of Z)} := by
  intro Z hZ
  have hU : 0 < gPoly (T * T') (Matrix.of Z) := hZ
  apply ContDiffAt.contDiffWithinAt
  have h := Sm.ms_secM T T' Z hT hT' hU z' ν' m₀
  rw [contDiffAt_pi]
  intro i
  rw [contDiffAt_pi]
  intro j
  exact h i j
end Formalism.FourierDecayAlt.P.PBI
