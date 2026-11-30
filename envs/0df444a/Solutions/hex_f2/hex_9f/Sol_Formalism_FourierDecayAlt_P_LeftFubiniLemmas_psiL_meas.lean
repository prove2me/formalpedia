-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.LeftFubiniLemmas.psiL_meas
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:36:40.909508+00:00
-- url     : https://prove2.me/submissions/953ac61b-8359-4e40-ae83-8eb9e05c1fdf

import Definitions.hex_9b.hex_55.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GaXiSplit
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_25.hex_96.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianFormFactor
import Definitions.hex_fc.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RightCosetActionMeasurePreserving
import Theorems.hex_61.hex_b6.Thm_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_psiL_cont

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.LeftFubiniLemmas
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {k : ℕ}
namespace Formalism.FourierDecayAlt.P.LeftFubiniLemmas
theorem _root_.solution (p ρ : ℕ) : Measurable (psiL k p ρ) := by
  have : BorelSpace ((G.UT p → ℂ) × (Fin p → ℝ)) := Prod.borelSpace
  have : BorelSpace (U.RC k p ρ) := Prod.borelSpace
  have : BorelSpace ((G.UT p → ℂ) × Mt k ρ) := Prod.borelSpace
  have : BorelSpace (U.RC k p ρ × ((G.UT p → ℂ) × Mt k ρ)) := Prod.borelSpace
  exact (psiL_cont p ρ).measurable
end Formalism.FourierDecayAlt.P.LeftFubiniLemmas
